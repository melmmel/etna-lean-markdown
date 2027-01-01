import BasaltMarkdown.InputTypes
import BasaltMarkdown.InputConstraints

namespace BenchProps

instance : Inhabited CommonMark.Inline := ⟨CommonMark.Inline.softBreak⟩
instance : Inhabited CommonMark.Block := ⟨CommonMark.Block.thematicBreak⟩

/-! ## AST normalisation: join adjacent text nodes (S3: text splitting is unspecified). -/

mutual
partial def normInls (xs : List CommonMark.Inline) : List CommonMark.Inline :=
  match xs with
  | [] => []
  | x :: rest =>
    let r := normInls rest
    match normInl x with
    | .text a =>
      if a == "" then r else
      match r with
      | .text b :: r' => .text (a ++ b) :: r'
      | _ => .text a :: r
    | y => y :: r
partial def normInl (i : CommonMark.Inline) : CommonMark.Inline :=
  match i with
  | .emph c => .emph (normInls c)
  | .strong c => .strong (normInls c)
  | .link d t c => .link d t (normInls c)
  | .image d t c => .image d t (normInls c)
  | x => x
end

partial def normBlock (b : CommonMark.Block) : CommonMark.Block :=
  match b with
  | .paragraph c => .paragraph (normInls c)
  | .heading l c => .heading l (normInls c)
  | .blockQuote bs => .blockQuote (bs.map normBlock)
  | .list k t items => .list k t (items.map (fun it => it.map normBlock))
  | x => x

def normDoc (d : CommonMark.Document) : List CommonMark.Block := List.map normBlock d

def showDoc (d : List CommonMark.Block) : String := s!"{repr d}"

/-! ## Collectors -/

/-- Every inline list (paragraph/heading contents and nested contents). -/
partial def inlListsInl (i : CommonMark.Inline) : List (List CommonMark.Inline) :=
  match i with
  | .emph c | .strong c | .link _ _ c | .image _ _ c => c :: c.flatMap inlListsInl
  | _ => []

partial def inlListsBlk (b : CommonMark.Block) : List (List CommonMark.Inline) :=
  match b with
  | .paragraph c | .heading _ c => c :: c.flatMap inlListsInl
  | .blockQuote bs => bs.flatMap inlListsBlk
  | .list _ _ items => items.flatMap (fun it => it.flatMap inlListsBlk)
  | _ => []

/-- Top-level contents of every paragraph and heading. -/
partial def contentLists (b : CommonMark.Block) : List (List CommonMark.Inline) :=
  match b with
  | .paragraph c | .heading _ c => [c]
  | .blockQuote bs => bs.flatMap contentLists
  | .list _ _ items => items.flatMap (fun it => it.flatMap contentLists)
  | _ => []

partial def allBlocks (b : CommonMark.Block) : List CommonMark.Block :=
  match b with
  | .blockQuote bs => b :: bs.flatMap allBlocks
  | .list _ _ items => b :: items.flatMap (fun it => it.flatMap allBlocks)
  | _ => [b]

def docBlocks (d : List CommonMark.Block) : List CommonMark.Block := d.flatMap allBlocks

def docInlines (d : List CommonMark.Block) : List CommonMark.Inline :=
  (d.flatMap inlListsBlk).flatten

def inlStrings (i : CommonMark.Inline) : List String :=
  match i with
  | .text s | .code s | .htmlInline s | .math _ s => [s]
  | .link d t _ | .image d t _ => d :: t.toList
  | _ => []

def blkStrings (b : CommonMark.Block) : List String :=
  match b with
  | .codeBlock info lit => lit :: info.toList
  | .htmlBlock s => [s]
  | _ => []

def docStrings (d : List CommonMark.Block) : List String :=
  (docBlocks d).flatMap blkStrings ++ (docInlines d).flatMap inlStrings

/-! ## Line models -/

def isSpT (c : Char) : Bool := c == ' ' || c == '\t'

def spanSp : List Char → Nat × List Char
  | ' ' :: r => let p := spanSp r; (p.1 + 1, p.2)
  | r => (0, r)

def trimSpT (l : List Char) : List Char :=
  ((l.dropWhile isSpT).reverse.dropWhile isSpT).reverse

def singleLine (s : String) : Bool := !(s.contains '\n') && !(s.contains '\r')

def nulFix (c : Char) : Char := if c == '\x00' then '�' else c

/-- S5.1 thematic break line. -/
def isThematic (l : List Char) : Bool :=
  let p := spanSp l
  p.1 ≤ 3 &&
  match p.2 with
  | c :: _ =>
    (c == '-' || c == '_' || c == '*')
      && p.2.all (fun d => d == c || d == ' ' || d == '\t')
      && decide ((p.2.filter (· == c)).length ≥ 3)
  | [] => false

/-- S5.2 ATX opening: level and the text after the opening sequence. -/
def atxOpen (l : List Char) : Option (Nat × List Char) :=
  let p := spanSp l
  if p.1 > 3 then none else
  let k := (p.2.takeWhile (· == '#')).length
  let rest := p.2.drop k
  let okNext := match rest with
    | [] => true
    | c :: _ => isSpT c
  if k ≥ 1 && k ≤ 6 && okNext then some (k, rest) else none

/-- S5.2 content: strip trailing spaces/tabs, an optional closing sequence, then trim. -/
def atxContent (rest : List Char) : List Char :=
  let t := rest.reverse.dropWhile isSpT
  let hs := (t.takeWhile (· == '#')).length
  let before := t.drop hs
  let closing := hs > 0 && (match before with
    | [] => true
    | c :: _ => isSpT c)
  let t2 := if closing then before else t
  trimSpT t2.reverse

/-- Remove 4 columns of indentation (S4.4, S5.4). -/
def strip4 : List Char → Nat → Option (List Char)
  | l, col =>
    if col ≥ 4 then some l else
    match l with
    | ' ' :: r => strip4 r (col + 1)
    | '\t' :: r => strip4 r (col + 4 - col % 4)
    | _ => none

/-- S5.5 opening fence: the text after the fence run. -/
def fenceRest (l : List Char) : Option (List Char) :=
  let p := spanSp l
  if p.1 > 3 then none else
  match p.2 with
  | c :: _ =>
    if c == '`' || c == '~' then
      let k := (p.2.takeWhile (· == c)).length
      let rest := p.2.drop k
      if k ≥ 3 && !(c == '`' && rest.contains '`') then some rest else none
    else none
  | [] => none

def firstWord (l : List Char) : List Char := (l.dropWhile isSpT).takeWhile (fun c => !isSpT c)

/-- S6.1 block quote marker. -/
def bqRest (l : List Char) : Option (List Char) :=
  let p := spanSp l
  if p.1 > 3 then none else
  match p.2 with
  | '>' :: ' ' :: r => some r
  | '>' :: r => some r
  | _ => none

def afterMarker (k : CommonMark.ListType) : List Char → Option (CommonMark.ListType × List Char)
  | [] => some (k, [])
  | ' ' :: r => some (k, r)
  | _ => none

/-- S6.2 list marker: kind and the text after the marker and one space. -/
def listMarker (l : List Char) : Option (CommonMark.ListType × List Char) :=
  let p := spanSp l
  if p.1 > 3 then none else
  match p.2 with
  | c :: r' =>
    if c == '-' || c == '+' || c == '*' then afterMarker (.bullet c) r'
    else
      let ds := p.2.takeWhile Char.isDigit
      if 1 ≤ ds.length && ds.length ≤ 9 then
        match p.2.drop ds.length with
        | d :: r'' =>
          if d == '.' || d == ')' then afterMarker (.ordered (String.mk ds).toNat! d) r'' else none
        | [] => none
      else none
  | [] => none

/-- S5.3 setext underline character. -/
def setextUnderline (l : List Char) : Option Char :=
  let p := spanSp l
  if p.1 > 3 then none else
  match p.2 with
  | c :: _ =>
    if c == '=' || c == '-' then
      if (p.2.dropWhile (· == c)).all isSpT then some c else none
    else none
  | [] => none

def normLineEndings (s : String) : String :=
  (s.replace "\r\n" "\n").replace "\r" "\n"

/-! ## Properties -/

/-- S4.1: the empty string gives `[]`. -/
def emptyDocument (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let d := CommonMark.parseDocument s
  if s == "" && !d.isEmpty then .error s!"parseDocument \"\" = {showDoc d}, expected []" else .ok ()

/-- S4.2 / S5.8: a document made only of blank lines has no blocks. -/
def blankDocument (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  if s.toList.all (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r') then
    let d := CommonMark.parseDocument s
    if d.isEmpty then .ok () else .error s!"blank-only input {repr s} gave {showDoc d}"
  else .ok ()

/-- S4.2: LF, CR and CRLF line endings give the same document. -/
def lineEndingVariants (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  if !(s.contains '\r') then .ok () else
  let v := normLineEndings s
  let a := normDoc (CommonMark.parseDocument s)
  let b := normDoc (CommonMark.parseDocument v)
  if a == b then .ok () else
  .error s!"input {repr s} gave {showDoc a}, but with LF line endings {repr v} gave {showDoc b}"

/-- S5.4/S5.5: every code block literal is empty or ends in a line ending. -/
def codeLiteralLines (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let d := CommonMark.parseDocument s
  let bad := (docBlocks d).filterMap (fun b => match b with
    | .codeBlock _ lit => if lit == "" || lit.endsWith "\n" then none else some lit
    | _ => none)
  match bad with
  | lit :: _ => .error s!"input {repr s}: code block literal {repr lit} does not end in \\n"
  | [] => .ok ()

/-- S5.1: a one-line document is a thematic break exactly when the line has that form. -/
def thematicBreakLine (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  if !singleLine s then .ok () else
  let d := normDoc (CommonMark.parseDocument s)
  let exp := isThematic s.toList
  let got := d == [CommonMark.Block.thematicBreak]
  if exp == got then .ok () else
  .error s!"line {repr s}: thematic break form = {exp}, but result {showDoc d}"

/-- S5.2: a one-line ATX heading gives one heading of level (#count - 1) whose content
is the trimmed content without closing sequence, parsed as inlines. -/
def atxHeadingLine (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  if !singleLine s then .ok () else
  let d := normDoc (CommonMark.parseDocument s)
  match atxOpen s.toList with
  | none =>
    match d with
    | [.heading _ _] => .error s!"line {repr s} is not an ATX heading but gave {showDoc d}"
    | _ => .ok ()
  | some (k, rest) =>
    match d with
    | [.heading lvl c] =>
      if lvl.val + 1 != k then .error s!"line {repr s}: {k} '#' but heading level index {lvl.val}"
      else
        let content := String.mk (atxContent rest)
        if content == "" then
          (if c.isEmpty then .ok () else .error s!"line {repr s}: empty content expected, got {repr c}")
        else
          -- compare with the same text read as a paragraph, when it reads as one
          match normDoc (CommonMark.parseDocument content) with
          | [.paragraph xs] =>
            if xs == c then .ok () else
            .error s!"line {repr s}: heading content {repr c}, but content {repr content} as inlines is {repr xs}"
          | _ => .ok ()
    | _ => .error s!"line {repr s} is an ATX heading of level {k} but gave {showDoc d}"

/-- S5.3: paragraph line + underline line gives a setext heading with that content. -/
def setextHeading (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  if s.contains '\r' then .ok () else
  match s.splitOn "\n" with
  | [l1, l2] =>
    match setextUnderline l2.toList with
    | none => .ok ()
    | some c =>
      match normDoc (CommonMark.parseDocument l1) with
      | [.paragraph xs] =>
        let d := normDoc (CommonMark.parseDocument s)
        let lv : Nat := if c == '=' then 0 else 1
        match d with
        | [.heading l ys] =>
          if l.val == lv && ys == xs then .ok () else
          .error s!"input {repr s}: expected heading index {lv} with {repr xs}, got {showDoc d}"
        | _ => .error s!"input {repr s}: expected a setext heading, got {showDoc d}"
      | _ => .ok ()
  | _ => .ok ()


/-- S6.2/S6.3: every list has items, bullet markers are -,+,*, ordered delimiters . or ),
and start numbers have at most 9 digits. -/
def listWellFormed (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let d := CommonMark.parseDocument s
  let bad := (docBlocks d).filter (fun b => match b with
    | .list k _ items =>
      items.isEmpty ||
      (match k with
       | .bullet c => !(c == '-' || c == '+' || c == '*')
       | .ordered n c => !(c == '.' || c == ')') || n ≥ 1000000000)
    | _ => false)
  match bad with
  | b :: _ => .error s!"input {repr s}: malformed list {repr b}"
  | [] => .ok ()

/-- S7.3: code span contents contain no line endings. -/
def codeSpanNoLineEnding (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let d := CommonMark.parseDocument s
  let bad := (docInlines d).filter (fun i => match i with
    | .code t => t.contains '\n' || t.contains '\r'
    | _ => false)
  match bad with
  | i :: _ => .error s!"input {repr s}: code span with line ending {repr i}"
  | [] => .ok ()

/-- S7.9: spaces around a soft break are removed. -/
def softBreakSpaces (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  -- entity references such as `&#32;` can put spaces there legitimately: cannot tell, skip
  if s.contains '&' then .ok () else
  let d := normDoc (CommonMark.parseDocument s)
  let rec go : List CommonMark.Inline → Option String
    | .text a :: .softBreak :: r =>
      if a.endsWith " " then some s!"text {repr a} before soft break ends with a space"
      else go (.softBreak :: r)
    | .softBreak :: .text b :: r =>
      if b.startsWith " " then some s!"text {repr b} after soft break starts with a space"
      else go (.text b :: r)
    | _ :: r => go r
    | [] => none
  match (d.flatMap inlListsBlk).findSome? go with
  | some m => .error s!"input {repr s}: {m}"
  | none => .ok ()

/-- S5.8/S5.2/S5.3: paragraph and heading content is trimmed of spaces and tabs. -/
def contentTrimmed (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  -- entity references can produce leading/trailing spaces: cannot tell, skip
  if s.contains '&' then .ok () else
  let d := normDoc (CommonMark.parseDocument s)
  let bad := (d.flatMap contentLists).filter (fun c =>
    (match c.head? with
     | some (.text a) => a.startsWith " " || a.startsWith "\t"
     | _ => false) ||
    (match c.getLast? with
     | some (.text a) => a.endsWith " " || a.endsWith "\t"
     | _ => false))
  match bad with
  | c :: _ => .error s!"input {repr s}: untrimmed block content {repr c}"
  | [] => .ok ()

/-- S7.9: no hard or soft break at the end of a paragraph or heading. -/
def noBreakAtBlockEnd (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let d := normDoc (CommonMark.parseDocument s)
  let bad := (d.flatMap contentLists).filter (fun c =>
    match c.getLast? with
    | some .lineBreak | some .softBreak => true
    | _ => false)
  match bad with
  | c :: _ => .error s!"input {repr s}: block content ends with a break {repr c}"
  | [] => .ok ()

/-- S8.3: `parseDocument` never produces math. -/
def noMathParseDocument (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let d := CommonMark.parseDocument s
  let bad := (docInlines d).filter (fun i => match i with
    | .math _ _ => true
    | _ => false)
  match bad with
  | i :: _ => .error s!"input {repr s}: parseDocument produced {repr i}"
  | [] => .ok ()

/-- S8.1: all-false options parse exactly as `parseDocument`. -/
def allFalseIsParseDocument (p : BenchInput.CommonMark_parseDocumentWith) : Except String Unit :=
  if p.1.math || p.1.gfmStrikethrough || p.1.gfmTables then .ok () else
  let a := CommonMark.parseDocumentWith p.1 p.2
  let b := CommonMark.parseDocument p.2
  if a == b then .ok () else
  .error s!"input {repr p.2}: parseDocumentWith all-false = {showDoc a}, parseDocument = {showDoc b}"

/-- S8.1/S8.3: the math option only gates `$` spans: with no `$` in the input the result is
`parseDocument`'s. -/
def mathGatesDollar (p : BenchInput.CommonMark_parseDocumentWith) : Except String Unit :=
  -- S8.2: GFM options leave the result unspecified
  if p.1.gfmStrikethrough || p.1.gfmTables then .ok () else
  if p.1.math && p.2.contains '$' then .ok () else
  let a := normDoc (CommonMark.parseDocumentWith p.1 p.2)
  let b := normDoc (CommonMark.parseDocument p.2)
  if a == b then .ok () else
  .error s!"input {repr p.2} (math={p.1.math}): parseDocumentWith = {showDoc a}, parseDocument = {showDoc b}"

/-- S8.3: math spans contain no line endings (they become spaces), and only arise from `$`. -/
def mathSpanNoLineEnding (p : BenchInput.CommonMark_parseDocumentWith) : Except String Unit :=
  let d := CommonMark.parseDocumentWith p.1 p.2
  let maths := (docInlines d).filter (fun i => match i with
    | .math _ _ => true
    | _ => false)
  if !maths.isEmpty && !(p.2.contains '$') then
    .error s!"input {repr p.2}: math spans without any $: {repr maths}" else
  match maths.find? (fun i => match i with
    | .math _ t => t.contains '\n' || t.contains '\r'
    | _ => false) with
  | some i => .error s!"input {repr p.2}: math span with line ending {repr i}"
  | none => .ok ()

/-- S4.1/S8.2: `parseDocumentWith` returns a document for every input. -/
def parseDocumentWithTotal (p : BenchInput.CommonMark_parseDocumentWith) : Except String Unit :=
  let d := CommonMark.parseDocumentWith p.1 p.2
  if (docBlocks d).length + 1 > 0 then .ok () else .error "unreachable"

/-! ## U+0000-insensitive comparison.
The target keeps U+0000 in the AST while S4.3 says it is replaced by U+FFFD (see
checker-disputes.md); the models below accept either. -/

mutual
partial def nulInls (xs : List CommonMark.Inline) : List CommonMark.Inline := xs.map nulInl
partial def nulInl (i : CommonMark.Inline) : CommonMark.Inline :=
  match i with
  | .text s => .text (s.map nulFix)
  | .code s => .code (s.map nulFix)
  | .htmlInline s => .htmlInline (s.map nulFix)
  | .math b s => .math b (s.map nulFix)
  | .emph c => .emph (nulInls c)
  | .strong c => .strong (nulInls c)
  | .link d t c => .link (d.map nulFix) (t.map (fun x => x.map nulFix)) (nulInls c)
  | .image d t c => .image (d.map nulFix) (t.map (fun x => x.map nulFix)) (nulInls c)
  | x => x
end

partial def nulBlock (b : CommonMark.Block) : CommonMark.Block :=
  match b with
  | .paragraph c => .paragraph (nulInls c)
  | .heading l c => .heading l (nulInls c)
  | .codeBlock i l => .codeBlock (i.map (fun x => x.map nulFix)) (l.map nulFix)
  | .htmlBlock s => .htmlBlock (s.map nulFix)
  | .blockQuote bs => .blockQuote (bs.map nulBlock)
  | .list k t items => .list k t (items.map (fun it => it.map nulBlock))
  | x => x

def nulDoc (d : List CommonMark.Block) : List CommonMark.Block := d.map nulBlock

def eqModNul (a b : String) : Bool := a.map nulFix == b.map nulFix

/-! ## Inline model (S7) -/

inductive Tok where
  | txt (s : String)
  | node (i : CommonMark.Inline)
  | delim (c : Char) (n : Nat) (orig : Nat) (co : Bool) (cc : Bool)

instance : Inhabited Tok := ⟨Tok.txt ""⟩

def isAsciiPunct (c : Char) : Bool :=
  let n := c.toNat
  (33 ≤ n && n ≤ 47) || (58 ≤ n && n ≤ 64) || (91 ≤ n && n ≤ 96) || (123 ≤ n && n ≤ 126)

def gc (a : Array Char) (i : Nat) : Char := a.getD i ' '
def prevC (a : Array Char) (i : Nat) : Char := if i == 0 then ' ' else a.getD (i-1) ' '
def isWsC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

partial def spanW (a : Array Char) (i : Nat) (p : Char → Bool) : Nat :=
  if i < a.size && p (a.getD i ' ') then spanW a (i+1) p else i

def sub (a : Array Char) (i j : Nat) : String := String.mk (a.extract i j).toList
def rep (n : Nat) (c : Char) : String := String.mk (List.replicate n c)
def hasAt (a : Array Char) (i : Nat) (p : List Char) : Bool :=
  (a.extract i (i + p.length)).toList == p

partial def findSeq (a : Array Char) (i : Nat) (p : List Char) : Option Nat :=
  if i + p.length > a.size then none
  else if hasAt a i p then some i else findSeq a (i+1) p

def codeToChar (n : Nat) : Char :=
  if n == 0 || n > 0x10FFFF || (0xD800 ≤ n && n ≤ 0xDFFF) then '�' else Char.ofNat n

def isHex (c : Char) : Bool :=
  c.isDigit || (c.toNat ≥ 97 && c.toNat ≤ 102) || (c.toNat ≥ 65 && c.toNat ≤ 70)
def hexV (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 55

/-- S7.2. `none`: a named reference `&name;` (spec.md does not list the valid names, so
whether it is replaced cannot be told); `some none`: the `&` is literal. -/
def entityAt (a : Array Char) (i : Nat) : Option (Option (Char × Nat)) :=
  if i + 1 < a.size && gc a (i+1) == '#' then
    let x := gc a (i+2)
    if i + 2 < a.size && (x == 'x' || x == 'X') then
      let j := spanW a (i+3) isHex
      if j - (i+3) ≥ 1 && j - (i+3) ≤ 6 && j < a.size && gc a j == ';' then
        some (some (codeToChar ((a.extract (i+3) j).foldl (fun acc c => acc*16 + hexV c) 0), j+1))
      else some none
    else
      let j := spanW a (i+2) Char.isDigit
      if j - (i+2) ≥ 1 && j - (i+2) ≤ 7 && j < a.size && gc a j == ';' then
        some (some (codeToChar ((a.extract (i+2) j).foldl (fun acc c => acc*10 + (c.toNat - 48)) 0), j+1))
      else some none
  else
    let j := spanW a (i+1) Char.isAlphanum
    if j > i+1 && j < a.size && gc a j == ';' then none else some none

def runLen (a : Array Char) (i : Nat) (c : Char) : Nat := spanW a i (· == c) - i

partial def findRun (a : Array Char) (j hi k : Nat) : Option Nat :=
  if j ≥ hi then none else
  if gc a j == '`' then
    let r := runLen a j '`'
    if r == k then some j else findRun a (j + r) hi k
  else findRun a (j+1) hi k

/-- S7.3 content normalisation. -/
def codeContent (s : List Char) : String :=
  let t := s.map (fun c => if c == '\n' then ' ' else c)
  let allSp := t.all (· == ' ')
  match t with
  | ' ' :: _ => if !allSp && t.getLast? == some ' ' then String.mk (t.drop 1).dropLast else String.mk t
  | _ => String.mk t

def isSchemeC (c : Char) : Bool := c.isAlphanum || c == '+' || c == '.' || c == '-'
def isAbsUri (s : List Char) : Bool :=
  let sch := s.takeWhile (· != ':')
  match s.drop sch.length with
  | ':' :: _ => sch.length ≥ 2 && sch.length ≤ 32 &&
      (match sch with
       | c :: _ => c.isAlpha
       | [] => false) && sch.all isSchemeC
  | _ => false
def emailLocal (c : Char) : Bool := c.isAlphanum || ".!#$%&'*+/=?^_`{|}~-".toList.contains c
def okLabel (l : List Char) : Bool :=
  !l.isEmpty && l.length ≤ 63 && l.all (fun c => c.isAlphanum || c == '-') &&
    l.head? != some '-' && l.getLast? != some '-'
def isEmail (s : List Char) : Bool :=
  let loc := s.takeWhile (· != '@')
  match s.drop loc.length with
  | '@' :: dom => !loc.isEmpty && loc.all emailLocal &&
      ((String.mk dom).splitOn ".").all (fun p => okLabel p.toList)
  | _ => false

/-- S7.7 autolink starting at `<`. -/
def autolinkAt (a : Array Char) (i : Nat) : Option (CommonMark.Inline × Nat) :=
  let j := spanW a (i+1) (fun c => c != '>' && c != '<' && !isWsC c && c.toNat ≥ 0x20 && c.toNat != 0x7f)
  if j < a.size && gc a j == '>' then
    let s := (a.extract (i+1) j).toList
    if isAbsUri s then some (.link (String.mk s) none [.text (String.mk s)], j+1)
    else if isEmail s then some (.link ("mailto:" ++ String.mk s) none [.text (String.mk s)], j+1)
    else none
  else none

def isAttrStart (c : Char) : Bool := c.isAlpha || c == '_' || c == ':'
def isAttrC (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == ':' || c == '-'

def attrValue (a : Array Char) (i : Nat) : Option Nat :=
  let c := gc a i
  if i ≥ a.size then none
  else if c == '"' || c == '\'' then
    match findSeq a (i+1) [c] with
    | some j => some (j+1)
    | none => none
  else
    let j := spanW a i (fun d => !isWsC d && d != '"' && d != '\'' && d != '=' && d != '<' && d != '>' && d != '`')
    if j > i then some j else none

partial def attrs (a : Array Char) (i : Nat) : Option Nat :=
  let j := spanW a i isWsC
  if j > i && j < a.size && isAttrStart (gc a j) then
    let k := spanW a (j+1) isAttrC
    let k2 := spanW a k isWsC
    if k2 < a.size && gc a k2 == '=' then
      match attrValue a (spanW a (k2+1) isWsC) with
      | some k4 => attrs a k4
      | none => none
    else attrs a k
  else some i

/-- S7.8 (source-1.md "Raw HTML"): end of the HTML construct starting at `<`. -/
def htmlEnd (a : Array Char) (i : Nat) : Option Nat :=
  let c1 := gc a (i+1)
  if i + 1 ≥ a.size then none
  else if c1 == '/' then
    if i + 2 < a.size && (gc a (i+2)).isAlpha then
      let j := spanW a (spanW a (i+3) (fun c => c.isAlphanum || c == '-')) isWsC
      if j < a.size && gc a j == '>' then some (j+1) else none
    else none
  else if c1 == '?' then (findSeq a (i+2) ['?', '>']).map (· + 2)
  else if c1 == '!' then
    if hasAt a i "<!-->".toList then some (i+5)
    else if hasAt a i "<!--->".toList then some (i+6)
    else if hasAt a i "<!--".toList then (findSeq a (i+4) "-->".toList).map (· + 3)
    else if hasAt a i "<![CDATA[".toList then (findSeq a (i+9) "]]>".toList).map (· + 3)
    else if i + 2 < a.size && (gc a (i+2)).isAlpha then (findSeq a (i+2) ['>']).map (· + 1)
    else none
  else if c1.isAlpha then
    let n := spanW a (i+2) (fun c => c.isAlphanum || c == '-')
    match attrs a n with
    | none => none
    | some p =>
      let j := spanW a p isWsC
      if j + 1 < a.size && gc a j == '/' && gc a (j+1) == '>' then some (j+2)
      else if j < a.size && gc a j == '>' then some (j+1) else none
  else none

/-- `none`: cannot tell; `some none`: not this construct. -/
abbrev Res (α : Type) := Option (Option α)

partial def readDest (a : Array Char) (i : Nat) (depth : Nat) (acc : String) : Res (String × Nat) :=
  if i ≥ a.size then (if depth == 0 then some (some (acc, i)) else some none) else
  let c := gc a i
  if c == '\\' && i+1 < a.size && isAsciiPunct (gc a (i+1)) then readDest a (i+2) depth (acc.push (gc a (i+1)))
  else if c == '&' then
    match entityAt a i with
    | none => none
    | some none => readDest a (i+1) depth (acc.push '&')
    | some (some (ch, j)) => readDest a j depth (acc.push ch)
  else if isWsC c || c.toNat < 0x20 || c.toNat == 0x7f then
    (if depth == 0 then some (some (acc, i)) else some none)
  else if c == '(' then readDest a (i+1) (depth+1) (acc.push c)
  else if c == ')' then
    (if depth == 0 then some (some (acc, i)) else readDest a (i+1) (depth-1) (acc.push c))
  else readDest a (i+1) depth (acc.push c)

partial def readAngle (a : Array Char) (i : Nat) (acc : String) : Res (String × Nat) :=
  if i ≥ a.size then some none else
  let c := gc a i
  if c == '>' then some (some (acc, i+1))
  else if c == '<' || c == '\n' then some none
  else if c == '\\' && i+1 < a.size && isAsciiPunct (gc a (i+1)) then readAngle a (i+2) (acc.push (gc a (i+1)))
  else if c == '&' then
    match entityAt a i with
    | none => none
    | some none => readAngle a (i+1) (acc.push '&')
    | some (some (ch, j)) => readAngle a j (acc.push ch)
  else readAngle a (i+1) (acc.push c)

partial def readTitle (a : Array Char) (i : Nat) (close opn : Char) (acc : String) : Res (String × Nat) :=
  if i ≥ a.size then some none else
  let c := gc a i
  if c == close then some (some (acc, i+1))
  else if opn == '(' && c == '(' then some none
  else if c == '\\' && i+1 < a.size && isAsciiPunct (gc a (i+1)) then
    readTitle a (i+2) close opn (acc.push (gc a (i+1)))
  else if c == '&' then
    match entityAt a i with
    | none => none
    | some none => readTitle a (i+1) close opn (acc.push '&')
    | some (some (ch, j)) => readTitle a j close opn (acc.push ch)
  else readTitle a (i+1) close opn (acc.push c)

/-- S7.5 inline link tail after `](`. -/
def linkTail (a : Array Char) (k : Nat) : Res (String × Option String × Nat) :=
  let i := spanW a k isWsC
  if i < a.size && gc a i == ')' then some (some ("", none, i+1)) else
  let r := if i < a.size && gc a i == '<' then readAngle a (i+1) "" else readDest a i 0 ""
  match r with
  | none => none
  | some none => some none
  | some (some (d, j)) =>
    -- an empty destination not followed by `)`: not modelled
    if j == i then none else
    let j2 := spanW a j isWsC
    let c := gc a j2
    if j2 < a.size && c == ')' then some (some (d, none, j2+1))
    else if j2 > j && j2 < a.size && (c == '"' || c == '\'' || c == '(') then
      match readTitle a (j2+1) (if c == '(' then ')' else c) c "" with
      | none => none
      | some none => some none
      | some (some (t, j3)) =>
        let j4 := spanW a j3 isWsC
        if j4 < a.size && gc a j4 == ')' then some (some (d, some t, j4+1)) else some none
    else some none

/-- Closing bracket of link text; nested brackets, code spans and `<` in link text are not
modelled (cannot tell). -/
partial def findClose (a : Array Char) (j : Nat) : Res Nat :=
  if j ≥ a.size then some none else
  let c := gc a j
  if c == '\\' then findClose a (j+2)
  else if c == '[' || c == '`' || c == '<' then none
  else if c == ']' then some (some j)
  else findClose a (j+1)

def tokInls (ts : List Tok) : List CommonMark.Inline :=
  ts.map (fun t => match t with
    | .txt s => .text s
    | .node i => i
    | .delim c n _ _ _ => .text (rep n c))

def rule3Fail (oo oc : Nat) (openerCloses closerOpens : Bool) : Bool :=
  (openerCloses || closerOpens) && (oo + oc) % 3 == 0 && !(oo % 3 == 0 && oc % 3 == 0)

partial def findOpener (ts : Array Tok) (j : Nat) (c : Char) (o : Nat) (co : Bool) : Option Nat :=
  if j == 0 then none else
  match ts[j-1]! with
  | .delim c' n' o' co' cc' =>
    if c' == c && co' && n' > 0 && !rule3Fail o' o cc' co then some (j-1)
    else findOpener ts (j-1) c o co
  | _ => findOpener ts (j-1) c o co

/-- S7.4 matching of delimiter runs. -/
partial def emphLoop (ts : Array Tok) (i : Nat) : Array Tok :=
  if i ≥ ts.size then ts else
  match ts[i]! with
  | .delim c n o co cc =>
    if !cc then emphLoop ts (i+1) else
    match findOpener ts i c o co with
    | none =>
      if co then emphLoop ts (i+1) else emphLoop (ts.set! i (.txt (rep n c))) (i+1)
    | some j =>
      match ts[j]! with
      | .delim _ n2 o2 co2 cc2 =>
        let use := if n ≥ 2 && n2 ≥ 2 then 2 else 1
        let inner := tokInls (ts.extract (j+1) i).toList
        let nd : CommonMark.Inline := if use == 2 then .strong inner else .emph inner
        let pre := ts.extract 0 j ++ (if n2 > use then #[Tok.delim c (n2 - use) o2 co2 cc2] else #[])
        let post := (if n > use then #[Tok.delim c (n - use) o co cc] else #[]) ++ ts.extract (i+1) ts.size
        emphLoop (pre ++ #[Tok.node nd] ++ post) (pre.size + 1)
      | _ => ts
  | _ => emphLoop ts (i+1)

def procEmph (ts : Array Tok) : List CommonMark.Inline := normInls (tokInls (emphLoop ts 0).toList)

partial def scan (a : Array Char) (math : Bool) (i hi : Nat) (acc : Array Tok) : Option (Array Tok) :=
  if i ≥ hi then some acc else
  let c := gc a i
  if c == '\\' then
    if i + 1 < hi then
      let n := gc a (i+1)
      if n == '\n' then
        -- S7.9 does not say whether spaces before a backslash break are kept
        if prevC a i == ' ' then none
        else scan a math (i+2) hi (acc.push (.node .lineBreak))
      else if isAsciiPunct n then scan a math (i+2) hi (acc.push (.txt (String.singleton n)))
      else scan a math (i+1) hi (acc.push (.txt "\\"))
    else scan a math (i+1) hi (acc.push (.txt "\\"))
  else if c == ' ' then
    let j := spanW a i (· == ' ')
    if j < hi && gc a j == '\n' then
      scan a math (j+1) hi (acc.push (.node (if j - i ≥ 2 then .lineBreak else .softBreak)))
    else scan a math j hi (acc.push (.txt (rep (j - i) ' ')))
  else if c == '\n' then
    -- S7.9 speaks of spaces only: a tab before a line ending is not modelled
    if prevC a i == '\t' then none else scan a math (i+1) hi (acc.push (.node .softBreak))
  else if c == '`' then
    let k := runLen a i '`'
    match findRun a (i+k) hi k with
    | some j => scan a math (j+k) hi (acc.push (.node (.code (codeContent (a.extract (i+k) j).toList))))
    | none => scan a math (i+k) hi (acc.push (.txt (rep k '`')))
  else if c == '&' then
    match entityAt a i with
    | none => none
    | some none => scan a math (i+1) hi (acc.push (.txt "&"))
    | some (some (ch, j)) => scan a math j hi (acc.push (.txt (String.singleton ch)))
  else if c == '*' || c == '_' then
    let k := runLen a i c
    let pv := prevC a i
    let nx := gc a (i+k)
    -- Unicode whitespace/punctuation classes beyond ASCII are not modelled
    if pv.toNat ≥ 128 || nx.toNat ≥ 128 then none else
    let pw := isWsC pv
    let nw := isWsC nx
    let pp := isAsciiPunct pv
    let np := isAsciiPunct nx
    let left := !nw && (!np || pw || pp)
    let right := !pw && (!pp || nw || np)
    let co := if c == '*' then left else left && (!right || pp)
    let cc := if c == '*' then right else right && (!left || np)
    scan a math (i+k) hi (acc.push (.delim c k k co cc))
  else if c == '<' then
    -- S7.8 defers the declaration form `<!` + letters to source-1.md, which is not given
    -- here; spec.md does not say whether a lowercase letter starts one: cannot tell
    if i + 2 < hi && gc a (i+1) == '!' && (gc a (i+2)).isAlpha && !(gc a (i+2)).isUpper then none else
    match autolinkAt a i with
    | some (nd, j) => scan a math j hi (acc.push (.node nd))
    | none =>
      match htmlEnd a i with
      | some j => if j ≤ hi then scan a math j hi (acc.push (.node (.htmlInline (sub a i j)))) else none
      | none => scan a math (i+1) hi (acc.push (.txt "<"))
  else if c == '[' || (c == '!' && i + 1 < hi && gc a (i+1) == '[') then
    let b := if c == '[' then i else i+1
    match findClose a (b+1) with
    | none => none
    | some none => scan a math (i+1) hi (acc.push (.txt (String.singleton c)))
    | some (some j) =>
      if j + 1 < a.size && gc a (j+1) == '(' then
        match linkTail a (j+2) with
        | none => none
        | some none => scan a math (i+1) hi (acc.push (.txt (String.singleton c)))
        | some (some (d, t, e)) =>
          match scan a math (b+1) j #[] with
          | none => none
          | some inner =>
            let content := procEmph inner
            let nd : CommonMark.Inline := if c == '[' then .link d t content else .image d t content
            scan a math e hi (acc.push (.node nd))
      else scan a math (i+1) hi (acc.push (.txt (String.singleton c)))
  else if c == '$' && math then
    let k := runLen a i '$'
    match findSeq a (i+k) ['$'] with
    | some j =>
      let pv := prevC a i
      let nx := gc a (j+k)
      -- md4c's flanking test (md4c.c, `$` marks): whitespace or punctuation outside each run
      if (isWsC pv || isAsciiPunct pv) && (isWsC nx || isAsciiPunct nx) then
        let body := (a.extract (i+k) j).toList.map (fun d => if d == '\n' then ' ' else d)
        scan a math (j+k) hi (acc.push (.node (.math (k == 2) (String.mk body))))
      else scan a math (i+k) hi (acc.push (.txt (rep k '$')))
    | none => scan a math (i+k) hi (acc.push (.txt (rep k '$')))
  else scan a math (i+1) hi (acc.push (.txt (String.singleton c)))

partial def dollarRuns : List Char → List Nat
  | [] => []
  | '$' :: r =>
    let k := (r.takeWhile (· == '$')).length + 1
    k :: dollarRuns (r.drop (k-1))
  | _ :: r => dollarRuns r

/-- Math inputs modelled: exactly two `$` runs of the same length (1 or 2); other constructs
that could compete with the span (code, HTML, links, escapes, entities) are not modelled. -/
def mathOk (raw : List Char) : Bool :=
  match dollarRuns raw with
  | [] => true
  | [k1, k2] => k1 == k2 && k1 ≤ 2 &&
      raw.all (fun c => c.toNat < 128 && c != '`' && c != '<' && c != '[' && c != '\\' && c != '&')
  | _ => false

def inlineModel (raw : String) (math : Bool) : Option (List CommonMark.Inline) :=
  if math && !mathOk raw.toList then none else
  let a := raw.toList.toArray
  match scan a math 0 a.size #[] with
  | none => none
  | some ts => some (procEmph ts)

/-! ## Line helpers -/

/-- Lines of a document: a final line ending does not start another line. -/
def docLines (s : String) : List String :=
  let ls := s.splitOn "\n"
  if s.endsWith "\n" then ls.dropLast else ls

def isBlankL (l : String) : Bool := l.toList.all isSpT
def joinLines (ls : List String) : String := "\n".intercalate ls
def trimBlankLines (ls : List String) : List String :=
  ((ls.dropWhile isBlankL).reverse.dropWhile isBlankL).reverse

def containerChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '>' || c == '-' || c == '+' || c == '*' || c.isDigit || c == '.' || c == ')'
/-- No tab among the leading indentation and container markers of the line (tabs there
count by columns, S4.4, and are handled by `tabVariant`); tabs in content are allowed. -/
def tabsInContent (l : String) : Bool := !((l.toList.takeWhile containerChar).contains '\t')

def leadCols : List Char → Nat → Nat
  | ' ' :: r, c => leadCols r (c+1)
  | '\t' :: r, c => leadCols r (c + 4 - c % 4)
  | _, c => c

def trimNl (s : String) : String := String.mk ((s.toList.reverse.dropWhile (· == '\n')).reverse)

/-! ## Inline properties -/

/-- Raw content of a document that is one paragraph: lines with initial spaces/tabs removed,
final spaces/tabs removed (S5.8). `none` when the first line may start a link reference
definition (S5.7), which would not be part of the paragraph. -/
def paragraphRaw (s : String) : Option String :=
  let ls := trimBlankLines (docLines (normLineEndings s))
  match ls with
  | [] => none
  | l0 :: _ =>
    if ls.any isBlankL then none else
    if (l0.toList.dropWhile isSpT).head? == some '[' then none else
    let raw := joinLines (ls.map (fun l => String.mk (l.toList.dropWhile isSpT)))
    some (String.mk (trimSpT raw.toList))

def checkInline (math : Bool) (s : String) (d : List CommonMark.Block) : Except String Unit :=
  match paragraphRaw s with
  | none => .ok ()
  | some raw =>
    match normDoc d with
    | [.paragraph c] =>
      match inlineModel raw math with
      -- a construct the model does not cover (it says where): cannot tell
      | none => .ok ()
      | some e =>
        if nulInls c == nulInls e then .ok () else
        .error s!"input {repr s}: paragraph inlines {repr c}, expected {repr e}"
    -- the lines form other blocks (S5, S6), checked by the block properties
    | _ => .ok ()

/-- S7.1-S7.10: a document that is one paragraph has the inlines given by the inline rules
(escapes, references, code spans, emphasis, links, images, autolinks, raw HTML, breaks,
text). -/
def inlineParagraph (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  checkInline false s (CommonMark.parseDocument s)

/-- S8.3 (with S7): with the math option, `$`/`$$` spans with the adjacency rule give math. -/
def inlineParagraphMath (p : BenchInput.CommonMark_parseDocumentWith) : Except String Unit :=
  if !p.1.math || p.1.gfmStrikethrough || p.1.gfmTables then .ok () else
  checkInline true p.2 (CommonMark.parseDocumentWith p.1 p.2)

/-! ## Block properties -/

/-- S5.4/S4.4: a document whose non-blank lines are all indented 4+ columns is one code
block: lines minus 4 columns, each ending in a line feed, without leading/trailing blank
lines. -/
def indentedCode (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let ls := trimBlankLines (docLines (normLineEndings s))
  if ls.isEmpty then .ok () else
  if !(ls.all (fun l => isBlankL l || (strip4 l.toList 0).isSome)) then .ok () else
  let lit := String.join (ls.map (fun l => String.mk ((strip4 l.toList 0).getD []) ++ "\n"))
  let d := nulDoc (normDoc (CommonMark.parseDocument s))
  let e := [CommonMark.Block.codeBlock none (lit.map nulFix)]
  if d == e then .ok () else
  .error s!"input {repr s}: expected {showDoc e}, got {showDoc d}"

def fenceOpen (l : List Char) : Option (Nat × Char × Nat × List Char) :=
  let p := spanSp l
  if p.1 > 3 then none else
  match p.2 with
  | c :: _ =>
    if c == '`' || c == '~' then
      let k := (p.2.takeWhile (· == c)).length
      let rest := p.2.drop k
      if k ≥ 3 && !(c == '`' && rest.contains '`') then some (p.1, c, k, rest) else none
    else none
  | [] => none

def isClosingFence (c : Char) (k : Nat) (l : List Char) : Bool :=
  let p := spanSp l
  let run := (p.2.takeWhile (· == c)).length
  p.1 ≤ 3 && run ≥ k && (p.2.drop run).all isSpT

/-- Remove up to `n` columns of indentation; a tab counts as spaces to the next tab stop
(S4.4). `none` when a tab is only partly removed: S5.5/S4.4 do not say how the rest of
the line's indentation is written then. -/
def stripUpTo (n : Nat) : List Char → Nat → Option (List Char)
  | ' ' :: r, col => if col < n then stripUpTo n r (col + 1) else some (' ' :: r)
  | '\t' :: r, col =>
    if col < n then
      let w := 4 - col % 4
      if col + w ≤ n then stripUpTo n r (col + w) else none
    else some ('\t' :: r)
  | l, _ => some l

partial def decodeInfo (a : Array Char) (i : Nat) (acc : String) : Option String :=
  if i ≥ a.size then some acc else
  let c := gc a i
  if c == '\\' && i+1 < a.size && isAsciiPunct (gc a (i+1)) then decodeInfo a (i+2) (acc.push (gc a (i+1)))
  else if c == '&' then
    match entityAt a i with
    | none => none
    | some none => decodeInfo a (i+1) (acc.push '&')
    | some (some (ch, j)) => decodeInfo a j (acc.push ch)
  else decodeInfo a (i+1) (acc.push c)

/-- S5.5: a document starting with an opening fence: code block with the content lines up to
a closing fence (same char, at least as long), up to N spaces removed, each ending in a line
feed; unclosed runs to the end; the language word is the info string's first word; after
the closing fence the rest is parsed on its own. -/
def fencedCode (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let v := normLineEndings s
  match docLines v with
  | [] => .ok ()
  | l0 :: more =>
    match fenceOpen l0.toList with
    | none => .ok ()
    | some (n, c, k, info) =>
      let content := more.takeWhile (fun l => !isClosingFence c k l.toList)
      let after := more.drop content.length
      let stripped := content.map (fun l => stripUpTo n l.toList 0)
      -- a partly removed tab: cannot tell (see stripUpTo)
      if stripped.any Option.isNone then .ok () else
      let lit := String.join (stripped.map (fun l => String.mk (l.getD []) ++ "\n"))
      let tailExp := match after with
        | [] => []
        | _ :: r => normDoc (CommonMark.parseDocument (joinLines r))
      let d := normDoc (CommonMark.parseDocument s)
      match d with
      | .codeBlock inf l :: t =>
        if !eqModNul l lit then .error s!"input {repr s}: literal {repr l}, expected {repr lit}"
        else if t != tailExp then .error s!"input {repr s}: blocks after the fence {showDoc t}, expected {showDoc tailExp}"
        else
          let gotWord := firstWord (inf.getD "").toList
          let infoT := trimSpT info
          if infoT.isEmpty then
            (if gotWord.isEmpty then .ok () else
              .error s!"input {repr s}: no info string, but info is {repr inf}")
          else
            match decodeInfo infoT.toArray 0 "" with
            -- a named entity reference: cannot tell (S7.2)
            | none => .ok ()
            | some dec =>
              let expW := String.mk (firstWord dec.toList)
              if eqModNul (String.mk gotWord) expW then .ok () else
              .error s!"input {repr s}: info first word expected {repr expW}, info is {repr inf}"
      | _ => .error s!"input {repr s}: expected a code block first, got {showDoc d}"

def kind1Names : List String := ["pre", "script", "style", "textarea"]
/-- The kind-6 names that spec.md names (S5.6). -/
def kind6Names : List String := ["div", "table", "p", "ul", "h1"]

def nameEndOk (rest : List Char) (allowSlash : Bool) : Bool :=
  match rest with
  | [] => true
  | c :: r => c == ' ' || c == '\t' || c == '>' || (allowSlash && c == '/' && r.take 1 == ['>'])

def lowerL (l : List Char) : List Char := l.map Char.toLower

/-- S5.6 start condition of the line part `r` (starting at `<`); 7 only for a complete
tag line. `none` also where the kind cannot be told (a kind-6 name spec.md does not list;
`<!` followed by a lowercase letter, see below). -/
def htmlKind (r : List Char) : Option Nat :=
  let lw := lowerL r
  if kind1Names.any (fun nm => let p := '<' :: nm.toList; p.isPrefixOf lw && nameEndOk (lw.drop p.length) false) then some 1
  else if "<!--".toList.isPrefixOf r then some 2
  else if "<?".toList.isPrefixOf r then some 3
  else if "<![CDATA[".toList.isPrefixOf r then some 5
  -- S5.6 kind 4 says "an ASCII letter", but the declaration form is the one of
  -- source-1.md (not given); whether a lowercase letter starts one cannot be told
  else if (match r with
      | '<' :: '!' :: c :: _ => c.isAlpha && !c.isUpper
      | _ => false) then none
  else if (match r with
      | '<' :: '!' :: c :: _ => c.isAlpha
      | _ => false) then some 4
  else
    let afterLt := match lw with
      | '<' :: '/' :: t => t
      | '<' :: t => t
      | _ => []
    let nm := afterLt.takeWhile Char.isAlphanum
    let isClose := match lw with
      | '<' :: '/' :: _ => true
      | _ => false
    -- S5.6 lists `/>` after the name, but a closing tag `</name/>` is not a well-formed
    -- tag; whether that form starts a kind-6 block is left unclear, so it is not checked
    if isClose && !nm.isEmpty && kind6Names.contains (String.mk nm)
        && (afterLt.drop nm.length).take 1 == ['/'] then none
    else if !nm.isEmpty && kind6Names.contains (String.mk nm) && nameEndOk (afterLt.drop nm.length) true then some 6
    else
      let a := r.toArray
      match htmlEnd a 0 with
      | some e =>
        let openOrClose := match r with
          | '<' :: c :: _ => c.isAlpha || c == '/'
          | _ => false
        if openOrClose && (r.drop e).all isSpT && !(kind1Names.contains (String.mk nm)) then some 7 else none
      | none => none

def containsSeq (l p : List Char) : Bool :=
  match l with
  | [] => p.isEmpty
  | _ :: r => p.isPrefixOf l || containsSeq r p

def kind1Ends : List String := ["</pre>", "</script>", "</style>", "</textarea>"]

def endMarkerHit (k : Nat) (l : List Char) : Bool :=
  match k with
  | 1 => kind1Ends.any (fun m => containsSeq l m.toList)
  | 2 => containsSeq l "-->".toList
  | 3 => containsSeq l "?>".toList
  | 4 => l.contains '>'
  | 5 => containsSeq l "]]>".toList
  | _ => false

/-- A line holding a kind-1 end tag written in another case only. -/
def kind1EndOtherCase (l : List Char) : Bool :=
  kind1Ends.any (fun m => containsSeq (lowerL l) m.toList) && !endMarkerHit 1 l

/-- S5.6: a document starting with an HTML block start condition: an htmlBlock of the lines up
to the end condition (kinds 1-5: the line holding the end marker; 6-7: before a blank line),
then the rest parsed on its own. -/
def htmlBlockStart (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let v := normLineEndings s
  match docLines v with
  | [] => .ok ()
  | l0 :: more =>
    let p := spanSp l0.toList
    if p.1 > 3 then .ok () else
    match htmlKind p.2 with
    | none => .ok ()
    | some k =>
      -- S5.6 says tag-name matching is case-insensitive in the start conditions, but leaves
      -- open whether a kind-1 end tag in another case (`</sCRiPt>`) ends the block: such
      -- documents are left unchecked
      if k == 1 && (l0 :: more).any (fun l => kind1EndOtherCase l.toList) then .ok () else
      let split : List String × List String :=
        if k ≤ 5 then
          if endMarkerHit k l0.toList then ([l0], more) else
          let inner := more.takeWhile (fun l => !endMarkerHit k l.toList)
          match more.drop inner.length with
          | [] => (l0 :: inner, [])
          | e :: r => (l0 :: inner ++ [e], r)
        else
          let inner := more.takeWhile (fun l => !isBlankL l)
          (l0 :: inner, more.drop inner.length)
      let hs := trimNl (joinLines split.1)
      let tailExp := normDoc (CommonMark.parseDocument (joinLines split.2))
      let d := normDoc (CommonMark.parseDocument s)
      match d with
      | .htmlBlock h :: t =>
        if !eqModNul (trimNl h) hs then .error s!"input {repr s}: html block {repr h}, expected {repr hs}"
        else if t != tailExp then .error s!"input {repr s}: blocks after the html block {showDoc t}, expected {showDoc tailExp}"
        else .ok ()
      | _ => .error s!"input {repr s}: expected an html block (kind {k}) first, got {showDoc d}"

def labelChar (c : Char) : Bool := c.isAlphanum || c == ' '
def destOk (c : Char) : Bool :=
  !isSpT c && c != '<' && c != '(' && c != ')' && c != '\\' && c != '&' && c.toNat > 0x20 && c.toNat != 0x7f

/-- A definition line `[label]: dest` or `[label]: dest "title"` (S5.7), in the plain
forms modelled. -/
def parseDefLine (l : List Char) : Option (List Char × String × Option String) :=
  match l with
  | '[' :: r =>
    let lab := r.takeWhile labelChar
    match r.drop lab.length with
    | ']' :: ':' :: r2 =>
      let r3 := r2.dropWhile (· == ' ')
      if r3.length == r2.length || !lab.any Char.isAlphanum then none else
      let dest := r3.takeWhile destOk
      if dest.isEmpty then none else
      let r4 := r3.drop dest.length
      let r5 := r4.dropWhile (· == ' ')
      match r5 with
      | '"' :: r6 =>
        if r5.length == r4.length then none else
        let t := r6.takeWhile (fun c => c != '"' && c != '\\' && c != '&')
        match r6.drop t.length with
        | '"' :: r7 => if r7.all isSpT then some (lab, String.mk dest, some (String.mk t)) else none
        | _ => none
      | _ => if r5.all isSpT then some (lab, String.mk dest, none) else none
    | _ => none
  | _ => none

def normLabel (l : List Char) : String :=
  " ".intercalate (((String.mk (l.map Char.toLower)).splitOn " ").filter (· != ""))

def plainLinks (d : List CommonMark.Block) : List (String × Option String × String) :=
  (docInlines d).filterMap (fun i => match i with
    | .link dest t [.text x] => some (dest, t, x)
    | _ => none)

/-- S5.7/S7.5: leading definition lines produce no block, and every shortcut reference link
whose text is a defined label takes the destination and title of the first matching
definition (labels match case-insensitively, whitespace collapsed). -/
def linkRefDefs (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let v := normLineEndings s
  let ls := docLines v
  let defLines := ls.takeWhile (fun l => (parseDefLine l.toList).isSome)
  let defs := defLines.filterMap (fun l => parseDefLine l.toList)
  if defs.isEmpty then .ok () else
  let rest := ls.drop defLines.length
  -- a following line starting with a quote or parenthesis may be a title (S5.7)
  let titleNext := match rest with
    | l :: _ => (match l.toList.dropWhile isSpT with
      | c :: _ => c == '"' || c == '\'' || c == '('
      | [] => false)
    | [] => false
  if titleNext then .ok () else
  let r := joinLines rest
  -- inline links, full/collapsed references, autolinks/raw HTML and further definitions are
  -- other link sources: links cannot be told to come from these definitions
  if (r.splitOn "](").length > 1 || (r.splitOn "][").length > 1 || r.contains '<' || (r.splitOn "]:").length > 1 then .ok () else
  let d := normDoc (CommonMark.parseDocument s)
  let bad := (plainLinks d).filterMap (fun (dest, t, x) =>
    if !x.toList.all labelChar then none else
    match defs.find? (fun (lab, _, _) => normLabel lab == normLabel x.toList) with
    | none => some s!"link {repr x} has no matching definition"
    | some (_, dd, tt) =>
      if dd == dest && tt == t then none
      else some s!"link {repr x} has dest {repr dest} title {repr t}, expected {repr dd} {repr tt}")
  match bad with
  | m :: _ => .error s!"input {repr s}: {m}"
  | [] =>
    if r.contains '[' then .ok () else
    let e := normDoc (CommonMark.parseDocument r)
    if d == e then .ok () else
    .error s!"input {repr s}: definitions should give no block: got {showDoc d}, rest alone gives {showDoc e}"

def groupsOf (ls : List String) : List (List String) :=
  (ls.foldr (fun l acc =>
    if isBlankL l then (match acc with
      | [] :: _ => acc
      | _ => [] :: acc)
    else match acc with
      | g :: r => (l :: g) :: r
      | [] => [[l]]) []).filter (fun g => !g.isEmpty)

/-- S6.1: when every non-blank line has a block quote marker, each run of consecutive marked
lines is one block quote (two quotes need a blank line between them); a one-line quote holds
the blocks of the line with its marker removed. -/
def blockQuotes (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let v := normLineEndings s
  let ls := docLines v
  if ls.isEmpty || !ls.all (fun l => isBlankL l || ((bqRest l.toList).isSome && tabsInContent l)) then .ok () else
  let gs := groupsOf ls
  let d := normDoc (CommonMark.parseDocument s)
  let isQ := fun (b : CommonMark.Block) => match b with
    | .blockQuote _ => true
    | _ => false
  if d.length != gs.length || !d.all isQ then
    .error s!"input {repr s}: expected {gs.length} block quotes, got {showDoc d}" else
  -- definitions are document-wide (S5.7): with brackets, a quote's content depends on others
  if v.contains '[' then .ok () else
  let bad := (gs.zip d).filterMap (fun (g, b) => match g with
    | [l] =>
      let e := normDoc (CommonMark.parseDocument (String.mk ((bqRest l.toList).getD [])))
      if b == CommonMark.Block.blockQuote e then none else some s!"quote {repr b}, expected content {showDoc e}"
    | _ => none)
  match bad with
  | m :: _ => .error s!"input {repr s}: {m}"
  | [] => .ok ()

/-- S6.1 laziness: a quoted paragraph line followed by an unmarked paragraph line is one
block quote holding one paragraph. -/
def blockQuoteLazy (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  match docLines (normLineEndings s) with
  | [l0, l1] =>
    if !tabsInContent l0 || isBlankL l1 || (setextUnderline l1.toList).isSome || (bqRest l1.toList).isSome then .ok () else
    match bqRest l0.toList with
    | none => .ok ()
    | some x =>
      -- S5.7: quoted text starting with `[` may begin a link reference definition that the
      -- lazy line completes: cannot tell, left unchecked
      if (x.dropWhile isSpT).head? == some '[' then .ok () else
      match normDoc (CommonMark.parseDocument (String.mk x)), normDoc (CommonMark.parseDocument l1) with
      | [.paragraph _], [.paragraph _] =>
        let d := normDoc (CommonMark.parseDocument s)
        match d with
        | [.blockQuote [.paragraph _]] => .ok ()
        | _ => .error s!"input {repr s}: expected one block quote with one paragraph (lazy line), got {showDoc d}"
      | _, _ => .ok ()
  | _ => .ok ()

def kindKey (k : CommonMark.ListType) : Char × Bool :=
  match k with
  | .bullet c => (c, true)
  | .ordered _ d => (d, false)

structure LGroup where
  kind : CommonMark.ListType
  items : List String
  loose : Bool

/-- S6.2/S6.3: a document of one-line list items (and blank lines): consecutive items of the
same type form one list (another type starts a new list), the start is the first item's
number, a list is loose exactly when a blank line separates two of its items, and each item
holds the blocks of its text after the marker. -/
def listGroups (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let ls := trimBlankLines (docLines (normLineEndings s))
  if ls.isEmpty then .ok () else
  let entries : List (Option (CommonMark.ListType × List Char)) := ls.map (fun l =>
    if isBlankL l then none else
    if (spanSp l.toList).1 != 0 || isThematic l.toList || !tabsInContent l then some (.bullet ' ', []) else
    match listMarker l.toList with
    | some (k, rest) => if rest.all isSpT then some (.bullet ' ', []) else some (k, rest)
    | none => some (.bullet ' ', []))
  -- lines that are not such items: not modelled
  if entries.any (fun e => match e with
      | some (.bullet ' ', _) => true
      | _ => false) then .ok () else
  -- an item starting a fence or HTML block may take a following blank line as content
  if entries.any (fun e => match e with
      | some (_, rest) => (match rest.dropWhile (· == ' ') with
        | c :: _ => c == '`' || c == '~' || c == '<'
        | [] => false)
      | none => false) then .ok () else
  let step := fun (st : List LGroup × Bool × Bool) (e : Option (CommonMark.ListType × List Char)) =>
    let (gs, blank, skip) := st
    match e with
    | none => (gs, true, skip)
    | some (k, rest) =>
      let item := String.mk rest
      match gs with
      | g :: r =>
        if kindKey g.kind == kindKey k then ({ g with items := g.items ++ [item], loose := g.loose || blank } :: r, false, skip)
        else
          -- S6.2: an ordered item not starting with 1 cannot interrupt a paragraph; whether
          -- the previous item ends in one is not modelled
          let sk := skip || (!blank && match k with
            | .ordered n _ => n != 1
            | _ => false)
          ({ kind := k, items := [item], loose := false } :: g :: r, false, sk)
      | [] => ([{ kind := k, items := [item], loose := false }], false, skip)
  let (gsR, _, skip) := entries.foldl step ([], false, false)
  if skip then .ok () else
  let gs := gsR.reverse
  let d := normDoc (CommonMark.parseDocument s)
  let shapeOk := d.length == gs.length && (gs.zip d).all (fun (g, b) => match b with
    | .list k t items => k == g.kind && t == !g.loose && items.length == g.items.length
    | _ => false)
  if !shapeOk then
    .error s!"input {repr s}: expected lists {repr (gs.map (fun g => (g.kind, !g.loose, g.items.length)))}, got {showDoc d}" else
  -- definitions are document-wide (S5.7)
  if s.contains '[' then .ok () else
  let e := gs.map (fun g => CommonMark.Block.list g.kind (!g.loose)
    (g.items.map (fun it => normDoc (CommonMark.parseDocument it))))
  if d == e then .ok () else
  .error s!"input {repr s}: expected {showDoc e}, got {showDoc d}"

/-- S6.2: lines after a list item's first line that are indented at least W + N columns
belong to the item: the document is one list with one item. -/
def listContinuation (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  match docLines (normLineEndings s) with
  | l0 :: more@(_ :: _) =>
    if more.any isBlankL || (spanSp l0.toList).1 != 0 || isThematic l0.toList || !tabsInContent l0 then .ok () else
    match listMarker l0.toList with
    | none => .ok ()
    | some (k, rest) =>
      if rest.all isSpT then .ok () else
      let w := l0.length - rest.length - 1
      let sp := (rest.takeWhile (· == ' ')).length
      let col := if sp + 1 ≤ 4 then w + sp + 1 else w + 1
      if !more.all (fun l => leadCols l.toList 0 ≥ col) then .ok () else
      let d := normDoc (CommonMark.parseDocument s)
      match d with
      | [.list k' _ [_]] => if k' == k then .ok () else .error s!"input {repr s}: list kind {repr k'}, expected {repr k}"
      | _ => .error s!"input {repr s}: expected one list with one item, got {showDoc d}"
  | _ => .ok ()

/-- S6.3: with no blank line anywhere, every list is tight. -/
def tightWithoutBlankLines (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let ls := docLines (normLineEndings s)
  -- a line of only `>` and spaces is blank inside a block quote (S6.1)
  if ls.any (fun l => l.toList.all (fun c => isSpT c || c == '>')) then .ok () else
  let d := normDoc (CommonMark.parseDocument s)
  match (docBlocks d).find? (fun b => match b with
      | .list _ t _ => !t
      | _ => false) with
  | some b => .error s!"input {repr s} has no blank line but gave a loose list {repr b}"
  | none => .ok ()

/-- Whether a line after a paragraph line interrupts the paragraph: `some true` (thematic
break, ATX heading, fence, block quote, HTML kinds 1-6, a bullet item or an ordered item
starting with 1 with content), `some false` (indented code, other list items, plain text),
`none` where it cannot be told. -/
def interruptKind (l : List Char) : Option Bool :=
  if l.all isSpT || (setextUnderline l).isSome || !tabsInContent (String.mk l) then none
  else if leadCols l 0 ≥ 4 then some false
  else if isThematic l || (atxOpen l).isSome || (fenceOpen l).isSome || (bqRest l).isSome then some true
  else
    let p := spanSp l
    match p.2 with
    | '<' :: _ =>
      match htmlKind p.2 with
      | some k => if k ≤ 6 then some true else none
      | none => none
    | _ =>
      match listMarker l with
      | some (.bullet _, rest) => some !(rest.all isSpT)
      | some (.ordered n _, rest) => some (n == 1 && !(rest.all isSpT))
      | none => some false

partial def hasBreak (xs : List CommonMark.Inline) : Bool :=
  xs.any (fun i => match i with
    | .softBreak | .lineBreak => true
    | .emph c | .strong c | .link _ _ c | .image _ _ c => hasBreak c
    | _ => false)

/-- S5.4, S5.5, S5.6, S6.1, S6.2, S6.3, S5.1, S5.2: after a paragraph line, a block that may
interrupt a paragraph starts a new block (the rest parses on its own); indented code and
ordered items not starting with 1 (or empty items) do not, and continue the paragraph. -/
def paragraphInterruption (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let v := normLineEndings s
  match docLines v with
  | l0 :: l1 :: more =>
    -- S5.7: a first line starting with `[` may begin a link reference definition that the
    -- following lines complete (one line ending is allowed between its parts), so the
    -- first line is not then a paragraph: cannot tell, left unchecked
    if (l0.toList.dropWhile isSpT).head? == some '[' then .ok () else
    match normDoc (CommonMark.parseDocument l0) with
    | [.paragraph xs] =>
      let d := normDoc (CommonMark.parseDocument s)
      match interruptKind l1.toList with
      | some true =>
        -- definitions are document-wide (S5.7): with brackets the first line's links
        -- depend on the rest
        if v.contains '[' then .ok () else
        let e := CommonMark.Block.paragraph xs :: normDoc (CommonMark.parseDocument (joinLines (l1 :: more)))
        if d == e then .ok () else
        .error s!"input {repr s}: expected {showDoc e}, got {showDoc d}"
      | some false =>
        match d with
        | .paragraph c :: _ => if hasBreak c then .ok () else
            .error s!"input {repr s}: second line should continue the paragraph, got {showDoc d}"
        | _ => .error s!"input {repr s}: second line should continue the paragraph, got {showDoc d}"
      | none => .ok ()
    | _ => .ok ()
  | _ => .ok ()

/-- Leading whitespace with a tab spanning at most 4 columns, written as spaces. -/
def expandLead (l : List Char) : Option (List Char) :=
  let ws := l.takeWhile isSpT
  if !ws.contains '\t' then none else
  let c := leadCols ws 0
  if c ≤ 4 then some (List.replicate c ' ' ++ l.drop ws.length) else none

/-- S4.4: in indentation a tab acts as spaces up to the next tab stop: writing leading tabs
(within the first 4 columns) as those spaces gives the same document. -/
def tabVariant (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  -- leading whitespace is content (kept literally) in fenced code, HTML blocks, code spans
  -- and link titles; which lines those are cannot be told without parsing: inputs with
  -- these markers are left unchecked
  if "`~<\"'(".toList.any (fun c => s.contains c) then .ok () else
  let v := normLineEndings s
  let ls := v.splitOn "\n"
  let ch := ls.map (fun l => match expandLead l.toList with
    | some x => String.mk x
    | none => l)
  if ch == ls then .ok () else
  let v2 := joinLines ch
  let a := normDoc (CommonMark.parseDocument s)
  let b := normDoc (CommonMark.parseDocument v2)
  if a == b then .ok () else
  .error s!"input {repr s} gave {showDoc a}, with leading tabs as spaces {repr v2} gave {showDoc b}"

end BenchProps
