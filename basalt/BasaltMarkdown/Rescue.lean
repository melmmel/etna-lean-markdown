import BasaltMarkdown.Props

namespace BenchProps

/-! # Rescue properties for lean-markdown (run 20261122-225756)

Written by a reviewer who knew the dropped bugs `surrogate-char-ref`,
`unicode-classes-ascii-only` and `label-full-case-fold`. Each property judges the input it
receives: it calls `CommonMark.parseDocument` on the input and, for the second and third, on a
variant of the whole input that the cited section says gives the same result. -/

/-! ## Helpers

This file defines every helper it uses, under names that start with `rescue`, and uses nothing
of `Properties.lean`. -/

instance rescueInhabitedInline : Inhabited CommonMark.Inline := ⟨CommonMark.Inline.softBreak⟩
instance rescueInhabitedBlock : Inhabited CommonMark.Block := ⟨CommonMark.Block.thematicBreak⟩

mutual
/-- `i` with `f` applied to each of its strings. -/
partial def rescueMapInl (f : String → String) (i : CommonMark.Inline) : CommonMark.Inline :=
  match i with
  | .text s => .text (f s)
  | .code s => .code (f s)
  | .htmlInline s => .htmlInline (f s)
  | .math d s => .math d (f s)
  | .emph c => .emph (rescueMapInls f c)
  | .strong c => .strong (rescueMapInls f c)
  | .link d t c => .link (f d) (t.map f) (rescueMapInls f c)
  | .image d t c => .image (f d) (t.map f) (rescueMapInls f c)
  | x => x
/-- `xs` with `f` applied to each string, empty text nodes dropped and adjacent text nodes
joined (S3: how a run of plain text is split into text nodes is not specified). -/
partial def rescueMapInls (f : String → String) (xs : List CommonMark.Inline) :
    List CommonMark.Inline :=
  match xs with
  | [] => []
  | x :: rest =>
    let r := rescueMapInls f rest
    match rescueMapInl f x with
    | .text a =>
      if a == "" then r else
      match r with
      | .text b :: r' => .text (a ++ b) :: r'
      | _ => .text a :: r
    | y => y :: r
end

/-- `b` with `f` applied to each of its strings, and text nodes joined as in `rescueMapInls`. -/
partial def rescueMapBlk (f : String → String) (b : CommonMark.Block) : CommonMark.Block :=
  match b with
  | .paragraph c => .paragraph (rescueMapInls f c)
  | .heading l c => .heading l (rescueMapInls f c)
  | .codeBlock info lit => .codeBlock (info.map f) (f lit)
  | .blockQuote bs => .blockQuote (bs.map (rescueMapBlk f))
  | .list k t items => .list k t (items.map (fun it => it.map (rescueMapBlk f)))
  | .htmlBlock s => .htmlBlock (f s)
  | x => x

/-- The document with `f` applied to each of its strings, and adjacent text nodes joined. -/
def rescueView (f : String → String) (d : CommonMark.Document) : List CommonMark.Block :=
  List.map (rescueMapBlk f) d

def rescueShow (d : List CommonMark.Block) : String := s!"{repr d}"

mutual
/-- Every string of `i`: text, code, raw HTML, math, destinations and titles. -/
partial def rescueInlStrings (i : CommonMark.Inline) : List String :=
  match i with
  | .text s | .code s | .htmlInline s | .math _ s => [s]
  | .emph c | .strong c => rescueInlsStrings c
  | .link d t c | .image d t c => d :: t.toList ++ rescueInlsStrings c
  | _ => []
partial def rescueInlsStrings (xs : List CommonMark.Inline) : List String :=
  xs.flatMap rescueInlStrings
end

/-- Every string of `b`. -/
partial def rescueBlkStrings (b : CommonMark.Block) : List String :=
  match b with
  | .paragraph c | .heading _ c => rescueInlsStrings c
  | .codeBlock info lit => lit :: info.toList
  | .blockQuote bs => bs.flatMap rescueBlkStrings
  | .list _ _ items => items.flatMap (fun it => it.flatMap rescueBlkStrings)
  | .htmlBlock s => [s]
  | _ => []

def rescueDocStrings (d : CommonMark.Document) : List String :=
  List.flatMap rescueBlkStrings d

/-! ## S7.2, S4.3: no reference gives U+0000

S7.2: "Invalid code points and `U+0000` become `U+FFFD`." So no entity or numeric character
reference puts U+0000 into the result, and with S4.3 no other character of the input does. The
check: when the input has no U+0000, no string of the result has one. -/

def rescueNoNulFromReference (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  -- Unchecked: an input that itself holds U+0000. The property cannot tell there whether a
  -- U+0000 of the result comes from a reference or is the input's own character.
  if s.contains '\x00' then .ok () else
  match (rescueDocStrings (CommonMark.parseDocument s)).find? (fun t => t.contains '\x00') with
  | some t => .error s!"U+0000 in the result's string {repr t}; the input {repr s} has none"
  | none => .ok ()

/-! ## S7.4: flanking depends only on the class of the neighbouring character

S7.4 decides whether a delimiter run is left- or right-flanking, and whether `_` can open or
close, from three facts about the characters before and after the run: Unicode whitespace,
punctuation, or neither. So a document in which a punctuation character next to a `*` or `_` is
replaced by another punctuation character has the same emphasis structure.

The variant: every occurrence of one such character `c` replaced by `,`. Both results are
compared with `c` replaced by `,` in their strings, since the text itself differs.

`rescuePunctTable`: characters that are punctuation by their Unicode general category (P, or S,
which the CommonMark spec that S7.4 follows counts as punctuation too). Source: the Unicode
Character Database, version 16.0, `UnicodeData.txt`, field General_Category. Every character of
these ranges is assigned there with a category Pc, Pd, Ps, Pe, Pi, Pf, Po, Sm, Sc, Sk or So,
and none has a case mapping or case folding. Characters outside the table are left unchecked:
the property has no data to tell their class. -/

/-- Inclusive ranges of code points, all of category P or S (see above). -/
def rescuePunctTable : List (Nat × Nat) :=
  [(0x2010, 0x2027),  -- General Punctuation: dashes, quotation marks, daggers, bullets
   (0x2030, 0x205E),  -- General Punctuation: per mille .. vertical four dots
   (0x2190, 0x23FF),  -- Arrows, Mathematical Operators, Miscellaneous Technical
   (0x2500, 0x2775),  -- Box Drawing, Block Elements, Geometric Shapes, Misc. Symbols, Dingbats
   (0x2794, 0x27BF),  -- Dingbats (after the circled digits, which are numbers)
   (0x2800, 0x2AFF),  -- Braille Patterns, Supplemental Arrows-B, Misc. Math. Symbols-B,
                      -- Supplemental Mathematical Operators
   (0x3001, 0x3003),  -- CJK ideographic comma, full stop, ditto mark
   (0x3008, 0x3011)]  -- CJK angle, corner and lenticular brackets

def rescueIsPunct (c : Char) : Bool :=
  rescuePunctTable.any (fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2)

def rescueIsDelim (c : Char) : Bool := c == '*' || c == '_'

/-- The table's characters that stand directly before or after a `*` or `_` in the input. -/
def rescuePunctAtDelims (cs : List Char) : List Char :=
  ((cs.zip (cs.drop 1)).flatMap (fun p =>
    (if rescueIsDelim p.1 && rescueIsPunct p.2 then [p.2] else []) ++
    (if rescueIsPunct p.1 && rescueIsDelim p.2 then [p.1] else []))).eraseDups

def rescueAfterBackslash (cs : List Char) (c : Char) : Bool :=
  (cs.zip (cs.drop 1)).any (fun p => p.1 == '\\' && p.2 == c)

def rescueSwap (c : Char) (s : String) : String :=
  String.ofList (s.toList.map (fun x => if x == c then ',' else x))

/-- The characters whose replacement the property checks. -/
def rescuePunctPlaces (s : String) : List Char :=
  let cs := s.toList
  -- Unchecked: an input that holds `,` itself. A link label with `c` and one with `,` would
  -- become equal in the variant (S5.7), and the property cannot tell which texts are labels.
  if cs.contains ',' then [] else
  -- Unchecked: a character that also stands after a backslash. `\,` is a backslash escape
  -- (S7.1) and `\` before `c` is a literal backslash, so the replacement changes another rule.
  -- At most 8 characters per input, to keep one input quick.
  ((rescuePunctAtDelims cs).filter (fun c => !rescueAfterBackslash cs c)).take 8

def rescueFlankingPunctuation (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let d := CommonMark.parseDocument s
  (rescuePunctPlaces s).foldl (fun acc c =>
    match acc with
    | .error e => .error e
    | .ok () =>
      let a := rescueView (rescueSwap c) d
      let b := rescueView (rescueSwap c) (CommonMark.parseDocument (rescueSwap c s))
      if a == b then .ok () else
        .error (s!"with the punctuation character {repr c} replaced by ',' the result changes: "
          ++ s!"{rescueShow a} against {rescueShow b}, input {repr s}")) (.ok ())

/-! ## S5.7: link labels match after Unicode case folding

S5.7: "Labels match after Unicode case folding, trimming, and collapsing internal whitespace".
So a label and its case folding match the same definitions, and a document in which the text
between `[` and `]` is replaced by its case folding resolves every reference as before.

Two variants: the bracketed texts not directly followed by `:` folded (the references), and
those directly followed by `:` folded (the definitions' labels). Folding both at once would
keep a definition and its reference equal whatever the folding is. A bracketed text may also be
shown as link text, so both results are compared with their strings folded.

`rescueFoldChar`: full case foldings. Source: the Unicode Character Database, version 16.0,
`CaseFolding.txt`, lines of status C (common) and F (full). Each entry below is such a line,
and no result of an entry is itself folded further. Characters outside the table are left as
they are: the property has no data for them, so their folding is unchecked. -/

def rescueFoldChar (c : Char) : List Char :=
  let n := c.toNat
  if 0x41 ≤ n && n ≤ 0x5A then [Char.ofNat (n + 0x20)]            -- A..Z
  else if n == 0xB5 then [Char.ofNat 0x3BC]                        -- micro sign to mu
  else if 0xC0 ≤ n && n ≤ 0xDE && n != 0xD7 then [Char.ofNat (n + 0x20)]  -- Latin-1 capitals
  else if n == 0xDF then ['s', 's']                                -- sharp s
  else if n == 0x149 then [Char.ofNat 0x2BC, 'n']                  -- n preceded by apostrophe
  else if n == 0x17F then ['s']                                    -- long s
  else if n == 0x1F0 then ['j', Char.ofNat 0x30C]                  -- j with caron
  else if 0x391 ≤ n && n ≤ 0x3A9 && n != 0x3A2 then [Char.ofNat (n + 0x20)]  -- Greek capitals
  else if n == 0x3C2 then [Char.ofNat 0x3C3]                       -- final sigma
  else if 0x400 ≤ n && n ≤ 0x40F then [Char.ofNat (n + 0x50)]      -- Cyrillic capitals
  else if 0x410 ≤ n && n ≤ 0x42F then [Char.ofNat (n + 0x20)]      -- Cyrillic capitals
  else if n == 0x1E9E then ['s', 's']                              -- capital sharp s
  else if n == 0x212A then ['k']                                   -- Kelvin sign
  else if n == 0x212B then [Char.ofNat 0xE5]                       -- Angstrom sign
  else if n == 0xFB00 then ['f', 'f']                              -- ligatures
  else if n == 0xFB01 then ['f', 'i']
  else if n == 0xFB02 then ['f', 'l']
  else if n == 0xFB03 then ['f', 'f', 'i']
  else if n == 0xFB04 then ['f', 'f', 'l']
  else if n == 0xFB05 || n == 0xFB06 then ['s', 't']
  else [c]

def rescueFoldChars (l : List Char) : List Char := l.flatMap rescueFoldChar

def rescueFoldStr (s : String) : String := String.ofList (rescueFoldChars s.toList)

/-- `cs` with the text of each `[...]` replaced by its case folding: of those directly followed
by `:` when `defs`, of the others when not. The second part is how many texts changed.

A bracketed text is taken only up to the next `[`, `]` or backslash, so it is a whole link
label wherever it is one. Unchecked: a text with `&` or `<`. Entity names and the names inside
tags and autolinks have their own rules about case (S7.2, S5.6, S7.7, S7.8), so folding there
changes more than a label. -/
partial def rescueFoldLabels (defs : Bool) (cs : List Char) : List Char × Nat :=
  match cs with
  | [] => ([], 0)
  | '[' :: rest =>
    let inner := rest.takeWhile (fun c => c != '[' && c != ']' && c != '\\')
    let after := rest.drop inner.length
    match after with
    | ']' :: tail =>
      let isDef := tail.head? == some ':'
      let folded := rescueFoldChars inner
      let r := rescueFoldLabels defs tail
      if isDef == defs && folded != inner && !inner.contains '&' && !inner.contains '<' then
        ('[' :: folded ++ ']' :: r.1, r.2 + 1)
      else ('[' :: inner ++ ']' :: r.1, r.2)
    | _ =>
      let r := rescueFoldLabels defs after
      ('[' :: inner ++ r.1, r.2)
  | c :: rest =>
    let r := rescueFoldLabels defs rest
    (c :: r.1, r.2)

def rescueLabelCaseFold (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let a := rescueView rescueFoldStr (CommonMark.parseDocument s)
  [false, true].foldl (fun acc defs =>
    match acc with
    | .error e => .error e
    | .ok () =>
      let v := rescueFoldLabels defs s.toList
      -- no bracketed text changes: the variant is the input itself
      if v.2 == 0 then .ok () else
      let b := rescueView rescueFoldStr (CommonMark.parseDocument (String.ofList v.1))
      if a == b then .ok () else
        .error (s!"with the bracketed texts case-folded (those before ':': {defs}) the result "
          ++ s!"changes: {rescueShow a} against {rescueShow b}, input {repr s}")) (.ok ())

end BenchProps

namespace BenchProps

/-! # Second rescue for lean-markdown (run 20261122-225756)

Written by a reviewer who knew the dropped bugs `unicode-classes-ascii-only` and
`label-full-case-fold`. The two properties here replace `rescueFlankingPunctuation` and
`rescueLabelCaseFold` of the first rescue, which used up the stack on an input of 30,000,000
characters with no bug, so the bug filter set them aside. They check the same rules in the same
way. Each judges the input it receives: it calls `CommonMark.parseDocument` on the input and on
a variant of the whole input that the cited section says gives the same result. -/

/-! ## Helpers

This file defines every helper it uses, under names that start with `rescue2` or `Rescue2`, and
uses nothing of `Properties.lean` or of the first rescue's text. The input is read and rewritten
with `String.foldl`, and lists are built with `List.foldl`, so no helper recurses once per
character or per element of the input: a long input does not use up the stack. Recursion
follows only the nesting of the result. -/

instance rescue2InhabitedInline : Inhabited CommonMark.Inline := ⟨CommonMark.Inline.softBreak⟩
instance rescue2InhabitedBlock : Inhabited CommonMark.Block := ⟨CommonMark.Block.thematicBreak⟩

mutual
/-- `i` with `f` applied to each of its strings. -/
partial def rescue2MapInl (f : String → String) (i : CommonMark.Inline) : CommonMark.Inline :=
  match i with
  | .text s => .text (f s)
  | .code s => .code (f s)
  | .htmlInline s => .htmlInline (f s)
  | .math d s => .math d (f s)
  | .emph c => .emph (rescue2MapInls f c)
  | .strong c => .strong (rescue2MapInls f c)
  | .link d t c => .link (f d) (t.map f) (rescue2MapInls f c)
  | .image d t c => .image (f d) (t.map f) (rescue2MapInls f c)
  | x => x
/-- `xs` with `f` applied to each string, empty text nodes dropped and adjacent text nodes
joined (S3: how a run of plain text is split into text nodes is not specified). -/
partial def rescue2MapInls (f : String → String) (xs : List CommonMark.Inline) :
    List CommonMark.Inline :=
  -- `acc` holds the elements done so far, last first
  (xs.foldl (fun acc x =>
    match rescue2MapInl f x with
    | .text a =>
      if a == "" then acc else
      match acc with
      | .text b :: r => .text (b ++ a) :: r
      | _ => .text a :: acc
    | y => y :: acc) []).reverse
end

/-- `b` with `f` applied to each of its strings, and text nodes joined as in `rescue2MapInls`. -/
partial def rescue2MapBlk (f : String → String) (b : CommonMark.Block) : CommonMark.Block :=
  match b with
  | .paragraph c => .paragraph (rescue2MapInls f c)
  | .heading l c => .heading l (rescue2MapInls f c)
  | .codeBlock info lit => .codeBlock (info.map f) (f lit)
  | .blockQuote bs => .blockQuote (bs.map (rescue2MapBlk f))
  | .list k t items => .list k t (items.map (fun it => it.map (rescue2MapBlk f)))
  | .htmlBlock s => .htmlBlock (f s)
  | x => x

/-- The document with `f` applied to each of its strings, and adjacent text nodes joined. -/
def rescue2View (f : String → String) (d : CommonMark.Document) : List CommonMark.Block :=
  List.map (rescue2MapBlk f) d

def rescue2Show (d : List CommonMark.Block) : String := s!"{repr d}"

/-! ## S7.4: flanking depends only on the class of the neighbouring character

S7.4 decides whether a delimiter run is left- or right-flanking, and whether `_` can open or
close, from three facts about the characters before and after the run: Unicode whitespace,
punctuation, or neither. So a document in which a punctuation character next to a `*` or `_` is
replaced by another punctuation character has the same emphasis structure.

The variant: every occurrence of one such character `c` replaced by `,`. Both results are
compared with `c` replaced by `,` in their strings, since the text itself differs.

`rescue2PunctTable`: characters that are punctuation by their Unicode general category (P, or S,
which the CommonMark spec that S7.4 follows counts as punctuation too). Source: the Unicode
Character Database, version 16.0, `UnicodeData.txt`, field General_Category. Every character of
these ranges is assigned there with a category Pc, Pd, Ps, Pe, Pi, Pf, Po, Sm, Sc, Sk or So,
and none has a case mapping or case folding. Characters outside the table are left unchecked:
the property has no data to tell their class. -/

/-- Inclusive ranges of code points, all of category P or S (see above). -/
def rescue2PunctTable : List (Nat × Nat) :=
  [(0x2010, 0x2027),  -- General Punctuation: dashes, quotation marks, daggers, bullets
   (0x2030, 0x205E),  -- General Punctuation: per mille .. vertical four dots
   (0x2190, 0x23FF),  -- Arrows, Mathematical Operators, Miscellaneous Technical
   (0x2500, 0x2775),  -- Box Drawing, Block Elements, Geometric Shapes, Misc. Symbols, Dingbats
   (0x2794, 0x27BF),  -- Dingbats (after the circled digits, which are numbers)
   (0x2800, 0x2AFF),  -- Braille Patterns, Supplemental Arrows-B, Misc. Math. Symbols-B,
                      -- Supplemental Mathematical Operators
   (0x3001, 0x3003),  -- CJK ideographic comma, full stop, ditto mark
   (0x3008, 0x3011)]  -- CJK angle, corner and lenticular brackets

def rescue2IsPunct (c : Char) : Bool :=
  rescue2PunctTable.any (fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2)

def rescue2IsDelim (c : Char) : Bool := c == '*' || c == '_'

/-- What one pass over the input finds: the last character read; the table's characters that
stand directly before or after a `*` or `_`, in the order found; the table's characters that
stand directly after a backslash; whether the input holds `,`. -/
structure Rescue2PunctScan where
  prev : Option Char
  found : List Char
  escaped : List Char
  comma : Bool

def rescue2PunctStep (st : Rescue2PunctScan) (c : Char) : Rescue2PunctScan :=
  let add (l : List Char) (x : Char) : List Char := if l.contains x then l else l ++ [x]
  let found :=
    match st.prev with
    | some p =>
      if rescue2IsDelim p && rescue2IsPunct c then add st.found c
      else if rescue2IsPunct p && rescue2IsDelim c then add st.found p
      else st.found
    | none => st.found
  let escaped :=
    if st.prev == some '\\' && rescue2IsPunct c then add st.escaped c else st.escaped
  { prev := some c, found := found, escaped := escaped, comma := st.comma || c == ',' }

def rescue2PunctScan (s : String) : Rescue2PunctScan :=
  s.foldl rescue2PunctStep { prev := none, found := [], escaped := [], comma := false }

/-- `s` with every `c` replaced by `,`, written anew in one pass. -/
def rescue2Swap (c : Char) (s : String) : String :=
  s.foldl (fun acc x => acc.push (if x == c then ',' else x)) ""

/-- The characters whose replacement the property checks. -/
def rescue2PunctPlaces (s : String) : List Char :=
  let st := rescue2PunctScan s
  -- Unchecked: an input that holds `,` itself. A link label with `c` and one with `,` would
  -- become equal in the variant (S5.7), and the property cannot tell which texts are labels.
  if st.comma then [] else
  -- Unchecked: a character that also stands after a backslash. `\,` is a backslash escape
  -- (S7.1) and `\` before `c` is a literal backslash, so the replacement changes another rule.
  -- At most 8 characters per input, to keep one input quick.
  (st.found.filter (fun c => !st.escaped.contains c)).take 8

def rescue2FlankingPunctuation (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let places := rescue2PunctPlaces s
  -- no such character: there is no place to check, and nothing is parsed
  if places.isEmpty then .ok () else
  let d := CommonMark.parseDocument s
  places.foldl (fun acc c =>
    match acc with
    | .error e => .error e
    | .ok () =>
      let a := rescue2View (rescue2Swap c) d
      let b := rescue2View (rescue2Swap c) (CommonMark.parseDocument (rescue2Swap c s))
      if a == b then .ok () else
        .error (s!"with the punctuation character {repr c} replaced by ',' the result changes: "
          ++ s!"{rescue2Show a} against {rescue2Show b}, input {repr s}")) (.ok ())

/-! ## S5.7: link labels match after Unicode case folding

S5.7: "Labels match after Unicode case folding, trimming, and collapsing internal whitespace".
So a label and its case folding match the same definitions, and a document in which the text
between `[` and `]` is replaced by its case folding resolves every reference as before.

Two variants: the bracketed texts not directly followed by `:` folded (the references), and
those directly followed by `:` folded (the definitions' labels). Folding both at once would
keep a definition and its reference equal whatever the folding is. A bracketed text may also be
shown as link text, so both results are compared with their strings folded.

`rescue2FoldChar`: full case foldings. Source: the Unicode Character Database, version 16.0,
`CaseFolding.txt`, lines of status C (common) and F (full). Each entry below is such a line,
and no result of an entry is itself folded further. Characters outside the table are left as
they are: the property has no data for them, so their folding is unchecked. -/

def rescue2FoldChar (c : Char) : List Char :=
  let n := c.toNat
  if 0x41 ≤ n && n ≤ 0x5A then [Char.ofNat (n + 0x20)]            -- A..Z
  else if n == 0xB5 then [Char.ofNat 0x3BC]                        -- micro sign to mu
  else if 0xC0 ≤ n && n ≤ 0xDE && n != 0xD7 then [Char.ofNat (n + 0x20)]  -- Latin-1 capitals
  else if n == 0xDF then ['s', 's']                                -- sharp s
  else if n == 0x149 then [Char.ofNat 0x2BC, 'n']                  -- n preceded by apostrophe
  else if n == 0x17F then ['s']                                    -- long s
  else if n == 0x1F0 then ['j', Char.ofNat 0x30C]                  -- j with caron
  else if 0x391 ≤ n && n ≤ 0x3A9 && n != 0x3A2 then [Char.ofNat (n + 0x20)]  -- Greek capitals
  else if n == 0x3C2 then [Char.ofNat 0x3C3]                       -- final sigma
  else if 0x400 ≤ n && n ≤ 0x40F then [Char.ofNat (n + 0x50)]      -- Cyrillic capitals
  else if 0x410 ≤ n && n ≤ 0x42F then [Char.ofNat (n + 0x20)]      -- Cyrillic capitals
  else if n == 0x1E9E then ['s', 's']                              -- capital sharp s
  else if n == 0x212A then ['k']                                   -- Kelvin sign
  else if n == 0x212B then [Char.ofNat 0xE5]                       -- Angstrom sign
  else if n == 0xFB00 then ['f', 'f']                              -- ligatures
  else if n == 0xFB01 then ['f', 'i']
  else if n == 0xFB02 then ['f', 'l']
  else if n == 0xFB03 then ['f', 'f', 'i']
  else if n == 0xFB04 then ['f', 'f', 'l']
  else if n == 0xFB05 || n == 0xFB06 then ['s', 't']
  else [c]

def rescue2FoldStr (s : String) : String :=
  s.foldl (fun acc c => (rescue2FoldChar c).foldl String.push acc) ""

/-- The state of one pass over the input that folds bracketed texts: the text written so far;
the text since a `[` that may still end in `]` (`inner`); a bracketed text that has just ended,
before the character after its `]` is known (`closed`); how many texts changed. -/
structure Rescue2LabelScan where
  out : String
  inner : Option String
  closed : Option String
  changed : Nat

/-- Write the bracketed text `t`, case-folded when it is of the kind asked for (`defs`: directly
followed by `:`) and folding changes it. Unchecked: a text with `&` or `<`. Entity names and
the names inside tags and autolinks have their own rules about case (S7.2, S5.6, S7.7, S7.8),
so folding there changes more than a label. -/
def rescue2LabelWrite (defs : Bool) (st : Rescue2LabelScan) (t : String) (isDef : Bool) :
    Rescue2LabelScan :=
  let folded := rescue2FoldStr t
  if isDef == defs && folded != t && !t.contains '&' && !t.contains '<' then
    { st with out := (st.out.push '[' ++ folded).push ']', closed := none,
              changed := st.changed + 1 }
  else { st with out := (st.out.push '[' ++ t).push ']', closed := none }

/-- A bracketed text is taken only up to the next `[`, `]` or backslash, so it is a whole link
label wherever it is one. -/
def rescue2LabelStep (defs : Bool) (st0 : Rescue2LabelScan) (c : Char) : Rescue2LabelScan :=
  let st := match st0.closed with
    | some t => rescue2LabelWrite defs st0 t (c == ':')
    | none => st0
  match st.inner with
  | some buf =>
    if c == '[' then { st with out := st.out.push '[' ++ buf, inner := some "" }
    else if c == ']' then { st with inner := none, closed := some buf }
    else if c == '\\' then { st with out := (st.out.push '[' ++ buf).push c, inner := none }
    else { st with inner := some (buf.push c) }
  | none =>
    if c == '[' then { st with inner := some "" } else { st with out := st.out.push c }

/-- `s` with the text of each `[...]` replaced by its case folding: of those directly followed
by `:` when `defs`, of the others when not. The second part is how many texts changed. -/
def rescue2FoldLabels (defs : Bool) (s : String) : String × Nat :=
  let st := s.foldl (rescue2LabelStep defs)
    { out := "", inner := none, closed := none, changed := 0 }
  let st := match st.closed with
    | some t => rescue2LabelWrite defs st t false
    | none => st
  let st := match st.inner with
    | some buf => { st with out := st.out.push '[' ++ buf }
    | none => st
  (st.out, st.changed)

def rescue2LabelCaseFold (s : BenchInput.CommonMark_parseDocument) : Except String Unit :=
  let vs := [(false, rescue2FoldLabels false s), (true, rescue2FoldLabels true s)].filter
    (fun v => v.2.2 > 0)
  -- no bracketed text changes: both variants are the input itself, and nothing is parsed
  if vs.isEmpty then .ok () else
  let a := rescue2View rescue2FoldStr (CommonMark.parseDocument s)
  vs.foldl (fun acc v =>
    match acc with
    | .error e => .error e
    | .ok () =>
      let b := rescue2View rescue2FoldStr (CommonMark.parseDocument v.2.1)
      if a == b then .ok () else
        .error (s!"with the bracketed texts case-folded (those before ':': {v.1}) the result "
          ++ s!"changes: {rescue2Show a} against {rescue2Show b}, input {repr s}")) (.ok ())

end BenchProps
