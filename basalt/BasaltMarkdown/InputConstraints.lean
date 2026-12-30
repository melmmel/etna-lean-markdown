import BasaltMarkdown.InputTypes

namespace BenchDomains

/-- Every string (S4.1). -/
def parseDocumentAny : BenchInput.CommonMark_parseDocument → Bool :=
  fun _ => true -- C1

/-- Every (options, string) pair (S4.1, S8.1). -/
def parseDocumentWithAny : BenchInput.CommonMark_parseDocumentWith → Bool :=
  fun _ => true -- C2, C3

/-- Pairs whose result is specified: both GFM fields off (S8.2); `math` and the string free. -/
def parseDocumentWithSpecified : BenchInput.CommonMark_parseDocumentWith → Bool :=
  fun p =>
    (p.1.gfmStrikethrough == false) -- C4
    && (p.1.gfmTables == false) -- C4

/-- Pairs with all options `false`: plain CommonMark, equal to `parseDocument` (S8.1). -/
def parseDocumentWithCommonMark : BenchInput.CommonMark_parseDocumentWith → Bool :=
  fun p =>
    (p.1.gfmStrikethrough == false) -- C4
    && (p.1.gfmTables == false) -- C4
    && (p.1.math == false) -- C5

/-- Pairs with only the math extension on (S8.3). -/
def parseDocumentWithMath : BenchInput.CommonMark_parseDocumentWith → Bool :=
  fun p =>
    (p.1.gfmStrikethrough == false) -- C4
    && (p.1.gfmTables == false) -- C4
    && (p.1.math == true) -- C6

end BenchDomains
