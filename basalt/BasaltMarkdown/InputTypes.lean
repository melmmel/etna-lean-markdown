import CommonMark


namespace BenchInput

/-- The input of `CommonMark.parseDocument`. -/
abbrev CommonMark_parseDocument := String

/-- The input of `CommonMark.parseDocumentWith`. -/
abbrev CommonMark_parseDocumentWith := (CommonMark.Parser.Options) × (String)

end BenchInput

-- Each entry point's input and result types have `Repr`.
example : Repr (String) := inferInstance
example : Repr (CommonMark.Document) := inferInstance
example : Repr ((CommonMark.Parser.Options) × (String)) := inferInstance
example : Repr (CommonMark.Document) := inferInstance
