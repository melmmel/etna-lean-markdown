# markdown-lean — ETNA Tasks

Total tasks: 72

## Task Index

| Task | Variant | Strategy | Property | Witness |
|------|---------|----------|----------|---------|
| 001 | `entity_flanking_decoded_de85faf_1` | basaltRandom | `InlineParagraph` | `"&#65;_foo_\n"` |
| 002 | `entity_flanking_decoded_de85faf_1` | basaltFuzz | `InlineParagraph` | `"&#65;_foo_\n"` |
| 003 | `entity_flanking_decoded_de85faf_1` | basaltFuzzCmp | `InlineParagraph` | `"&#65;_foo_\n"` |
| 004 | `entity_flanking_decoded_de85faf_1` | basaltHybridCmp | `InlineParagraph` | `"&#65;_foo_\n"` |
| 005 | `entity_flanking_decoded_de85faf_1` | basaltRandom | `InlineParagraphMath` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, "&#65;_foo_\n")` |
| 006 | `entity_flanking_decoded_de85faf_1` | basaltFuzz | `InlineParagraphMath` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, "&#65;_foo_\n")` |
| 007 | `entity_flanking_decoded_de85faf_1` | basaltFuzzCmp | `InlineParagraphMath` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, "&#65;_foo_\n")` |
| 008 | `entity_flanking_decoded_de85faf_1` | basaltHybridCmp | `InlineParagraphMath` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, "&#65;_foo_\n")` |
| 009 | `label_full_case_fold_f993ee7_1` | basaltRandom | `LabelCaseFold2` | `"[SS]: /url\n\n[ß]\n"` |
| 010 | `label_full_case_fold_f993ee7_1` | basaltFuzz | `LabelCaseFold2` | `"[SS]: /url\n\n[ß]\n"` |
| 011 | `label_full_case_fold_f993ee7_1` | basaltFuzzCmp | `LabelCaseFold2` | `"[SS]: /url\n\n[ß]\n"` |
| 012 | `label_full_case_fold_f993ee7_1` | basaltHybridCmp | `LabelCaseFold2` | `"[SS]: /url\n\n[ß]\n"` |
| 013 | `large_input_performance_d02d857_1` | basaltRandom | `BlankDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 014 | `large_input_performance_d02d857_1` | basaltFuzz | `BlankDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 015 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `BlankDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 016 | `large_input_performance_d02d857_1` | basaltHybridCmp | `BlankDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 017 | `large_input_performance_d02d857_1` | basaltRandom | `CodeLiteralLines` | `String.ofList (List.replicate 30000000 '\n')` |
| 018 | `large_input_performance_d02d857_1` | basaltFuzz | `CodeLiteralLines` | `String.ofList (List.replicate 30000000 '\n')` |
| 019 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `CodeLiteralLines` | `String.ofList (List.replicate 30000000 '\n')` |
| 020 | `large_input_performance_d02d857_1` | basaltHybridCmp | `CodeLiteralLines` | `String.ofList (List.replicate 30000000 '\n')` |
| 021 | `large_input_performance_d02d857_1` | basaltRandom | `ListWellFormed` | `String.ofList (List.replicate 30000000 '\n')` |
| 022 | `large_input_performance_d02d857_1` | basaltFuzz | `ListWellFormed` | `String.ofList (List.replicate 30000000 '\n')` |
| 023 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `ListWellFormed` | `String.ofList (List.replicate 30000000 '\n')` |
| 024 | `large_input_performance_d02d857_1` | basaltHybridCmp | `ListWellFormed` | `String.ofList (List.replicate 30000000 '\n')` |
| 025 | `large_input_performance_d02d857_1` | basaltRandom | `CodeSpanNoLineEnding` | `String.ofList (List.replicate 30000000 '\n')` |
| 026 | `large_input_performance_d02d857_1` | basaltFuzz | `CodeSpanNoLineEnding` | `String.ofList (List.replicate 30000000 '\n')` |
| 027 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `CodeSpanNoLineEnding` | `String.ofList (List.replicate 30000000 '\n')` |
| 028 | `large_input_performance_d02d857_1` | basaltHybridCmp | `CodeSpanNoLineEnding` | `String.ofList (List.replicate 30000000 '\n')` |
| 029 | `large_input_performance_d02d857_1` | basaltRandom | `SoftBreakSpaces` | `String.ofList (List.replicate 30000000 '\n')` |
| 030 | `large_input_performance_d02d857_1` | basaltFuzz | `SoftBreakSpaces` | `String.ofList (List.replicate 30000000 '\n')` |
| 031 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `SoftBreakSpaces` | `String.ofList (List.replicate 30000000 '\n')` |
| 032 | `large_input_performance_d02d857_1` | basaltHybridCmp | `SoftBreakSpaces` | `String.ofList (List.replicate 30000000 '\n')` |
| 033 | `large_input_performance_d02d857_1` | basaltRandom | `ContentTrimmed` | `String.ofList (List.replicate 30000000 '\n')` |
| 034 | `large_input_performance_d02d857_1` | basaltFuzz | `ContentTrimmed` | `String.ofList (List.replicate 30000000 '\n')` |
| 035 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `ContentTrimmed` | `String.ofList (List.replicate 30000000 '\n')` |
| 036 | `large_input_performance_d02d857_1` | basaltHybridCmp | `ContentTrimmed` | `String.ofList (List.replicate 30000000 '\n')` |
| 037 | `large_input_performance_d02d857_1` | basaltRandom | `NoBreakAtBlockEnd` | `String.ofList (List.replicate 30000000 '\n')` |
| 038 | `large_input_performance_d02d857_1` | basaltFuzz | `NoBreakAtBlockEnd` | `String.ofList (List.replicate 30000000 '\n')` |
| 039 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `NoBreakAtBlockEnd` | `String.ofList (List.replicate 30000000 '\n')` |
| 040 | `large_input_performance_d02d857_1` | basaltHybridCmp | `NoBreakAtBlockEnd` | `String.ofList (List.replicate 30000000 '\n')` |
| 041 | `large_input_performance_d02d857_1` | basaltRandom | `NoMathParseDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 042 | `large_input_performance_d02d857_1` | basaltFuzz | `NoMathParseDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 043 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `NoMathParseDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 044 | `large_input_performance_d02d857_1` | basaltHybridCmp | `NoMathParseDocument` | `String.ofList (List.replicate 30000000 '\n')` |
| 045 | `large_input_performance_d02d857_1` | basaltRandom | `NoNulFromReference` | `String.ofList (List.replicate 30000000 '\n')` |
| 046 | `large_input_performance_d02d857_1` | basaltFuzz | `NoNulFromReference` | `String.ofList (List.replicate 30000000 '\n')` |
| 047 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `NoNulFromReference` | `String.ofList (List.replicate 30000000 '\n')` |
| 048 | `large_input_performance_d02d857_1` | basaltHybridCmp | `NoNulFromReference` | `String.ofList (List.replicate 30000000 '\n')` |
| 049 | `large_input_performance_d02d857_1` | basaltRandom | `ParseDocumentWithTotal` | `({ math := false, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 050 | `large_input_performance_d02d857_1` | basaltFuzz | `ParseDocumentWithTotal` | `({ math := false, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 051 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `ParseDocumentWithTotal` | `({ math := false, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 052 | `large_input_performance_d02d857_1` | basaltHybridCmp | `ParseDocumentWithTotal` | `({ math := false, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 053 | `large_input_performance_d02d857_1` | basaltRandom | `MathSpanNoLineEnding` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 054 | `large_input_performance_d02d857_1` | basaltFuzz | `MathSpanNoLineEnding` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 055 | `large_input_performance_d02d857_1` | basaltFuzzCmp | `MathSpanNoLineEnding` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 056 | `large_input_performance_d02d857_1` | basaltHybridCmp | `MathSpanNoLineEnding` | `({ math := true, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` |
| 057 | `processing_instruction_self_close_a842618_1` | basaltRandom | `InlineParagraph` | `"a <?> b"` |
| 058 | `processing_instruction_self_close_a842618_1` | basaltFuzz | `InlineParagraph` | `"a <?> b"` |
| 059 | `processing_instruction_self_close_a842618_1` | basaltFuzzCmp | `InlineParagraph` | `"a <?> b"` |
| 060 | `processing_instruction_self_close_a842618_1` | basaltHybridCmp | `InlineParagraph` | `"a <?> b"` |
| 061 | `surrogate_char_ref_93ab4c9_1` | basaltRandom | `NoNulFromReference` | `"&#xD800;\n"` |
| 062 | `surrogate_char_ref_93ab4c9_1` | basaltFuzz | `NoNulFromReference` | `"&#xD800;\n"` |
| 063 | `surrogate_char_ref_93ab4c9_1` | basaltFuzzCmp | `NoNulFromReference` | `"&#xD800;\n"` |
| 064 | `surrogate_char_ref_93ab4c9_1` | basaltHybridCmp | `NoNulFromReference` | `"&#xD800;\n"` |
| 065 | `unicode_classes_ascii_only_8d70285_1` | basaltRandom | `FlankingPunctuationClass2` | `"foo*“bar”*\n"` |
| 066 | `unicode_classes_ascii_only_8d70285_1` | basaltFuzz | `FlankingPunctuationClass2` | `"foo*“bar”*\n"` |
| 067 | `unicode_classes_ascii_only_8d70285_1` | basaltFuzzCmp | `FlankingPunctuationClass2` | `"foo*“bar”*\n"` |
| 068 | `unicode_classes_ascii_only_8d70285_1` | basaltHybridCmp | `FlankingPunctuationClass2` | `"foo*“bar”*\n"` |
| 069 | `unicode_classes_ascii_only_8d70285_1` | basaltRandom | `LabelCaseFold2` | `"[Д]: /url\n\n[д]\n"` |
| 070 | `unicode_classes_ascii_only_8d70285_1` | basaltFuzz | `LabelCaseFold2` | `"[Д]: /url\n\n[д]\n"` |
| 071 | `unicode_classes_ascii_only_8d70285_1` | basaltFuzzCmp | `LabelCaseFold2` | `"[Д]: /url\n\n[д]\n"` |
| 072 | `unicode_classes_ascii_only_8d70285_1` | basaltHybridCmp | `LabelCaseFold2` | `"[Д]: /url\n\n[д]\n"` |

## Witness Catalog

- `"&#65;_foo_\n"` — `A_foo_` instead of `A` and emphasized `foo`
- `({ math := true, gfmStrikethrough := false, gfmTables := false }, "&#65;_foo_\n")` — the same, with the math option on
- `"[SS]: /url\n\n[ß]\n"` — `[ß]` stays text instead of a link to /url
- `String.ofList (List.replicate 30000000 '\n')` — stack overflow instead of an empty document
- `({ math := false, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` — stack overflow
- `({ math := true, gfmStrikethrough := false, gfmTables := false }, String.ofList (List.replicate 30000000 '\n'))` — stack overflow
- `"a <?> b"` — `<?>` is a raw HTML inline instead of text
- `"&#xD800;\n"` — NUL instead of U+FFFD
- `"foo*“bar”*\n"` — `“bar”` emphasized instead of literal asterisks
- `"[Д]: /url\n\n[д]\n"` — `[д]` stays text instead of a link to /url
