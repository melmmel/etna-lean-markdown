# markdown-lean: an Etna workload for lean-markdown

An [Etna](https://github.com/alpaylan/etna-cli) workload built from
[lean-markdown](https://github.com/paulbutcher/lean-markdown), a CommonMark and GitHub Flavored
Markdown parser and HTML renderer in Lean 4. Each variant puts back one historical lean-markdown
bug by applying a patch to a pinned base commit, and is paired with the properties that detect it.
All strategies are Basalt's: random testing and three kinds of coverage-guided fuzzing.

lean-markdown's own README is kept as [README-lean-markdown.md](./README-lean-markdown.md).
lean-markdown is licensed under Apache 2.0 ([LICENSE](./LICENSE)).

## What is tested

The functions under test are `CommonMark.parseDocument : String → Document` and
`CommonMark.parseDocumentWith : Parser.Options → String → Document`
(`CommonMark/Parser/Block.lean`).

| Variant | Fix commit | Bug | Properties |
|---|---|---|---|
| `entity_flanking_decoded_de85faf_1` | [`de85faf`](https://github.com/paulbutcher/lean-markdown/commit/de85faf16eb21881524258420d3ed984a501316d) | flanking after an entity judged by the decoded character | `InlineParagraph`, `InlineParagraphMath` |
| `label_full_case_fold_f993ee7_1` | [`f993ee7`](https://github.com/paulbutcher/lean-markdown/commit/f993ee7dd8ef1607d65fc7d09af57eebf9154e2d) | link labels matched by lowercase mapping, not case folding | `LabelCaseFold2` |
| `large_input_performance_d02d857_1` | [`d02d857`](https://github.com/paulbutcher/lean-markdown/commit/d02d857a3f46e042cf13dc2db5fd47be1d468c59) | stack overflow on a very large input (inactive) | 11 properties |
| `processing_instruction_self_close_a842618_1` | [`a842618`](https://github.com/paulbutcher/lean-markdown/commit/a842618c6ae612f5e8ec96f53da990c9a33bb2ab) | inline `<?>` parsed as a complete processing instruction | `InlineParagraph` |
| `surrogate_char_ref_93ab4c9_1` | [`93ab4c9`](https://github.com/paulbutcher/lean-markdown/commit/93ab4c903b337a6f094d3e2efd9ce90c0515ae5a) | a surrogate character reference gives NUL, not U+FFFD | `NoNulFromReference` |
| `unicode_classes_ascii_only_8d70285_1` | [`8d70285`](https://github.com/paulbutcher/lean-markdown/commit/8d702852e08af8a66f1a1d2a77d64cecb78239f4) | ASCII-only punctuation, whitespace and case folding tables | `FlankingPunctuationClass2`, `LabelCaseFold2` |

`large_input_performance_d02d857_1` is marked inactive in `etna.toml`, so Etna does not run it: it
shows only as a crash, which the runner reports as `Aborted`, never `FoundBug`.
[BUGS.md](./BUGS.md) and [TASKS.md](./TASKS.md), generated from [etna.toml](./etna.toml), give the
details and the witnesses.

Strategies (Basalt's
[`fuzz-run/README.md`](https://github.com/hgoldstein95/basalt/blob/main/fuzz-run/README.md)):

| Strategy | Basalt backend and flags |
|---|---|
| `basaltRandom` | `--backend=io-cov`: random testing, with coverage counted as the fuzzing backend counts it |
| `basaltFuzz` | `--backend=fuzz`: coverage-guided fuzzing with libFuzzer |
| `basaltFuzzCmp` | `--backend=fuzz --cmp`: fuzzing that plants values from the code's comparisons |
| `basaltHybridCmp` | `--backend=fuzz --hybrid --cmp`: random and fuzzing rounds in turn, with `--cmp` |

## Running with Etna

```sh
etna experiment new my-experiment
cd my-experiment
etna workload add https://github.com/melmmel/etna-lean-markdown.git --ref etna
etna experiment run --tests markdown-lean
etna experiment compare
```

`etna workload add` writes `tests/markdown-lean.json`: the unmutated program and each active
variant, with every property × strategy, at 10 trials each. Edit that file to change the trials or
the tasks. Some variants take minutes to find, so the default `timeout` of 60 s per trial may need
raising.

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain, v4.36.0, is
installed from `lean-toolchain`), git, and a C compiler. Tested on Linux (x86_64).

## Layout

| Path | What it holds |
|---|---|
| `CommonMark/`, `GFMarkdown/`, … | lean-markdown, at `base_commit` |
| `patches/` | one patch per variant; applied forward, it puts the bug back |
| `basalt/` | a Lake package of its own, which requires lean-markdown (`..`), Basalt and etna-lean-lib |
| `basalt/BasaltMarkdown/{InputTypes,InputConstraints,Gens,Props,Rescue}.lean` | the input types, domains, generators and properties |
| `basalt/BasaltMarkdown/FuzzMain.lean` | `basalt_fuzz`: the properties, run by Basalt's backends |
| `basalt/BasaltMarkdown/Main.lean` | `etna_basalt`: the runner Etna calls |
| `etna.toml`, `steps.json`, `marauder.toml` | the workload's description, build and run steps, and marauders' Lean settings |

Etna runs `etna_basalt Markdown active <property> <strategy> --seed N`. For each property, the
runner starts `basalt_fuzz` with the strategy's backend and flags, reads its exit code and output,
and prints one JSON line.

## Changes to lean-markdown itself

`base_commit` is `4ddcd8a`, lean-markdown v0.10.2, whose toolchain (Lean v4.36.0) is the one
Basalt needs. On top of it:

- `lakefile.lean` instruments `CommonMark` for coverage in a fuzz build only; an ordinary build is
  unchanged.
- `.gitignore` ignores `.marauders/`, where marauders records the active patch.
