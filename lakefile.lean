-- Copyright (c) 2026 Paul Butcher. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
import Lake
open Lake DSL

package markdown where
  version := v!"0.10.2"
  leanOptions := #[⟨`warningAsError, true⟩]

require «html-model» from git "https://github.com/paulbutcher/lean-html-model" @ "v0.5.1"
require «html-renderer» from git "https://github.com/paulbutcher/lean-html-renderer" @ "v0.2.1"

require UnicodeBasic from git
  "https://github.com/fgdorais/lean4-unicode-basic.git" @
  "v2.0.4"

/-- Etna workload: whether this is a fuzz build, asked for by the package that requires this one
(`basalt/lakefile.lean`, which Basalt's `fuzz-run/build.sh` builds with `-Kfuzz`). -/
def fuzz : Bool := (get_config? fuzz).isSome

/-- Etna workload: under a fuzz build, `CommonMark` is the code under test, so it is compiled with
SanitizerCoverage for libFuzzer's feedback, and with Basalt's `nat_hook.h` (`BASALT_NAT_HOOK`, set
by `fuzz-run/build.sh`) so that its `Nat` comparisons reach `--cmp`. Off otherwise: an ordinary
build is unchanged. -/
def fuzzLeancArgs : Array String :=
  if fuzz then
    #["-O1", "-fsanitize=fuzzer-no-link"] ++
      match run_io (IO.getEnv "BASALT_NAT_HOOK") with
      | some h => #["-include", h]
      | none => #[]
  else #[]

@[default_target]
lean_lib CommonMark where
  moreLeancArgs := fuzzLeancArgs

@[default_target]
lean_lib GFMarkdown

-- The tests are a separate package so that neither they nor their dependencies appear in
-- the dependency graph a consumer of this library resolves.
@[test_driver]
script tests do
  let child ← IO.Process.spawn
    { cmd := "lake", args := #["test"], cwd := __dir__ / "test" }
  child.wait
