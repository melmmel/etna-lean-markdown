/-
The Basalt side of the lean-markdown workload: the generator, the domain and the properties, and
the runner for the Basalt strategies. A package of its own so that the workload's root package
needs no Basalt or Mathlib.
-/
import Lake
open Lake DSL

package «etna-lean-markdown-basalt» where

require «markdown» from ".."

require basalt from git "https://github.com/hgoldstein95/basalt" @ "08d314691a93f5c749e1bf578cc0b4d1736104d6"

@[default_target] lean_lib BasaltMarkdown where
  roots := #[`BasaltMarkdown.InputTypes, `BasaltMarkdown.InputConstraints,
             `BasaltMarkdown.Gens, `BasaltMarkdown.Props, `BasaltMarkdown.Rescue]
