import Torus.Answer
import Torus.Proofs

-- Check the advertised types even if a proof file changes.
example : ¬ Yu.remark1_10 := Review.negativeAnswer
example : Review.Main := Review.main

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Review.negativeAnswer, ``Review.main, ``Torus23.torus23] do
    let deps ← collectAxioms decl
    for dep in deps do
      unless allowed.contains dep do
        throwError "{decl} uses unexpected axiom {dep}"
    logInfo m!"{decl} uses {deps}"
