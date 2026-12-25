/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos151.erdos_151.variants.cliqueFree_three,
    ``Erdos151.erdos_151.variants.sqrt_bound,
    ``Erdos151.erdos_151_erdos_gallai_tuza_triangular,
    ``Erdos151.erdos_151_sharp_cliqueFree_three,
    ``Erdos151.erdos_151_small_regimes,
    ``Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases,
    ``Erdos835.chromaticNumber_johnson_2k_k_lower_bound,
    ``Erdos835.johnson_chromaticNumber_composite,
    ``Erdos835.johnson_chromaticNumber_odd
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "@[expose] public section"
  let stubSep := ":" ++ "= by\n  " ++ "sor" ++ "ry"
  match (chalSrc.splitOn startTag).drop 1, (solSrc.splitOn startTag).drop 1 with
  | [cBody], [sBody] =>
    let stubs := cBody.splitOn stubSep
    if stubs.length != 10 then
      throwError m!"Expected 9 challenge theorems (10 segments), found {stubs.length} segments"
    let mut cursor := sBody
    for idx in [:stubs.length] do
      let seg := stubs[idx]!
      if idx == 0 then
        if !(cursor.startsWith (seg ++ ":= by\n")) then
          throwError "Initial declaration prefix in Solution.lean diverges from Challenge.lean!"
        cursor := (cursor.drop (seg.length + ":= by\n".length)).toString
      else if idx + 1 < stubs.length then
        let needle := seg ++ ":= by\n"
        match cursor.splitOn needle with
        | _proofLine :: rest =>
          if rest.isEmpty then
            throwError m!"Missing declaration segment {idx} in Solution.lean!"
          cursor := String.intercalate needle rest
        | [] => throwError m!"Declaration segment {idx} missing in Solution.lean!"
      else
        if !(cursor.endsWith seg) then
          throwError "Trailing end-of-namespace block in Solution.lean diverges from Challenge.lean!"
  | _, _ =>
    throwError "Expected single `@[expose] public section` block in Challenge.lean and Solution.lean"

#check Erdos151.erdos_151.variants.cliqueFree_three
#check Erdos151.erdos_151.variants.sqrt_bound
#check Erdos151.erdos_151_erdos_gallai_tuza_triangular
#check Erdos151.erdos_151_sharp_cliqueFree_three
#check Erdos151.erdos_151_small_regimes
#check Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases
#check Erdos835.chromaticNumber_johnson_2k_k_lower_bound
#check Erdos835.johnson_chromaticNumber_composite
#check Erdos835.johnson_chromaticNumber_odd
#print axioms Erdos151.erdos_151.variants.cliqueFree_three
#print axioms Erdos151.erdos_151.variants.sqrt_bound
#print axioms Erdos151.erdos_151_erdos_gallai_tuza_triangular
#print axioms Erdos151.erdos_151_sharp_cliqueFree_three
#print axioms Erdos151.erdos_151_small_regimes
#print axioms Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases
#print axioms Erdos835.chromaticNumber_johnson_2k_k_lower_bound
#print axioms Erdos835.johnson_chromaticNumber_composite
#print axioms Erdos835.johnson_chromaticNumber_odd
