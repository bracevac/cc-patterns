import Patterns
import Lean

/-!
# Foundational Axiom and Import-Closure Audit (`make audit`)

Verifies mechanically in `CoreM` that:
1. Every `.lean` module under `Patterns/` is imported by the root library `Patterns`.
2. Zero local axioms (`axiom`) and zero `sorryAx` exist anywhere in `Patterns`.
3. The transitive axiom footprint of every foundational and example theorem is a
   subset of Lean's standard logical axioms `{propext, Classical.choice, Quot.sound}`.
-/

open Lean in
private partial def collectLeanModules (dir : System.FilePath) (prefixName : Name) :
    IO (Array Name) := do
  let mut acc := #[]
  for entry in (← dir.readDir) do
    let mdata ← entry.path.metadata
    if mdata.type == .dir then
      let sub ← collectLeanModules entry.path (.str prefixName entry.fileName)
      acc := acc ++ sub
    else if entry.path.extension == some "lean" then
      let stem := entry.fileName.dropEnd 5 |>.toString
      acc := acc.push (.str prefixName stem)
  return acc

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  -- 1. Check full import closure of `Patterns/` directory
  let diskMods ← collectLeanModules ⟨"Patterns"⟩ `Patterns
  for mod in diskMods do
    unless (env.header.moduleNames.contains mod) do
      throwError s!"Audit failure: module {mod} on disk is not imported by Patterns.lean"

  -- 2. Scan every declaration defined in any `Patterns.*` module for local axioms or `sorryAx`
  let mut declCount := 0
  for (name, cinfo) in env.constants.map₁.toList do
    if (`Patterns).isPrefixOf name then
      declCount := declCount + 1
      if cinfo.isAxiom then
        throwError s!"Audit failure: local axiom declared in Patterns: {name}"
      if cinfo.type.hasSorry || (cinfo.value?.map Expr.hasSorry |>.getD false) then
        throwError s!"Audit failure: sorry detected in declaration: {name}"

  -- 3. Verify transitive axiom footprint of all main metatheoretic and example theorems
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    ``Patterns.eval_mono,
    ``Patterns.evalPat_mono,
    ``Patterns.evalPat_structural_silent,
    ``Patterns.evalPat_structural_miss,
    ``Patterns.evalPat_structural_hit,
    ``Patterns.Ty.denot_rename,
    ``Patterns.Ty.denot_subst,
    ``Patterns.Subcapt.sound,
    ``Patterns.HasKind.sound_ro,
    ``Patterns.DisjointCap.sound,
    ``Patterns.SepCheck.sound,
    ``Patterns.DropCover.sound,
    ``Patterns.DropCover.fresh_disjoint,
    ``Patterns.SeqComp.live_after,
    ``Patterns.TagRefine.sound,
    ``Patterns.Subtyp.sound,
    ``Patterns.CtxJoinLe.sound,
    ``Patterns.ChecksPat.sound,
    ``Patterns.HasType.fundamental,
    ``Patterns.HasType.safety,
    ``Patterns.HasType.capture_prediction,
    ``Patterns.HasType.frame_immutability,
    ``Patterns.HasType.ro_immutability,
    ``Patterns.SepCheck.disjoint_cells,
    ``Patterns.PlatformSpec.safety,
    ``Patterns.Examples.Storage.boxedPair_neither_typed,
    ``Patterns.Examples.Storage.boxedPair_first_typed,
    ``Patterns.Examples.Storage.boxedPair_survives_dropped_sibling_typed,
    ``Patterns.Examples.Storage.boxedPair_both_typed,
    ``Patterns.Examples.Storage.passThrough_poly_typed,
    ``Patterns.Examples.Storage.mixedNode_survives_dropped_boxed_field_typed,
    ``Patterns.Examples.CaptureBugs.tagNarrow_preserves_box_typed,
    ``Patterns.Examples.CaptureBugs.unsound_pure_narrowing_not_semTyped,
    ``Patterns.Examples.CaptureBugs.unsound_pure_narrowing_not_hasType,
    ``Patterns.Examples.CaptureBugs.consSpine_second_typed,
    ``Patterns.Examples.CaptureBugs.alt_binder_widen_typed,
    ``Patterns.Examples.CaptureBugs.match_return_avoid_exi_typed,
    ``Patterns.Examples.LinearMatch.linear_structural_fallthrough_typed,
    ``Patterns.Examples.LinearMatch.linear_guarded_retry_illTyped,
    ``Patterns.Examples.LinearMatch.linear_double_drop_illTyped,
    ``Patterns.Examples.ExtractorsAndEq.view_dep_borrow_typed,
    ``Patterns.Examples.ExtractorsAndEq.sepCheck_shared_ro_ok,
    ``Patterns.Examples.ExtractorsAndEq.sepCheck_mut_ro_same_cell_rejected,
    ``Patterns.Examples.ExtractorsAndEq.consuming_extractor_fallthrough_illTyped,
    ``Patterns.Examples.ExtractorsAndEq.stable_eq_disjoint_fallthrough_typed,
    ``Patterns.Examples.ExtractorsAndEq.overloaded_eq_saved_and_field_not_separated
  ]
  for t in targets do
    let axs ← collectAxioms t
    for ax in axs do
      unless permitted.contains ax do
        throwError s!"Audit failure: theorem {t} depends on unpermitted axiom {ax}"

  IO.println s!"Audit passed: {diskMods.size} modules, {declCount} declarations, 0 local axioms, 0 sorry."
  IO.println s!"Verified {targets.size} core and example theorems (axioms ⊆ \{propext, Classical.choice, Quot.sound})."

-- Log selected theorem signatures into `.lake/audit.log`
#check @Patterns.evalPat_structural_silent
#check @Patterns.SepCheck.sound
#check @Patterns.ChecksPat.sound
#check @Patterns.HasType.fundamental
#check @Patterns.HasType.safety
#check @Patterns.HasType.capture_prediction
#check @Patterns.HasType.ro_immutability
#check @Patterns.SepCheck.disjoint_cells
#check @Patterns.Examples.Storage.boxedPair_survives_dropped_sibling_typed
#check @Patterns.Examples.CaptureBugs.unsound_pure_narrowing_not_hasType
#check @Patterns.Examples.LinearMatch.linear_structural_fallthrough_typed
#check @Patterns.Examples.LinearMatch.linear_guarded_retry_illTyped
#check @Patterns.Examples.ExtractorsAndEq.stable_eq_disjoint_fallthrough_typed
#check @Patterns.Examples.ExtractorsAndEq.overloaded_eq_saved_and_field_not_separated
