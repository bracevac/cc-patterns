import Patterns.Examples.Common

/-!
# Linear Case-Class Matching: Structural Fallthrough Rollback vs. Guarded Persistence (`#27644`)

Mechanizes Scala 3's separation-checking rules for linear (`consume`-field) case classes
(`#27644`, `probes/Fallthrough.scala`, and `probes/Controls.scala`):
1. **Guardless Structural Fallthrough (`linear_structural_fallthrough_typed`,
   `linear_structural_fallthrough_eval`)**:
   `w : (Cell^{c₁} ⊗ Bool^∅)^{c}` matched against:
   - Row 1 (`caseStructural`): `LinPair(a, true) => drop(a)`
   - Row 2 (fallback): `LinPair(b, _) => write(b, 1); drop(b)`
   Typechecks because `LinPair(a, true)` is purely structural (`isStructural = true`),
   so its failure exit `U_no` is `.ro` (drop-free) and `w`'s consumable authority rolls
   back on fallthrough to row 2!
2. **Guarded Linear Retry Rejection (`linear_guarded_retry_eval_error`,
   `linear_guarded_retry_illTyped`)**:
   `LinPair(a, _) if { drop(a); false } => ...; case LinPair(b, _) => read(b)`
   evaluates on the concrete store to `.error` (use-after-drop on `.dead` cell `0`)
   and is provably untypable (`∀ U E, ¬ HasType U ...`).
3. **Linear Duplicate / Whole-Value Reuse Rejection (`linear_double_drop_eval_error`,
   `linear_double_drop_illTyped`)**:
   Unpacking `LinPair(a, _)` and dropping both `a` and the outer cell evaluates to
   `.error` (double-drop) and is provably untypable (`∀ U E, ¬ HasType U ...`).
-/

namespace Patterns.Examples.LinearMatch

abbrev P1 : PlatformSpec Sig1 := plat1 10
abbrev Γ1 : Ctx Sig1 := P1.toCtx

abbrev c₁ : BVar Sig1 .cvar := .there .here
abbrev x₁ : BVar Sig1 .var  := .here

theorem lk_c₁ : Γ1.LookupCVar c₁ .consumable .unbound := .there_var .here
theorem lk_x₁ : Γ1.LookupVar x₁ (.capt (.cvar (.M .epsilon) c₁) .cell) := .here

/-- Linear wrapper shape `(Cell^{.here} ⊗ Bool^∅)` modeling
    `case class Wrap(consume val cell: Cell^, flag: Boolean)`. -/
abbrev LinWrapShape (s : Sig) : Ty .shape s :=
  .linProd (.capt (.cvar (.M .epsilon) .here) .cell) (.pure .bool)

/-! ### 1. Positive `#27644`: Guardless Structural Fallthrough (`Fallthrough.scala`) -/

/-- Construct `w = LinPair(x₁, false)`, unpack `(c_w, w)`, and match:
    `case LinPair(a, true) => drop(a)`
    `case LinPair(b, _)    => write(b, 1); drop(b)` -/
def linearFallthroughExp : Exp Sig1 :=
  .letin (.litBool false)
    (.unpack (.mkLinPair (.there x₁) .here)
      (.caseStructural .here
        (.linPair (.bind .wild) (.litBool true))
        (.drop .here)
        (.caseStructural .here
          (.linPair (.bind .wild) .wild)
          (.letin (.litNat 1)
            (.letin (.write (.there .here) .here)
              (.drop (.there (.there .here)))))
          .unit)))

theorem linear_structural_fallthrough_typed :
    HasType (.cvar (.M .epsilon) c₁ ∪ .cvar .drop c₁)
      Γ1 linearFallthroughExp (.typ (.pure .unit)) := by
  let U_top : CaptureSet Sig1 := .cvar (.M .epsilon) c₁ ∪ .cvar .drop c₁
  have huse_top : Usable Γ1 U_top :=
    .union (.cvar_live lk_c₁ (by decide)) (.cvar_unbound lk_c₁ (by decide) (fun _ => rfl))
  apply HasType.letin_pure (.litBool (b := false)) huse_top
  -- Scope `Γ_f = Γ1.pushVar Bool^∅`
  let Γ_f := Γ1.pushVar (.pure .bool)
  let c₁_f : BVar (Sig1,x) .cvar := .there c₁
  let x₁_f : BVar (Sig1,x) .var  := .there x₁
  have hlk_c₁_f : Γ_f.LookupCVar c₁_f .consumable .unbound := .there_var lk_c₁
  have hlk_x₁_f : Γ_f.LookupVar x₁_f (.capt (.cvar (.M .epsilon) c₁_f) .cell) := .there_var lk_x₁
  have hmk : HasType (.cvar (.M .epsilon) c₁_f ∪ {} ∪ (CaptureSet.cvar (.M .epsilon) c₁_f).applyDrop ∪ ({} : CaptureSet _).applyDrop)
      Γ_f (.mkLinPair x₁_f .here)
      (.exi (.capt (.cvar (.M .epsilon) .here) (LinWrapShape _))) := by
    refine .mkLinPair (T₁ := .capt (.cvar (.M .epsilon) .here) .cell) (T₂ := .pure .bool)
      (C₁ := .cvar (.M .epsilon) c₁_f) (C₂ := {})
      (.cvar hlk_c₁_f) .empty (.symm .empty)
      (.var_exact hlk_x₁_f (Usable.cell_var .epsilon hlk_x₁_f hlk_c₁_f (by decide)))
      (.var_exact (T := .pure .bool) .here (.var_access .here .empty))
      (.union (.union (.union (.cvar_live hlk_c₁_f (by decide)) .empty)
                      (.cvar_unbound hlk_c₁_f (by decide) (fun _ => rfl)))
              .empty)
  let mask_c₁ : BVar (Sig1,x) .cvar → Bool := fun c => decide (c = c₁_f)
  have hseq_mk : SeqComp Γ_f
      (.cvar (.M .epsilon) c₁_f ∪ {} ∪ (CaptureSet.cvar (.M .epsilon) c₁_f).applyDrop ∪ ({} : CaptureSet _).applyDrop)
      mask_c₁ {} :=
    ⟨.union (.union (.union .cvar_access .empty) (.cvar_drop (mask := mask_c₁) hlk_c₁_f (by decide))) .empty,
     fun _ _ => .symm .empty⟩
  refine .sub (HasType.unpack (U₂ := {}) (E := .typ (.pure .unit)) hmk hseq_mk .empty ?_)
    (.union (.union (.union (.union .union_l .empty) .union_r) .empty) .empty) .refl
    (.union (.cvar_live hlk_c₁_f (by decide)) (.cvar_unbound hlk_c₁_f (by decide) (fun _ => rfl)))
  -- Inside `unpack`: `c_w = (.there .here)` is `.consumable`, `w = .here : (Cell ⊗ Bool)^{c_w}`
  let Γ_w := (((Γ_f.demoteMask mask_c₁).pushCVar .consumable .unbound).pushVar
    (.capt (.cvar (.M .epsilon) .here) (LinWrapShape _)))
  let c_w : BVar (((Sig1,x),C),x) .cvar := .there .here
  have hlk_cw : Γ_w.LookupCVar c_w .consumable .unbound := .there_var .here
  have huse_cw_eps : Usable Γ_w (.cvar (.M .epsilon) c_w) := .cvar_live hlk_cw (by decide)
  have huse_cw_ro  : Usable Γ_w (.cvar (.M .ro) c_w) := .cvar_live hlk_cw (by decide)
  have huse_cw_drop : Usable Γ_w (.cvar .drop c_w) :=
    .cvar_unbound hlk_cw (by decide) (fun _ => rfl)
  have hw_var : HasType {} Γ_w (.var .here)
      (.typ (.capt (.cvar (.M .epsilon) c_w) (LinWrapShape _))) :=
    .var_exact .here (.var_access .here huse_cw_eps)
  let mask_cw : BVar (((Sig1,x),C),x) .cvar → Bool := fun c => decide (c = c_w)
  let U_lin_w : CaptureSet (((Sig1,x),C),x) := .cvar (.M .epsilon) c_w ∪ .cvar .drop c_w
  have hcov_cw : DropCover Γ_w (.cvar .drop c_w) mask_cw := .cvar_drop hlk_cw (by decide)
  have hcov_Ulin : DropCover Γ_w U_lin_w mask_cw := .union .cvar_access hcov_cw
  -- Row 2 (fallback) first: `case LinPair(b, _) => write(b, 1); drop(b)` in UN-DEMOTED `Γ_w`!
  have hrow2 : HasType U_lin_w Γ_w
      (.caseStructural .here (.linPair (.bind .wild) .wild)
        (.letin (.litNat 1)
          (.letin (.write (.there .here) .here)
            (.drop (.there (.there .here)))))
        .unit)
      (.typ (.pure .unit)) := by
    let Δ_c12 := ((Γ_w.demoteMask mask_cw).pushCVar .consumable .unbound).pushCVar .consumable .unbound
    let loc_c12 : CaptureSet (((((Sig1,x),C),x),C),C) :=
      ((({} : CaptureSet (((Sig1,x),C),x)).rename Rename.succ).rename Rename.succ) ∪
        .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
        .cvar (.M .epsilon) .here ∪ .cvar .drop .here
    have hpat2 := ChecksPat.linPair
      (w₁ := Rename.id)
      (C_lin := .cvar (.M .epsilon) c_w)
      (T₁ := .capt (.cvar (.M .epsilon) .here) .cell) (T₂ := .pure .bool)
      (mask_loc := mask_cw) (mask₁ := mask_cw)
      (mask₂ := fun _ => false) (mask₃ := fun _ => false)
      (U_lin := U_lin_w) (U_ro := .cvar (.M .ro) c_w)
      .refl (.cvar hlk_cw) hcov_cw (fun _ => rfl)
      .union_l .union_l rfl (.union huse_cw_eps huse_cw_drop) huse_cw_ro hcov_Ulin
      (ChecksPat.bind_wild (Δ₁ := Δ_c12) (loc₁ := loc_c12))
      ⟨hcov_Ulin, fun _ _ => .symm .empty⟩
      ⟨hcov_Ulin, fun _ _ => .symm .empty⟩
      (SeqComp.of_accessOnly rfl)
      (SeqComp.of_accessOnly rfl)
      (by rw [Ctx.demoteMask_false]; exact .wild)
    -- In `Δ_b = Δ_c12.pushVar (Cell^{c_cell})` where `c_cell = .there .here` in `Δ_c12` (so `.there (.there .here)` in `Δ_b`)
    let Δ_b := Δ_c12.pushVar (.capt (.cvar (.M .epsilon) (.there .here)) .cell)
    let step_lin : Rename (((Sig1,x),C),x) ((((((Sig1,x),C),x),C),C),x) :=
      (Rename.succ.comp Rename.succ).comp (Rename.succ.comp Rename.id)
    let c_cell_b : BVar ((((((Sig1,x),C),x),C),C),x) .cvar := .there (.there .here)
    have hlk_ccell_b : Δ_b.LookupCVar c_cell_b .consumable .unbound :=
      .there_var (.there_cvar .here)
    have hlk_b : Δ_b.LookupVar .here (.capt (.cvar (.M .epsilon) c_cell_b) .cell) := .here
    have hbody2 : HasType (({} : CaptureSet (((Sig1,x),C),x)).rename step_lin ∪ loc_c12.rename Rename.succ)
        Δ_b
        (.letin (.litNat 1)
          (.letin (.write (.there .here) .here)
            (.drop (.there (.there .here)))))
        (.typ (.pure .unit)) := by
      let U_cell_b : CaptureSet ((((((Sig1,x),C),x),C),C),x) :=
        .cvar (.M .epsilon) c_cell_b ∪ .cvar .drop c_cell_b
      have huse_cell_b : Usable Δ_b U_cell_b :=
        .union (.cvar_live hlk_ccell_b (by decide))
               (.cvar_unbound hlk_ccell_b (by decide) (fun _ => rfl))
      have hwd : HasType U_cell_b Δ_b
          (.letin (.litNat 1)
            (.letin (.write (.there .here) .here)
              (.drop (.there (.there .here)))))
          (.typ (.pure .unit)) := by
        apply HasType.letin_pure (T := .pure .nat) (.litNat (n := 1)) huse_cell_b
        let Δ_bn := Δ_b.pushVar (.pure .nat)
        have hlk_ccell_bn : Δ_bn.LookupCVar (.there c_cell_b) .consumable .unbound :=
          .there_var hlk_ccell_b
        have hlk_b_bn : Δ_bn.LookupVar (.there .here)
            (.capt (.cvar (.M .epsilon) (.there c_cell_b)) .cell) := .there_var hlk_b
        have hw : HasType (.var (.M .epsilon) (.there .here)) Δ_bn
            (.write (.there .here) .here) (.typ (.pure .unit)) :=
          HasType.write_cell hlk_b_bn (Usable.cell_var .epsilon hlk_b_bn hlk_ccell_bn (by decide))
            (.var_exact .here (.var_access .here .empty))
        have huse_bn : Usable Δ_bn (U_cell_b.rename Rename.succ) :=
          .union (.cvar_live hlk_ccell_bn (by decide))
                 (.cvar_unbound hlk_ccell_bn (by decide) (fun _ => rfl))
        refine .sub (HasType.letin_keep rfl hw huse_bn ?_)
          (.union (.trans (.var hlk_b_bn) .union_l) .refl) .refl huse_bn
        let Δ_bnu := Δ_bn.pushVar (.pure .unit)
        have hlk_ccell_bnu : Δ_bnu.LookupCVar (.there (.there c_cell_b)) .consumable .unbound :=
          .there_var hlk_ccell_bn
        have hlk_b_bnu : Δ_bnu.LookupVar (.there (.there .here))
            (.capt (.cvar (.M .epsilon) (.there (.there c_cell_b))) .cell) := .there_var hlk_b_bn
        have hd := HasType.drop hlk_b_bnu (.cvar hlk_ccell_bnu)
          (.union (.union (Usable.cell_var .epsilon hlk_b_bnu hlk_ccell_bnu (by decide))
                          (.cvar_live hlk_ccell_bnu (by decide)))
                  (.cvar_unbound hlk_ccell_bnu (by decide) (fun _ => rfl)))
        exact .sub hd (.union (.union (.trans (.var hlk_b_bnu) .union_l) .union_l) .union_r) .refl
          (.union (.cvar_live hlk_ccell_bnu (by decide))
                  (.cvar_unbound hlk_ccell_bnu (by decide) (fun _ => rfl)))
      have huse_loc : Usable Δ_b
          (({} : CaptureSet (((Sig1,x),C),x)).rename step_lin ∪ loc_c12.rename Rename.succ) := by
        have hlk_c2_b : Δ_b.LookupCVar (.there .here) .consumable .unbound := .there_var .here
        exact .union .empty
          (.union (.union (.union (.union .empty (.cvar_live hlk_ccell_b (by decide)))
                                  (.cvar_unbound hlk_ccell_b (by decide) (fun _ => rfl)))
                          (.cvar_live hlk_c2_b (by decide)))
                  (.cvar_unbound hlk_c2_b (by decide) (fun _ => rfl)))
      refine .sub hwd (.trans ?_ .union_r) .refl huse_loc
      exact .union
        (.trans .union_r (.trans .union_l (.trans .union_l .union_l)))
        (.trans .union_r (.trans .union_l .union_l))
    have hcase2 := HasType.caseStructural
      (U_body := {}) (U_fall := {}) (E := .typ (.pure .unit))
      rfl hw_var hpat2
      ⟨.union (.union (.union .cvar_access (.cvar_drop hlk_cw (by simp [mask_cw]))) .empty) .empty,
       fun _ _ => .symm .empty⟩
      .empty hbody2 rfl .empty .unit
    have hro_le : Subcapt Γ_w (.cvar (.M .ro) c_w) U_lin_w :=
      .trans (.access (C := .cvar (.M .epsilon) c_w) (.M .ro_eps)) .union_l
    exact .sub hcase2
      (.union (.union (.union (.union (.union .refl .empty) .empty) .empty) hro_le) .empty)
      .refl (.union huse_cw_eps huse_cw_drop)
  -- Row 1: `case LinPair(a, true) => drop(a)` with `hrow2` as fallback!
  let Δ_c12 := ((Γ_w.demoteMask mask_cw).pushCVar .consumable .unbound).pushCVar .consumable .unbound
  let loc_c12 : CaptureSet (((((Sig1,x),C),x),C),C) :=
    ((({} : CaptureSet (((Sig1,x),C),x)).rename Rename.succ).rename Rename.succ) ∪
      .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
      .cvar (.M .epsilon) .here ∪ .cvar .drop .here
  let Δ_a := Δ_c12.pushVar (.capt (.cvar (.M .epsilon) (.there .here)) .cell)
  have hpat1 := ChecksPat.linPair
    (w₁ := Rename.id)
    (C_lin := .cvar (.M .epsilon) c_w)
    (T₁ := .capt (.cvar (.M .epsilon) .here) .cell) (T₂ := .pure .bool)
    (mask_loc := mask_cw) (mask₁ := mask_cw)
    (mask₂ := fun _ => false) (mask₃ := fun _ => false)
    (U_lin := U_lin_w) (U_ro := .cvar (.M .ro) c_w)
    .refl (.cvar hlk_cw) hcov_cw (fun _ => rfl)
    .union_l .union_l rfl (.union huse_cw_eps huse_cw_drop) huse_cw_ro hcov_Ulin
    (ChecksPat.bind_wild (Δ₁ := Δ_c12) (loc₁ := loc_c12))
    ⟨hcov_Ulin, fun _ _ => .symm .empty⟩
    ⟨hcov_Ulin, fun _ _ => .symm .empty⟩
    (SeqComp.of_accessOnly rfl)
    (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact ChecksPat.litBool (b := true) (U_ro := {}) .empty rfl .empty)
  have hlk_ccell_a : Δ_a.LookupCVar (.there (.there .here)) .consumable .unbound :=
    .there_var (.there_cvar .here)
  have hlk_c2_a : Δ_a.LookupCVar (.there .here) .consumable .unbound := .there_var .here
  let step_lin : Rename (((Sig1,x),C),x) ((((((Sig1,x),C),x),C),C),x) :=
    (Rename.succ.comp Rename.succ).comp (Rename.succ.comp Rename.id)
  have hdrop1 : HasType (({} : CaptureSet (((Sig1,x),C),x)).rename step_lin ∪ loc_c12.rename Rename.succ)
      Δ_a (.drop .here) (.typ (.pure .unit)) := by
    have hd := HasType.drop (Γ := Δ_a) (x := .here) (C := .cvar (.M .epsilon) (.there (.there .here)))
      .here (.cvar hlk_ccell_a)
      (.union (.union (Usable.cell_var .epsilon .here hlk_ccell_a (by decide))
                      (.cvar_live hlk_ccell_a (by decide)))
              (.cvar_unbound hlk_ccell_a (by decide) (fun _ => rfl)))
    have huse_loc : Usable Δ_a
        (({} : CaptureSet (((Sig1,x),C),x)).rename step_lin ∪ loc_c12.rename Rename.succ) :=
      .union .empty
        (.union (.union (.union (.union .empty (.cvar_live hlk_ccell_a (by decide)))
                                (.cvar_unbound hlk_ccell_a (by decide) (fun _ => rfl)))
                        (.cvar_live hlk_c2_a (by decide)))
                (.cvar_unbound hlk_c2_a (by decide) (fun _ => rfl)))
    refine .sub hd (.trans ?_ .union_r) .refl huse_loc
    have hc_in : Subcapt Δ_a (.cvar (.M .epsilon) (.there (.there .here)))
        (loc_c12.rename Rename.succ) :=
      .trans .union_r (.trans .union_l (.trans .union_l .union_l))
    have hd_in : Subcapt Δ_a (.cvar .drop (.there (.there .here)))
        (loc_c12.rename Rename.succ) :=
      .trans .union_r (.trans .union_l .union_l)
    exact .union (.union (.trans (.var .here) hc_in) hc_in) hd_in
  have hcase1 := HasType.caseStructural
    (U_body := {}) (U_fall := U_lin_w) (E := .typ (.pure .unit))
    rfl hw_var hpat1
    ⟨.union (.union (.union .cvar_access (.cvar_drop hlk_cw (by simp [mask_cw]))) .empty) .empty,
     fun _ _ => .symm .empty⟩
    .empty hdrop1 rfl (.union huse_cw_eps huse_cw_drop) hrow2
  have hro_le : Subcapt Γ_w (.cvar (.M .ro) c_w) U_lin_w :=
    .trans (.access (C := .cvar (.M .epsilon) c_w) (.M .ro_eps)) .union_l
  have hU_target : Subcapt Γ_w
      ((U_lin_w ∪ {} ∪ {}) ∪ {} ∪ (.cvar (.M .ro) c_w) ∪ U_lin_w)
      ((({} : CaptureSet (Sig1,x)).rename Rename.succ).rename Rename.succ ∪
        .cvar (.M .epsilon) c_w ∪ .cvar .drop c_w) := by
    have hlin_in : Subcapt Γ_w U_lin_w
        ((({} : CaptureSet (Sig1,x)).rename Rename.succ).rename Rename.succ ∪
          .cvar (.M .epsilon) c_w ∪ .cvar .drop c_w) :=
      .union (.trans .union_r .union_l) .union_r
    exact .union
      (.union (.union (.union (.union hlin_in .empty) .empty) .empty) (.trans hro_le hlin_in))
      hlin_in
  exact .sub hcase1 hU_target .refl
    (.union (.union .empty huse_cw_eps) huse_cw_drop)

/-- Concrete heap execution of `Fallthrough.scala`:
    Row 1 (`LinPair(a, true)`) misses on `(cell₀, false)` without touching the store;
    row 2 (`LinPair(b, _)`) hits, mutates cell `0` to `1`, and drops cell `0`. -/
theorem linear_structural_fallthrough_eval :
    eval 15 P1.toStore P1.toSemEnv.toValEnv linearFallthroughExp =
      .ok .unit ⟨[.dead]⟩ [.write 0, .drop 0] := rfl

/-! ### 2. Negative `#27644`: Guarded Linear Retry (`Controls.scala` `guard`) -/

/-- Guarded linear retry:
    `w match { case LinPair(a, _) if { drop(a); false } => (); case LinPair(b, _) => read(b) }` -/
def linearGuardedRetryExp : Exp Sig1 :=
  .letin (.litBool false)
    (.unpack (.mkLinPair (.there x₁) .here)
      (.caseGeneral .here
        (.linPair (.bind .wild) .wild)
        (.letin (.drop .here) (.litBool false))
        (.litNat 0)
        (.caseStructural .here
          (.linPair (.bind .wild) .wild)
          (.read .here)
          (.litNat 0))))

/-- Concrete crash: row 1's guard drops cell `0` and returns `false`, so falling through
    to row 2 attempts to read `.dead` cell `0` and faults with `.error`! -/
theorem linear_guarded_retry_eval_error :
    eval 15 P1.toStore P1.toSemEnv.toValEnv linearGuardedRetryExp = .error := rfl

/-- **Universal Untypability of Guarded Linear Retry:**
    For *every* capture budget `U` and *every* result type `E`, `linearGuardedRetryExp`
    is rejected by `HasType`. -/
theorem linear_guarded_retry_illTyped :
    ∀ (U : CaptureSet Sig1) (E : Ty .exi Sig1),
      ¬ HasType U Γ1 linearGuardedRetryExp E :=
  fun _ _ ht => (P1.safety ht).2 15 linear_guarded_retry_eval_error

/-! ### 3. Negative `#27644`: Duplicate / Whole-Value Reuse (`Controls.scala` `duplicate`) -/

/-- Unpacks `LinPair(a, _)`, drops `a`, and then attempts to read the original cell `x₁`
    (or re-drop `a`), violating `DropCover` / `SeqComp` demotion! -/
def linearDoubleDropExp : Exp Sig1 :=
  .letin (.litBool true)
    (.unpack (.mkLinPair (.there x₁) .here)
      (.caseStructural .here
        (.linPair (.bind .wild) .wild)
        (.letin (.drop .here) (.drop (.there .here)))
        .unit))

theorem linear_double_drop_eval_error :
    eval 15 P1.toStore P1.toSemEnv.toValEnv linearDoubleDropExp = .error := rfl

theorem linear_double_drop_illTyped :
    ∀ (U : CaptureSet Sig1) (E : Ty .exi Sig1),
      ¬ HasType U Γ1 linearDoubleDropExp E :=
  fun _ _ ht => (P1.safety ht).2 15 linear_double_drop_eval_error

end Patterns.Examples.LinearMatch
