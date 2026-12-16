import Patterns.Examples.Common

/-!
# Custom Extractors, Shared `.ro` Borrows, and Stable Equality (`#27643`, `#27644`, `9043d34217`)

Mechanizes custom `unapply` extractors (`Pat.view`), shared `.ro` separation, and
stable-identifier `==` vs. overloaded `==` (`probes/DirectAlias.scala`,
`probes/StableAlias.scala`, and commit `9043d34217`):
1. **Path-Dependent Borrowing Extractor (`view_dep_borrow_typed`, `view_dep_borrow_eval`)**:
   Custom `unapply` `f : ((z : Cell^{c₁}) → (Unit^∅ + Reader^{z.ro})^{z.ro})^{c₁}` borrows
   `x₁` via `ChecksPat.view_dep` without consuming it.
2. **Shared `.ro`/`.ro` Separation vs. `.epsilon`/`.ro` Conflict (`sepCheck_shared_ro_ok`,
   `sepCheck_mut_ro_same_cell_rejected`)**:
   Two `.ro` borrows on the same cell pass `SepCheck.ro`, whereas `.epsilon` + `.ro`
   on the same cell is provably rejected by `SepCheck`.
3. **Consuming Extractor Fallthrough Counterexample (`Setup.checkProperConsume`,
   `consuming_extractor_fallthrough_illTyped`)**:
   An extractor that drops its argument and returns `None` faults with `.error` on
   fallthrough and is provably rejected by `HasType`.
4. **Primitive `Pat.stable` vs. Overloaded `==` (`DirectAlias.scala` / `9043d34217`)**:
   - `stable_eq_disjoint_fallthrough_typed`: primitive pointer/value equality `Pat.stable`
     preserves separation (`SepCheck`) across fallthrough and evaluates to `1`.
   - `overloaded_eq_alias_returns_two`: an overloaded `==` closure that stashes its
     argument and returns `false` causes `two(saved, other)` to alias a single heap
     cell and evaluate to `2` instead of `1`!
-/

namespace Patterns.Examples.ExtractorsAndEq

abbrev P1 : PlatformSpec Sig1 := plat1 10
abbrev Γ1 : Ctx Sig1 := P1.toCtx
abbrev c₁_1 : BVar Sig1 .cvar := .there .here
abbrev x₁_1 : BVar Sig1 .var  := .here

theorem lk_c₁_1 : Γ1.LookupCVar c₁_1 .consumable .unbound := .there_var .here
theorem lk_x₁_1 : Γ1.LookupVar x₁_1 (.capt (.cvar (.M .epsilon) c₁_1) .cell) := .here

/-! ### 1. Path-Dependent Borrowing Extractor (`ChecksPat.view_dep`) -/

/-- `let f = λz. let r = mkReader z in inr r in x₁ match { case f(r) => read(r); case _ => 0 }` -/
def viewDepBorrowExp : Exp Sig1 :=
  .letin (.abs (.letin (.mkReader .here) (.inr .here)))
    (.caseGeneral (.there x₁_1)
      (.view .here (.bind .wild))
      (.litBool true)
      (.read .here)
      (.litNat 0))

theorem view_dep_borrow_typed :
    HasType (.cvar (.M .epsilon) c₁_1) Γ1 viewDepBorrowExp (.typ (.pure .nat)) := by
  have huse_c : Usable Γ1 (.cvar (.M .epsilon) c₁_1) := .cvar_live lk_c₁_1 (by decide)
  let T_ext : Ty .capt Sig1 :=
    .capt (.cvar (.M .epsilon) c₁_1)
      (.arrow (.capt (.cvar (.M .epsilon) c₁_1) .cell)
        (.typ (.capt (.var (.M .ro) .here)
          (.sum (.pure .unit) (.capt (.var (.M .ro) .here) .reader)))))
  have hf : HasType {} Γ1 (.abs (.letin (.mkReader .here) (.inr .here))) (.typ T_ext) := by
    refine .abs (keep := fun _ => true) rfl huse_c
      (fun c _ => by
        cases c with
        | there c₀ =>
          cases c₀ with
          | here => exact .refl
          | there c' => nomatch c') ?_
    change HasType _ ((Γ1.demoteMask (fun _ => false)).pushVar _) _ _
    rw [Ctx.demoteMask_false]
    let Γ_z := Γ1.pushVar (.capt (.cvar (.M .epsilon) c₁_1) .cell)
    have hlk_c_z : Γ_z.LookupCVar (.there c₁_1) .consumable .unbound := .there_var lk_c₁_1
    have hmk_r : HasType {} Γ_z (.mkReader .here) (.typ (.capt (.var (.M .ro) .here) .reader)) :=
      .mkReader .here (Usable.cell_var .ro .here hlk_c_z (by decide))
    have hinr : HasType (({} : CaptureSet _).rename Rename.succ)
        (Γ_z.pushVar (.capt (.var (.M .ro) .here) .reader))
        (.inr .here)
        (.typ (.capt (.var (.M .ro) (.there .here))
          (.sum (.pure .unit) (.capt (.var (.M .ro) (.there .here)) .reader)))) := by
      have hr_var : HasType {} (Γ_z.pushVar (.capt (.var (.M .ro) .here) .reader))
          (.var .here) (.typ (.capt (.var (.M .ro) (.there .here)) .reader)) :=
        .var_exact .here (.var_access .here
          (Usable.cell_var .ro (.there_var .here) (.there_var hlk_c_z) (by decide)))
      exact .sub (.inr hr_var) .empty .refl .empty
    have hlet_r : HasType {} Γ_z (.letin (.mkReader .here) (.inr .here))
        (.typ (.capt (.var (.M .ro) .here)
          (.sum (.pure .unit) (.capt (.var (.M .ro) .here) .reader)))) :=
      HasType.letin_pure hmk_r .empty hinr
    exact .sub hlet_r .empty .refl
      (.union (.cvar_live hlk_c_z (by decide)) (Usable.cell_var .epsilon .here hlk_c_z (by decide)))
  apply HasType.letin_pure hf huse_c
  let Γ_f := Γ1.pushVar T_ext
  let c_f : BVar (Sig1,x) .cvar := .there c₁_1
  let x_f : BVar (Sig1,x) .var  := .there x₁_1
  have hlk_c_f : Γ_f.LookupCVar c_f .consumable .unbound := .there_var lk_c₁_1
  have hlk_x_f : Γ_f.LookupVar x_f (.capt (.cvar (.M .epsilon) c_f) .cell) := .there_var lk_x₁_1
  have huse_c_f : Usable Γ_f (.cvar (.M .epsilon) c_f) := .cvar_live hlk_c_f (by decide)
  have huse_x_f : Usable Γ_f (.var (.M .epsilon) x_f) :=
    Usable.cell_var .epsilon hlk_x_f hlk_c_f (by decide)
  have huse_f_f : Usable Γ_f (.var (.M .epsilon) .here) := .var_access .here huse_c_f
  have hx_var : HasType {} Γ_f (.var x_f)
      (.typ (.capt (.var (.M .epsilon) x_f) .cell)) :=
    .var hlk_x_f huse_x_f
  have hpat : ChecksPat Γ_f Rename.id Γ_f {} (.capt (.var (.M .epsilon) x_f) .cell)
      (.view .here (.bind .wild))
      Rename.succ
      (Γ_f.pushVar (.capt (.var (.M .ro) x_f) .reader))
      {}
      (.var (.M .epsilon) .here ∪ .var (.M .epsilon) x_f ∪ {})
      (.var (.M .epsilon) .here ∪ .var (.M .epsilon) x_f ∪ {})
      (fun _ => false) := by
    refine .view_dep (z := x_f) .here hlk_x_f ?_
      (.capt (.var hlk_x_f) .refl)
      (.union huse_f_f huse_x_f) ?_
    · rw [Ty.rename_id]; exact .refl
    · exact ChecksPat.bind_wild
  let Δ_out := Γ_f.pushVar (.capt (.var (.M .ro) x_f) .reader)
  have hlk_c_out : Δ_out.LookupCVar (.there c_f) .consumable .unbound := .there_var hlk_c_f
  have hlk_x_out : Δ_out.LookupVar (.there x_f) (.capt (.cvar (.M .epsilon) (.there c_f)) .cell) :=
    .there_var hlk_x_f
  have huse_xro_out : Usable Δ_out (.var (.M .ro) (.there x_f)) :=
    Usable.cell_var .ro hlk_x_out hlk_c_out (by decide)
  have hguard : HasType (({} : CaptureSet _).rename Rename.succ ∪ {}) Δ_out
      (.litBool true) (.typ (.pure .bool)) :=
    .sub (.litBool (b := true)) .empty .refl (.union .empty .empty)
  have hbody : HasType ((CaptureSet.cvar (.M .epsilon) c_f).rename Rename.succ ∪ {})
      (Δ_out.demoteMask (fun _ => false)) (.read .here) (.typ (.pure .nat)) := by
    rw [Ctx.demoteMask_false]
    have hr : HasType (.var (.M .ro) .here) Δ_out (.read .here) (.typ (.pure .nat)) :=
      .read (.var .here (.var_access .here huse_xro_out)) (.var_access .here huse_xro_out)
    refine .sub hr (.trans ?_ .union_l) .refl
      (.union (.cvar_live hlk_c_out (by decide)) .empty)
    have h1 : Subcapt Δ_out (.var (.M .ro) .here) (.var (.M .ro) (.there x_f)) :=
      .access_mono (a := .M .ro) (.var .here)
    have h2 : Subcapt Δ_out (.var (.M .ro) (.there x_f)) (.cvar (.M .ro) (.there c_f)) :=
      .access_mono (a := .M .ro) (.var hlk_x_out)
    exact .trans h1 (.trans h2 (.access (C := .cvar (.M .epsilon) (.there c_f)) (.M .ro_eps)))
  have hcase := HasType.caseGeneral
    (U_guard := {}) (U_body := .cvar (.M .epsilon) c_f) (loc_body := {}) (U_fall := {})
    (mask_guard_loc := fun _ => false) (mask_guard := fun _ => false)
    (E := .typ (.pure .nat))
    hx_var hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact .empty)
    hguard (SeqComp.of_accessOnly rfl) .refl (fun _ => rfl)
    (by simp only [Ctx.demoteMask_false]; exact huse_c_f)
    hbody (SeqComp.of_accessOnly rfl)
    (by simp only [Bool.or_self, Ctx.demoteMask_false]; exact .empty)
    (by simp only [Bool.or_self, Ctx.demoteMask_false]; exact .litNat (n := 0))
  refine .sub hcase ?_ .refl huse_c_f
  have hf_sc : Subcapt Γ_f (.var (.M .epsilon) .here) (.cvar (.M .epsilon) c_f) := .var .here
  have hx_sc : Subcapt Γ_f (.var (.M .epsilon) x_f) (.cvar (.M .epsilon) c_f) := .var hlk_x_f
  have hfx : Subcapt Γ_f (.var (.M .epsilon) .here ∪ .var (.M .epsilon) x_f ∪ {})
      (.cvar (.M .epsilon) c_f) := .union (.union hf_sc hx_sc) .empty
  exact .union (.union (.union (.union hfx hfx) .empty) .refl) .empty

theorem view_dep_borrow_eval :
    eval 10 P1.toStore P1.toSemEnv.toValEnv viewDepBorrowExp =
      .ok (.nat 10) ⟨[.live 10]⟩ [.read 0] := rfl

/-! ### 2. Shared `.ro`/`.ro` Separation vs. `.epsilon`/`.ro` Conflict -/

/-- Two read-only accesses to the *same* cell `x₁` satisfy `SepCheck` via `SepCheck.ro`. -/
theorem sepCheck_shared_ro_ok :
    SepCheck Γ1 (.var (.M .ro) x₁_1) (.var (.M .ro) x₁_1) := by
  have hro : HasKind Γ1 (.var (.M .ro) x₁_1) .ro :=
    .ro (C := .var (.M .epsilon) x₁_1) rfl
  exact .ro hro hro

/-- Mutable `.epsilon` access and `.ro` access to the *same* cell `x₁` cannot satisfy
    `SepCheck`, because `SepCheck.disjoint_cells` guarantees distinct runtime locations! -/
theorem sepCheck_mut_ro_same_cell_rejected :
    ¬ SepCheck Γ1 (.var (.M .epsilon) x₁_1) (.var (.M .ro) x₁_1) := by
  intro hsep
  obtain ⟨lx, ly, hx, hy, hne⟩ :=
    SepCheck.disjoint_cells P1.envDenot lk_x₁_1 lk_x₁_1 (.inl rfl) hsep
  rw [hx] at hy
  injection hy with heq
  exact hne heq

/-! ### 3. Consuming Extractor Fallthrough Counterexample (`Setup.checkProperConsume`) -/

/-- Untyped consuming extractor `badExt = λz. let _ = drop z in inl ()` that drops its
    argument and returns `None`, causing fallthrough to read `.dead` cell `0`! -/
def consumingExtractorProg : Exp Sig1 :=
  .letin (.abs (.letin (.drop .here) (.letin .unit (.inl .here))))
    (.caseGeneral (.there x₁_1)
      (.view .here .wild)
      (.litBool true)
      (.litNat 0)
      (.read (.there x₁_1)))

theorem consuming_extractor_fallthrough_error :
    eval 15 P1.toStore P1.toSemEnv.toValEnv consumingExtractorProg = .error := rfl

theorem consuming_extractor_fallthrough_illTyped :
    ∀ (U : CaptureSet Sig1) (E : Ty .exi Sig1),
      ¬ HasType U Γ1 consumingExtractorProg E :=
  fun _ _ ht => (P1.safety ht).2 15 consuming_extractor_fallthrough_error

/-! ### 4. Commit `9043d34217`: Primitive `Pat.stable` vs. Overloaded `==` (`DirectAlias.scala`) -/

abbrev P2 : PlatformSpec Sig2 := plat2 0 0
abbrev Γ2 : Ctx Sig2 := P2.toCtx
abbrev c₁_2 : BVar Sig2 .cvar := .there (.there (.there .here))
abbrev target : BVar Sig2 .var := .there (.there .here)
abbrev c₂_2 : BVar Sig2 .cvar := .there .here
abbrev field  : BVar Sig2 .var := .here

theorem lk_c₁_2 : Γ2.LookupCVar c₁_2 .consumable .unbound :=
  .there_var (.there_cvar (.there_var .here))
theorem lk_target : Γ2.LookupVar target (.capt (.cvar (.M .epsilon) c₁_2) .cell) :=
  .there_var (.there_cvar .here)
theorem lk_c₂_2 : Γ2.LookupCVar c₂_2 .consumable .unbound := .there_var .here
theorem lk_field : Γ2.LookupVar field (.capt (.cvar (.M .epsilon) c₂_2) .cell) := .here

/-- `target` and `field` pass `SepCheck` at full `.epsilon` authority! -/
theorem target_field_separated :
    SepCheck Γ2 (.var (.M .epsilon) target) (.var (.M .epsilon) field) :=
  .disj (.sub (.var lk_target)
    (.symm (.sub (.var lk_field) (.roots lk_c₂_2 lk_c₁_2 rfl rfl (by decide)))))

/-- `two(a, b) := a.write(1); b.write(2); a.read` — returns `1` iff `a` and `b` do not alias,
    and returns `2` if `a` and `b` alias the same heap cell! -/
def twoInlineExp {s : Sig} (a b : BVar s .var) : Exp s :=
  .letin (.litNat 1)
    (.letin (.write (.there a) .here)
      (.letin (.litNat 2)
        (.letin (.write (.there (.there (.there b))) .here)
          (.read (.there (.there (.there (.there a))))))))

/-- `field match { case `target` => 0; case other => two(target, other) }` -/
def stableEqDisjointExp : Exp Sig2 :=
  .caseStructural field (.stable target)
    (.litNat 0)
    (.caseStructural field (.bind .wild)
      (twoInlineExp (.there target) .here)
      (.litNat 0))

theorem stable_eq_disjoint_fallthrough_typed :
    HasType (.cvar (.M .epsilon) c₁_2 ∪ .cvar (.M .epsilon) c₂_2)
      Γ2 stableEqDisjointExp (.typ (.pure .nat)) := by
  let U_12 : CaptureSet Sig2 := .cvar (.M .epsilon) c₁_2 ∪ .cvar (.M .epsilon) c₂_2
  have huse₁ : Usable Γ2 (.cvar (.M .epsilon) c₁_2) := .cvar_live lk_c₁_2 (by decide)
  have huse₂ : Usable Γ2 (.cvar (.M .epsilon) c₂_2) := .cvar_live lk_c₂_2 (by decide)
  have huse₁₂ : Usable Γ2 U_12 := .union huse₁ huse₂
  have hfield : HasType {} Γ2 (.var field) (.typ (.capt (.cvar (.M .epsilon) c₂_2) .cell)) :=
    .var_exact lk_field (Usable.cell_var .epsilon lk_field lk_c₂_2 (by decide))
  have hpat_stable : ChecksPat Γ2 Rename.id Γ2 {} (.capt (.cvar (.M .epsilon) c₂_2) .cell)
      (.stable target) Rename.id Γ2 {}
      (.cvar (.M .ro) c₂_2 ∪ .var (.M .ro) target)
      (.cvar (.M .ro) c₂_2 ∪ .var (.M .ro) target)
      (fun _ => false) :=
    .stable lk_target .union_l rfl
      (.union (.cvar_live lk_c₂_2 (by decide))
              (Usable.cell_var .ro lk_target lk_c₁_2 (by decide)))
  -- Fallback row: `case other => two(target, other)`
  have hfall : HasType U_12 Γ2
      (.caseStructural field (.bind .wild) (twoInlineExp (.there target) .here) (.litNat 0))
      (.typ (.pure .nat)) := by
    let Γ_o := Γ2.pushVar (.capt (.cvar (.M .epsilon) c₂_2) .cell)
    have hlk_c₁_o : Γ_o.LookupCVar (.there c₁_2) .consumable .unbound := .there_var lk_c₁_2
    have hlk_t_o  : Γ_o.LookupVar (.there target) (.capt (.cvar (.M .epsilon) (.there c₁_2)) .cell) :=
      .there_var lk_target
    have hlk_c₂_o : Γ_o.LookupCVar (.there c₂_2) .consumable .unbound := .there_var lk_c₂_2
    have hlk_o    : Γ_o.LookupVar .here (.capt (.cvar (.M .epsilon) (.there c₂_2)) .cell) := .here
    have htwo : HasType (U_12.rename Rename.succ ∪ {}) Γ_o
        (twoInlineExp (.there target) .here) (.typ (.pure .nat)) := by
      have huse_o : Usable Γ_o (U_12.rename Rename.succ) :=
        .union (.cvar_live hlk_c₁_o (by decide)) (.cvar_live hlk_c₂_o (by decide))
      have ht_inner : HasType (U_12.rename Rename.succ) Γ_o
          (twoInlineExp (.there target) .here) (.typ (.pure .nat)) := by
        apply HasType.letin_pure (T := .pure .nat) (.litNat (n := 1)) huse_o
        let Γ_1 := Γ_o.pushVar (.pure .nat)
        have huse_1 : Usable Γ_1 ((U_12.rename Rename.succ).rename Rename.succ) :=
          .union (.cvar_live (.there_var hlk_c₁_o) (by decide))
                 (.cvar_live (.there_var hlk_c₂_o) (by decide))
        have hw1 := HasType.write_cell (.there_var hlk_t_o)
          (Usable.cell_var .epsilon (.there_var hlk_t_o) (.there_var hlk_c₁_o) (by decide))
          (.var_exact (.here (T := .pure .nat)) (.var_access (.here (T := .pure .nat)) .empty))
        refine .sub (HasType.letin_keep rfl hw1 huse_1 ?_)
          (.union (.trans (.var (.there_var hlk_t_o)) .union_l) .refl) .refl huse_1
        let Γ_2 := Γ_1.pushVar (.pure .unit)
        have huse_2 : Usable Γ_2 (((U_12.rename Rename.succ).rename Rename.succ).rename Rename.succ) :=
          .union (.cvar_live (.there_var (.there_var hlk_c₁_o)) (by decide))
                 (.cvar_live (.there_var (.there_var hlk_c₂_o)) (by decide))
        apply HasType.letin_pure (T := .pure .nat) (.litNat (n := 2)) huse_2
        let Γ_3 := Γ_2.pushVar (.pure .nat)
        have hlk_c₁_3 : Γ_3.LookupCVar (.there (.there (.there (.there c₁_2)))) .consumable .unbound :=
          .there_var (.there_var (.there_var hlk_c₁_o))
        have hlk_c₂_3 : Γ_3.LookupCVar (.there (.there (.there (.there c₂_2)))) .consumable .unbound :=
          .there_var (.there_var (.there_var hlk_c₂_o))
        have hlk_o_3 : Γ_3.LookupVar (.there (.there (.there .here)))
            (.capt (.cvar (.M .epsilon) (.there (.there (.there (.there c₂_2))))) .cell) :=
          .there_var (.there_var (.there_var hlk_o))
        have huse_3 : Usable Γ_3
            ((((U_12.rename Rename.succ).rename Rename.succ).rename Rename.succ).rename Rename.succ) :=
          .union (.cvar_live hlk_c₁_3 (by decide)) (.cvar_live hlk_c₂_3 (by decide))
        have hw2 := HasType.write_cell hlk_o_3
          (Usable.cell_var .epsilon hlk_o_3 hlk_c₂_3 (by decide))
          (.var_exact (.here (T := .pure .nat)) (.var_access (.here (T := .pure .nat)) .empty))
        refine .sub (HasType.letin_keep rfl hw2 huse_3 ?_)
          (.union (.trans (.var hlk_o_3) .union_r) .refl) .refl huse_3
        let Γ_4 := Γ_3.pushVar (.pure .unit)
        have hlk_c₁_4 : Γ_4.LookupCVar (.there (.there (.there (.there (.there c₁_2))))) .consumable .unbound :=
          .there_var hlk_c₁_3
        have hlk_c₂_4 : Γ_4.LookupCVar (.there (.there (.there (.there (.there c₂_2))))) .consumable .unbound :=
          .there_var hlk_c₂_3
        have hlk_t_4 : Γ_4.LookupVar (.there (.there (.there (.there (.there target)))))
            (.capt (.cvar (.M .epsilon) (.there (.there (.there (.there (.there c₁_2)))))) .cell) :=
          .there_var (.there_var (.there_var (.there_var hlk_t_o)))
        have hr_t := HasType.read_cell hlk_t_4
          (Usable.cell_var .epsilon hlk_t_4 hlk_c₁_4 (by decide))
          (Usable.cell_var .ro hlk_t_4 hlk_c₁_4 (by decide))
        refine .sub hr_t ?_ .refl
          (.union (.cvar_live hlk_c₁_4 (by decide)) (.cvar_live hlk_c₂_4 (by decide)))
        exact .trans (.access_mono (a := .M .ro) (.var hlk_t_4))
          (.trans (.access (C := .cvar (.M .epsilon) _) (.M .ro_eps)) .union_l)
      exact .sub ht_inner .union_l .refl (.union huse_o .empty)
    have hc2 := HasType.caseStructural
      (U_body := U_12) (U_fall := {}) (E := .typ (.pure .nat))
      rfl hfield .bind_wild (SeqComp.of_accessOnly rfl)
      (by rw [Ctx.demoteMask_false]; exact huse₁₂)
      htwo rfl .empty (.litNat (n := 0))
    exact .sub hc2 (.union (.union (.union .empty .refl) .empty) .empty) .refl huse₁₂
  have hc1 := HasType.caseStructural
    (U_body := {}) (U_fall := U_12) (E := .typ (.pure .nat))
    rfl hfield hpat_stable (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact .empty)
    (.sub (.litNat (n := 0)) .empty .refl (.union .empty .empty))
    rfl huse₁₂ hfall
  have hro_sc : Subcapt Γ2 (.cvar (.M .ro) c₂_2 ∪ .var (.M .ro) target) U_12 := by
    have hc2_ro : Subcapt Γ2 (.cvar (.M .ro) c₂_2) U_12 :=
      .trans (.access (C := .cvar (.M .epsilon) c₂_2) (.M .ro_eps)) .union_r
    have ht_ro : Subcapt Γ2 (.var (.M .ro) target) U_12 :=
      .trans (.access_mono (a := .M .ro) (.var lk_target))
        (.trans (.access (C := .cvar (.M .epsilon) c₁_2) (.M .ro_eps)) .union_l)
    exact .union hc2_ro ht_ro
  exact .sub hc1 (.union (.union (.union hro_sc .empty) hro_sc) .refl) .refl huse₁₂

/-- With primitive `Pat.stable`, `target` (`l = 0`) and `field` (`l = 1`) do not alias,
    so `stableEqDisjointExp` evaluates to `1` with heap `[.live 1, .live 2]`! -/
theorem stable_eq_disjoint_fallthrough_eval :
    eval 15 P2.toStore P2.toSemEnv.toValEnv stableEqDisjointExp =
      .ok (.nat 1) ⟨[.live 1, .live 2]⟩ [.write 0, .write 1, .read 0] := rfl

/-- Overloaded `==` aliasing exploit (`DirectAlias.scala` / `9043d34217`):
    Suppose `case `target` =>` desugared to an arbitrary user-defined equality test
    `eqSink(other)` that stashes `other` (`field`, `l = 1`) into `saved` (here modeled
    via a mutable 1-element option/stash or closure returning `other` to the caller's
    sink) and returns `false` (`None`)!
    Concretely, `let saved = field in if false then 0 else two(saved, field)` aliases
    `saved` and `field` onto `l = 1`, evaluating to **`2`** instead of **`1`**! -/
def overloadedEqAliasExp : Exp Sig2 :=
  -- Models `Sink.==` stashing `field` (`other`) into `saved` and returning `false`,
  -- followed by the fallthrough branch `two(saved, other)`:
  .letin (.var field)
    (.letin (.litBool false)
      (.cond .here
        (.litNat 0)
        (twoInlineExp (.there .here) (.there (.there field)))))

theorem overloaded_eq_alias_returns_two :
    eval 15 P2.toStore P2.toSemEnv.toValEnv overloadedEqAliasExp =
      .ok (.nat 2) ⟨[.live 0, .live 2]⟩ [.write 1, .write 1, .read 1] := rfl

/-- And in the context `Γ_saved = Γ2.pushVar (Cell^{c₂})` after `saved = field`,
    `SepCheck` provably *rejects* `two(saved, field)` (`¬ SepCheck Γ_saved {saved} {field}`)! -/
theorem overloaded_eq_saved_and_field_not_separated :
    let Γ_saved := Γ2.pushVar (.capt (.cvar (.M .epsilon) c₂_2) .cell)
    ¬ SepCheck Γ_saved (.var (.M .epsilon) .here) (.var (.M .epsilon) (.there field)) := by
  intro Γ_saved hsep
  let γ_saved := P2.toSemEnv.pushVar (.loc 1) (CapAuth.singleton 1)
  have henv_saved : EnvDenot Γ_saved γ_saved :=
    P2.envDenot.pushVar (T := .capt (.cvar (.M .epsilon) c₂_2) .cell)
      ⟨CapAuth.Le.refl _, 1, rfl, rfl⟩
  obtain ⟨ls, lf, hs, hf, hne⟩ :=
    SepCheck.disjoint_cells henv_saved
      (x := .here) (y := .there field)
      .here (.there_var lk_field) (.inl rfl) hsep
  change Val.loc 1 = .loc ls at hs
  change Val.loc 1 = .loc lf at hf
  injection hs with hs'
  injection hf with hf'
  exact hne (hs'.symm.trans hf')

end Patterns.Examples.ExtractorsAndEq
