import Patterns.Examples.Common

/-!
# Compiler Capture Bugs & Fixes (`#27610`, `*:` Tuple Spines, and `#27611`)

Mechanizes three post-`PostTyper` Scala 3 pattern-checking fixes and their
soundness counterexamples:
1. **`#27610` (Tag Narrowing Preserves Nested Boxed Captures)**:
   - Positive (`tagNarrow_preserves_box_typed`): narrowing `Option[□Cell^{c₁}]`
     (`((Unit^∅) + (□Cell^{c₁})^∅)^∅`) by `.inrTag` via `TagRefine.sum_inr`
     preserves `□(Cell^{c₁})` and charges `{c₁}` upon unboxing.
   - Soundness counterexample (`unsound_pure_narrowing_not_semTyped`,
     `unsound_pure_narrowing_not_hasType`): erasing nested captures to `∅` on a
     `{}`-outer scrutinee would allow mutating cell `0` under `U = {}`, violating
     `HasType.ro_immutability`.
2. **Right-Nested `*:` Cons-Tuple Spine Projection (`consSpine_second_typed`)**:
   - Matching `_ *: open b *: _` on a 3-element boxed tuple charges only `{c₂}`.
3. **`#27611` (Alternative Binders & `match` Return Avoidance via `∃c`)**:
   - `alt_binder_widen_typed`: `(inl(a) | inr(a))` joins branch contexts via `CtxJoinLe`
     to `Reader^{c₁, c₂}`.
   - `match_return_avoid_exi_typed`: branch-local allocation escapes cleanly via
     existential packing `∃d. Cell^{d}`.
-/

namespace Patterns.Examples.CaptureBugs

/-! ### 1. `#27610`: Safe Tag Narrowing vs. Unsound Pure Narrowing -/

abbrev P1 : PlatformSpec Sig1 := plat1 10
abbrev Γ1 : Ctx Sig1 := P1.toCtx

abbrev c₁_1 : BVar Sig1 .cvar := .there .here
abbrev x₁_1 : BVar Sig1 .var  := .here

theorem lk_c₁_1 : Γ1.LookupCVar c₁_1 .consumable .unbound := .there_var .here
theorem lk_x₁_1 : Γ1.LookupVar x₁_1 (.capt (.cvar (.M .epsilon) c₁_1) .cell) := .here

abbrev BoxedOptTy (s : Sig) (c : BVar s .cvar) : Ty .capt s :=
  .pure (.sum (.pure .unit) (.pure (.box (.capt (.cvar (.M .epsilon) c) .cell))))

/-- `let b = box x₁ in let opt = inr b in opt match { case (_ : Some) & inr(open a) => read(a) }` -/
def tagNarrowGoodExp : Exp Sig1 :=
  .letin (.box x₁_1)
    (.letin (.inr .here)
      (.caseStructural .here
        (.typed .inrTag (.inr (.unbox (.bind .wild))))
        (.read .here)
        (.litNat 0)))

theorem tagNarrow_preserves_box_typed :
    HasType (.cvar (.M .epsilon) c₁_1) Γ1 tagNarrowGoodExp (.typ (.pure .nat)) := by
  have huse_c : Usable Γ1 (.cvar (.M .epsilon) c₁_1) := .cvar_live lk_c₁_1 (by decide)
  have hbox : HasType {} Γ1 (.box x₁_1)
      (.typ (.pure (.box (.capt (.cvar (.M .epsilon) c₁_1) .cell)))) :=
    .box (.var_exact lk_x₁_1 (Usable.cell_var .epsilon lk_x₁_1 lk_c₁_1 (by decide)))
  apply HasType.letin_pure hbox huse_c
  let Γ_b := Γ1.pushVar (.pure (.box (.capt (.cvar (.M .epsilon) c₁_1) .cell)))
  have huse_c_b : Usable Γ_b (.cvar (.M .epsilon) (.there c₁_1)) :=
    .cvar_live (.there_var lk_c₁_1) (by decide)
  have hinr : HasType {} Γ_b (.inr .here) (.typ (BoxedOptTy _ (.there c₁_1))) :=
    .inr (.var_pure (S := .box (.capt (.cvar (.M .epsilon) (.there c₁_1)) .cell))
      .here rfl (.var_access .here .empty))
  apply HasType.letin_pure hinr huse_c_b
  let Γ_o := Γ_b.pushVar (BoxedOptTy _ (.there c₁_1))
  let c_o : BVar ((Sig1,x),x) .cvar := .there (.there c₁_1)
  have hlk_c_o : Γ_o.LookupCVar c_o .consumable .unbound := .there_var (.there_var lk_c₁_1)
  have huse_c_o : Usable Γ_o (.cvar (.M .epsilon) c_o) := .cvar_live hlk_c_o (by decide)
  have hopt : HasType {} Γ_o (.var .here) (.typ (BoxedOptTy _ c_o)) :=
    .var_exact .here (.var_access .here .empty)
  have hunbox := ChecksPat.unbox_bind_wild (Γ₀ := Γ_o) (w₁ := Rename.id) (Δ₁ := Γ_o)
    (T_inner := .capt (.cvar (.M .epsilon) c_o) .cell)
    (U_open := .cvar (.M .epsilon) c_o) rfl huse_c_o .refl
  have hinr_pat : ChecksPat Γ_o Rename.id Γ_o {}
      (.capt {} (.tagged .inrTag (.sum (.pure .unit) (.pure (.box (.capt (.cvar (.M .epsilon) c_o) .cell))))))
      (.inr (.unbox (.bind .wild)))
      Rename.succ (Γ_o.pushVar (.capt (.cvar (.M .epsilon) c_o) .cell)) {}
      ({} ∪ (.cvar (.M .epsilon) c_o ∪ {})) {} (fun _ => false) :=
    .inr (C := {}) (U_ro := {}) (.capt .refl .tagged_forget) .empty rfl .empty hunbox
  have htyped_pat : ChecksPat Γ_o Rename.id Γ_o {} (BoxedOptTy _ c_o)
      (.typed .inrTag (.inr (.unbox (.bind .wild))))
      Rename.succ (Γ_o.pushVar (.capt (.cvar (.M .epsilon) c_o) .cell)) {}
      ({} ∪ ({} ∪ (.cvar (.M .epsilon) c_o ∪ {}))) ({} ∪ {}) (fun _ => false) :=
    .typed .sum_inr .empty rfl .empty hinr_pat
  have hcase := HasType.caseStructural
    (U_body := .cvar (.M .epsilon) c_o) (U_fall := {}) (E := .typ (.pure .nat))
    rfl hopt htyped_pat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact huse_c_o)
    (HasType.read_here_cell hlk_c_o (by decide))
    rfl .empty (.litNat (n := 0))
  refine .sub hcase ?_ .refl huse_c_o
  exact .union
    (.union (.union (.union .empty (.union .empty (.union .refl .empty))) .refl) (.union .empty .empty))
    .empty

theorem tagNarrow_preserves_box_eval :
    eval 10 P1.toStore P1.toSemEnv.toValEnv tagNarrowGoodExp =
      .ok (.nat 10) ⟨[.live 10]⟩ [.read 0] := rfl

/-- Counterexample program for `#27610`: boxes `x₁`, wraps in `Some`, matches
    `(_ : Some) & inr(open a)`, and mutates `write(a, 99)`!
    If `#27610` narrowed `Some` to pure `Some[□(Cell^∅)]`, this program would have
    static use effect `U = {}`! -/
def unsoundPureNarrowMutExp : Exp Sig1 :=
  .letin (.box x₁_1)
    (.letin (.inr .here)
      (.caseStructural .here
        (.typed .inrTag (.inr (.unbox (.bind .wild))))
        (.letin (.litNat 99) (.write (.there .here) .here))
        .unit))

theorem unsoundPureNarrowMut_eval :
    eval 10 P1.toStore P1.toSemEnv.toValEnv unsoundPureNarrowMutExp =
      .ok .unit ⟨[.live 99]⟩ [.write 0] := rfl

/-- **Soundness Counterexample Theorem (`#27610`):**
    `unsoundPureNarrowMutExp` *cannot* satisfy `SemTyped {} Γ1 ...` (nor `HasType {} Γ1 ...`),
    because `U = {}` has `.ro` kind (`writeLocs = ∅`), yet execution mutates cell `0`
    from `10` to `99`! -/
theorem unsound_pure_narrowing_not_semTyped :
    ¬ SemTyped {} Γ1 unsoundPureNarrowMutExp (.typ (.pure .unit)) := by
  intro hsem
  obtain ⟨fuel₀, v₀, σ₀, τ₀, hev₀, heff, _⟩ :=
    hsem P1.toSemEnv P1.envDenot P1.toStore P1.sepRootsInDom (P1.allLive {})
  obtain ⟨_, hσ, _⟩ := eval_ok_align hev₀ unsoundPureNarrowMut_eval
  subst hσ
  have hpres := heff.frame_val 0 10 rfl (fun hw => hw) (fun hd => hd)
  cases hpres

theorem unsound_pure_narrowing_not_hasType :
    ¬ HasType {} Γ1 unsoundPureNarrowMutExp (.typ (.pure .unit)) :=
  fun ht => unsound_pure_narrowing_not_semTyped ht.fundamental

/-! ### 2. Right-Nested `*:` Cons-Tuple Spine Projection -/

abbrev P3 : PlatformSpec Sig3 := plat3 10 20 30
abbrev Γ3 : Ctx Sig3 := P3.toCtx

abbrev c₁_3 : BVar Sig3 .cvar := .there (.there (.there (.there (.there .here))))
abbrev x₁_3 : BVar Sig3 .var  := .there (.there (.there (.there .here)))
abbrev c₂_3 : BVar Sig3 .cvar := .there (.there (.there .here))
abbrev x₂_3 : BVar Sig3 .var  := .there (.there .here)
abbrev c₃_3 : BVar Sig3 .cvar := .there .here
abbrev x₃_3 : BVar Sig3 .var  := .here

theorem lk_c₁_3 : Γ3.LookupCVar c₁_3 .consumable .unbound :=
  .there_var (.there_cvar (.there_var (.there_cvar (.there_var .here))))
theorem lk_x₁_3 : Γ3.LookupVar x₁_3 (.capt (.cvar (.M .epsilon) c₁_3) .cell) :=
  .there_var (.there_cvar (.there_var (.there_cvar .here)))
theorem lk_c₂_3 : Γ3.LookupCVar c₂_3 .consumable .unbound :=
  .there_var (.there_cvar (.there_var .here))
theorem lk_x₂_3 : Γ3.LookupVar x₂_3 (.capt (.cvar (.M .epsilon) c₂_3) .cell) :=
  .there_var (.there_cvar .here)
theorem lk_c₃_3 : Γ3.LookupCVar c₃_3 .consumable .unbound := .there_var .here
theorem lk_x₃_3 : Γ3.LookupVar x₃_3 (.capt (.cvar (.M .epsilon) c₃_3) .cell) := .here

abbrev BoxedTripleTy (s : Sig) (ca cb cc : BVar s .cvar) : Ty .capt s :=
  .pure (.prod (.pure (.box (.capt (.cvar (.M .epsilon) ca) .cell)))
               (.pure (.prod (.pure (.box (.capt (.cvar (.M .epsilon) cb) .cell)))
                             (.pure (.box (.capt (.cvar (.M .epsilon) cc) .cell))))))

/-- Build `□x₁ *: □x₂ *: □x₃ *: EmptyTuple` and match `_ *: open b *: _ => read(b)`. -/
def consSpineSecondExp : Exp Sig3 :=
  .letin (.box x₁_3)
    (.letin (.box (.there x₂_3))
      (.letin (.box (.there (.there x₃_3)))
        (.letin (.pair (.there .here) .here)
          (.letin (.pair (.there (.there (.there .here))) .here)
            (.caseStructural .here
              (.pair .wild (.pair (.unbox (.bind .wild)) .wild))
              (.read .here)
              (.litNat 0))))))

theorem consSpine_second_typed :
    HasType (.cvar (.M .epsilon) c₂_3) Γ3 consSpineSecondExp (.typ (.pure .nat)) := by
  have huse₂ : Usable Γ3 (.cvar (.M .epsilon) c₂_3) := .cvar_live lk_c₂_3 (by decide)
  apply HasType.letin_pure
    (.box (.var_exact lk_x₁_3 (Usable.cell_var .epsilon lk_x₁_3 lk_c₁_3 (by decide)))) huse₂
  let Γ_1 := Γ3.pushVar (.pure (.box (.capt (.cvar (.M .epsilon) c₁_3) .cell)))
  apply HasType.letin_pure
    (.box (.var_exact (.there_var lk_x₂_3)
      (Usable.cell_var .epsilon (.there_var lk_x₂_3) (.there_var lk_c₂_3) (by decide))))
    (.cvar_live (.there_var lk_c₂_3) (by decide))
  let Γ_2 := Γ_1.pushVar (.pure (.box (.capt (.cvar (.M .epsilon) (.there c₂_3)) .cell)))
  apply HasType.letin_pure
    (.box (.var_exact (.there_var (.there_var lk_x₃_3))
      (Usable.cell_var .epsilon (.there_var (.there_var lk_x₃_3))
        (.there_var (.there_var lk_c₃_3)) (by decide))))
    (.cvar_live (.there_var (.there_var lk_c₂_3)) (by decide))
  let Γ_3 := Γ_2.pushVar (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there c₃_3))) .cell)))
  have hmk23 : HasType {} Γ_3 (.pair (.there .here) .here)
      (.typ (.pure (.prod
        (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there (.there c₂_3)))) .cell)))
        (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there (.there c₃_3)))) .cell)))))) :=
    .sub (.pair (.var_pure (.there_var .here) rfl (.var_access (.there_var .here) .empty))
                (.var_pure .here rfl (.var_access .here .empty)))
      .refl (.typ (.capt Subcapt.idem .refl)) .empty
  apply HasType.letin_pure hmk23
    (.cvar_live (.there_var (.there_var (.there_var lk_c₂_3))) (by decide))
  let Γ_4 := Γ_3.pushVar (.pure (.prod
    (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there (.there c₂_3)))) .cell)))
    (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there (.there c₃_3)))) .cell)))))
  have hmk123 : HasType {} Γ_4 (.pair (.there (.there (.there .here))) .here)
      (.typ (BoxedTripleTy _
        (.there (.there (.there (.there c₁_3))))
        (.there (.there (.there (.there c₂_3))))
        (.there (.there (.there (.there c₃_3)))))) := by
    have hb1 : HasType {} Γ_4 (.var (.there (.there (.there .here))))
        (.typ (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there (.there (.there c₁_3))))) .cell)))) :=
      .var_pure (.there_var (.there_var (.there_var .here))) rfl
        (.var_access (.there_var (.there_var (.there_var .here))) .empty)
    have hp23 : HasType {} Γ_4 (.var .here)
        (.typ (.pure (.prod
          (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there (.there (.there c₂_3))))) .cell)))
          (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there (.there (.there c₃_3))))) .cell)))))) :=
      .var_exact .here (.var_access .here .empty)
    exact .sub (.pair hb1 hp23) .refl (.typ (.capt Subcapt.idem .refl)) .empty
  apply HasType.letin_pure hmk123
    (.cvar_live (.there_var (.there_var (.there_var (.there_var lk_c₂_3)))) (by decide))
  let Γ_t := Γ_4.pushVar (BoxedTripleTy _
    (.there (.there (.there (.there c₁_3))))
    (.there (.there (.there (.there c₂_3))))
    (.there (.there (.there (.there c₃_3)))))
  let c₁_t : BVar (((((Sig3,x),x),x),x),x) .cvar := .there (.there (.there (.there (.there c₁_3))))
  let c₂_t : BVar (((((Sig3,x),x),x),x),x) .cvar := .there (.there (.there (.there (.there c₂_3))))
  let c₃_t : BVar (((((Sig3,x),x),x),x),x) .cvar := .there (.there (.there (.there (.there c₃_3))))
  have hlk_c₂_t : Γ_t.LookupCVar c₂_t .consumable .unbound :=
    .there_var (.there_var (.there_var (.there_var (.there_var lk_c₂_3))))
  have huse_c₂_t : Usable Γ_t (.cvar (.M .epsilon) c₂_t) := .cvar_live hlk_c₂_t (by decide)
  have htriple : HasType {} Γ_t (.var .here) (.typ (BoxedTripleTy _ c₁_t c₂_t c₃_t)) :=
    .var_exact .here (.var_access .here .empty)
  have hunbox₂ := ChecksPat.unbox_bind_wild (Γ₀ := Γ_t) (w₁ := Rename.id) (Δ₁ := Γ_t)
    (T_inner := .capt (.cvar (.M .epsilon) c₂_t) .cell)
    (U_open := .cvar (.M .epsilon) c₂_t) rfl huse_c₂_t .refl
  have htail : ChecksPat Γ_t (Rename.id.comp Rename.id) Γ_t {}
      ((Ty.pure (.prod (.pure (.box (.capt (.cvar (.M .epsilon) c₂_t) .cell)))
                       (.pure (.box (.capt (.cvar (.M .epsilon) c₃_t) .cell))))).rename Rename.id)
      (.pair (.unbox (.bind .wild)) .wild)
      Rename.succ (Γ_t.pushVar (.capt (.cvar (.M .epsilon) c₂_t) .cell)) {}
      ({} ∪ (.cvar (.M .epsilon) c₂_t ∪ {}) ∪ {}) {} (fun _ => false) := by
    have h := ChecksPat.pair_pure
      (T₂ := .pure (.box (.capt (.cvar (.M .epsilon) c₃_t) .cell)))
      hunbox₂ .wild rfl rfl rfl
    rw [Rename.comp_id] at h
    exact h
  have hpat : ChecksPat Γ_t Rename.id Γ_t {} (BoxedTripleTy _ c₁_t c₂_t c₃_t)
      (.pair .wild (.pair (.unbox (.bind .wild)) .wild))
      Rename.succ (Γ_t.pushVar (.capt (.cvar (.M .epsilon) c₂_t) .cell)) {}
      ({} ∪ {} ∪ ({} ∪ (.cvar (.M .epsilon) c₂_t ∪ {}) ∪ {})) {} (fun _ => false) := by
    have h := ChecksPat.pair_pure
      (T₁ := .pure (.box (.capt (.cvar (.M .epsilon) c₁_t) .cell)))
      .wild htail rfl rfl rfl
    rw [Rename.id_comp] at h
    exact h
  have hcase := HasType.caseStructural
    (U_body := .cvar (.M .epsilon) c₂_t) (U_fall := {}) (E := .typ (.pure .nat))
    rfl htriple hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact huse_c₂_t)
    (HasType.read_here_cell hlk_c₂_t (by decide))
    rfl .empty (.litNat (n := 0))
  refine .sub hcase ?_ .refl huse_c₂_t
  exact .union
    (.union
      (.union
        (.union (.union .empty .empty) (.union (.union .empty (.union .refl .empty)) .empty))
        .refl)
      .empty)
    .empty

theorem consSpine_second_eval :
    eval 15 P3.toStore P3.toSemEnv.toValEnv consSpineSecondExp =
      .ok (.nat 20) ⟨[.live 10, .live 20, .live 30]⟩ [.read 1] := rfl

/-! ### 3. `#27611`: Alternative Pattern Binders `(inl(a) | inr(a))` & `∃c` Return Avoidance -/

abbrev P2 : PlatformSpec Sig2 := plat2 10 20
abbrev Γ2 : Ctx Sig2 := P2.toCtx

abbrev c₁_2 : BVar Sig2 .cvar := .there (.there (.there .here))
abbrev x₁_2 : BVar Sig2 .var  := .there (.there .here)
abbrev c₂_2 : BVar Sig2 .cvar := .there .here
abbrev x₂_2 : BVar Sig2 .var  := .here

theorem lk_c₁_2 : Γ2.LookupCVar c₁_2 .consumable .unbound :=
  .there_var (.there_cvar (.there_var .here))
theorem lk_x₁_2 : Γ2.LookupVar x₁_2 (.capt (.cvar (.M .epsilon) c₁_2) .cell) :=
  .there_var (.there_cvar .here)
theorem lk_c₂_2 : Γ2.LookupCVar c₂_2 .consumable .unbound := .there_var .here
theorem lk_x₂_2 : Γ2.LookupVar x₂_2 (.capt (.cvar (.M .epsilon) c₂_2) .cell) := .here

abbrev CellSumTy (s : Sig) (ca cb : BVar s .cvar) : Ty .capt s :=
  .capt (.cvar (.M .epsilon) ca ∪ .cvar (.M .epsilon) cb)
    (.sum (.capt (.cvar (.M .epsilon) ca) .cell)
          (.capt (.cvar (.M .epsilon) cb) .cell))

/-- `let s : (Cell^{c₁} + Cell^{c₂})^{c₁, c₂} = inr x₂ in s match { case inl(a) | inr(a) => read(a) }` -/
def altBinderExp : Exp Sig2 :=
  .letin (.inr x₂_2)
    (.caseStructural .here (.alt (.inl (.bind .wild)) (.inr (.bind .wild)))
      (.read .here) (.litNat 0))

theorem alt_binder_widen_typed :
    HasType (.cvar (.M .ro) c₁_2 ∪ .cvar (.M .ro) c₂_2)
      Γ2 altBinderExp (.typ (.pure .nat)) := by
  let U_ro : CaptureSet Sig2 := .cvar (.M .ro) c₁_2 ∪ .cvar (.M .ro) c₂_2
  have huse_ro : Usable Γ2 U_ro :=
    .union (.cvar_live lk_c₁_2 (by decide)) (.cvar_live lk_c₂_2 (by decide))
  have hmk_sum : HasType {} Γ2 (.inr x₂_2) (.typ (CellSumTy Sig2 c₁_2 c₂_2)) :=
    .sub (.inr (.var_exact lk_x₂_2 (Usable.cell_var .epsilon lk_x₂_2 lk_c₂_2 (by decide))))
      .refl (.typ (.capt .union_r .refl)) .empty
  apply HasType.letin_pure hmk_sum huse_ro
  let Γ_s := Γ2.pushVar (CellSumTy Sig2 c₁_2 c₂_2)
  let c₁_s : BVar (Sig2,x) .cvar := .there c₁_2
  let c₂_s : BVar (Sig2,x) .cvar := .there c₂_2
  let U_ro_s : CaptureSet (Sig2,x) := .cvar (.M .ro) c₁_s ∪ .cvar (.M .ro) c₂_s
  have hlk_c₁_s : Γ_s.LookupCVar c₁_s .consumable .unbound := .there_var lk_c₁_2
  have hlk_c₂_s : Γ_s.LookupCVar c₂_s .consumable .unbound := .there_var lk_c₂_2
  have huse_ro_s : Usable Γ_s U_ro_s :=
    .union (.cvar_live hlk_c₁_s (by decide)) (.cvar_live hlk_c₂_s (by decide))
  have hs : HasType {} Γ_s (.var .here) (.typ (CellSumTy _ c₁_s c₂_s)) :=
    .var_exact .here (.var_access .here
      (.union (.cvar_live hlk_c₁_s (by decide)) (.cvar_live hlk_c₂_s (by decide))))
  have hro_sc : Subcapt Γ_s (CaptureSet.cvar (.M .epsilon) c₁_s ∪ .cvar (.M .epsilon) c₂_s).applyRO
      (U_ro_s.rename Rename.id ∪ {}) := .union_l
  have hp₁ : ChecksPat Γ_s Rename.id Γ_s {} (CellSumTy _ c₁_s c₂_s) (.inl (.bind .wild))
      Rename.succ (Γ_s.pushVar (.capt (.cvar (.M .epsilon) c₁_s) .cell)) {}
      (U_ro_s ∪ {}) U_ro_s (fun _ => false) :=
    .inl .refl hro_sc rfl huse_ro_s .bind_wild
  have hp₂ : ChecksPat Γ_s Rename.id Γ_s {} (CellSumTy _ c₁_s c₂_s) (.inr (.bind .wild))
      Rename.succ (Γ_s.pushVar (.capt (.cvar (.M .epsilon) c₂_s) .cell)) {}
      (U_ro_s ∪ {}) U_ro_s (fun _ => false) :=
    .inr .refl hro_sc rfl huse_ro_s .bind_wild
  let T_join : Ty .capt (Sig2,x) :=
    .capt (.cvar (.M .epsilon) c₁_s ∪ .cvar (.M .epsilon) c₂_s) .reader
  have hjoin_a : CtxJoinLe (Γ_s.pushVar (.capt (.cvar (.M .epsilon) c₁_s) .cell))
      (Γ_s.pushVar T_join) :=
    .pushVar (CtxJoinLe.refl Γ_s) (.capt .union_l .cell_reader)
  have hjoin_b : CtxJoinLe (Γ_s.pushVar (.capt (.cvar (.M .epsilon) c₂_s) .cell))
      (Γ_s.pushVar T_join) :=
    .pushVar (CtxJoinLe.refl Γ_s) (.capt .union_r .cell_reader)
  have halt : ChecksPat Γ_s Rename.id Γ_s {} (CellSumTy _ c₁_s c₂_s)
      (.alt (.inl (.bind .wild)) (.inr (.bind .wild)))
      Rename.succ (Γ_s.pushVar T_join) {}
      ((U_ro_s ∪ {}) ∪ U_ro_s ∪ (U_ro_s ∪ {})) (U_ro_s ∪ U_ro_s) (fun _ => false) := by
    have h := ChecksPat.alt_structural rfl hp₁ hp₂ hjoin_a hjoin_b .refl .refl
    have hm : (fun c : BVar (Sig2,x) .cvar => false || false) = (fun _ => false) := rfl
    rw [hm] at h; exact h
  let Γ_out := Γ_s.pushVar T_join
  have huse_ro_out : Usable Γ_out (U_ro_s.rename Rename.succ) :=
    .union (.cvar_live (.there_var hlk_c₁_s) (by decide))
           (.cvar_live (.there_var hlk_c₂_s) (by decide))
  have huse_eps_out : Usable Γ_out ((CaptureSet.cvar (.M .epsilon) c₁_s ∪ .cvar (.M .epsilon) c₂_s).rename Rename.succ) :=
    .union (.cvar_live (.there_var hlk_c₁_s) (by decide))
           (.cvar_live (.there_var hlk_c₂_s) (by decide))
  have hread_join : HasType (U_ro_s.rename Rename.succ ∪ {}) Γ_out (.read .here) (.typ (.pure .nat)) := by
    have hr : HasType (.var (.M .ro) .here) Γ_out (.read .here) (.typ (.pure .nat)) :=
      .read (.var .here (.var_access .here huse_eps_out)) (.var_access .here huse_ro_out)
    refine .sub hr (.trans ?_ .union_l) .refl (.union huse_ro_out .empty)
    exact .access_mono (a := .M .ro) (.var .here)
  have hcase := HasType.caseStructural
    (U_body := U_ro_s) (U_fall := {}) (E := .typ (.pure .nat))
    rfl hs halt (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact huse_ro_s)
    hread_join rfl .empty (.litNat (n := 0))
  refine .sub hcase ?_ .refl huse_ro_s
  exact .union
    (.union
      (.union
        (.union (.union (.union .refl .empty) .refl) (.union .refl .empty))
        .refl)
      (.union .refl .refl))
    .empty

theorem alt_binder_widen_eval :
    eval 10 P2.toStore P2.toSemEnv.toValEnv altBinderExp =
      .ok (.nat 20) ⟨[.live 10, .live 20]⟩ [.read 1] := rfl

/-- `#27611` (`match-return-avoid`): branch allocates a fresh local cell `alloc(7)`
    and returns it at existential result type `∃d. Cell^{d}`, avoiding any dangling
    reference to the branch-local scope! -/
def matchReturnAvoidExp : Exp [] :=
  .letin (.litBool true)
    (.caseStructural .here (.litBool true)
      (.letin (.litNat 7) (.alloc .here))
      (.letin (.litNat 0) (.alloc .here)))

theorem match_return_avoid_exi_typed :
    HasType {} .empty matchReturnAvoidExp
      (.exi (.capt (.cvar (.M .epsilon) .here) .cell)) := by
  apply HasType.letin_pure (.litBool (b := true)) .empty
  let Γ_b := Ctx.empty.pushVar (.pure .bool)
  have hb : HasType {} Γ_b (.var .here) (.typ (.pure .bool)) :=
    .var_exact .here (.var_access .here .empty)
  have hpat : ChecksPat Γ_b Rename.id Γ_b {} (.pure .bool) (.litBool true)
      Rename.id Γ_b {} {} {} (fun _ => false) :=
    .litBool .empty rfl .empty
  have halloc7 : HasType {} Γ_b (.letin (.litNat 7) (.alloc .here))
      (.exi (.capt (.cvar (.M .epsilon) .here) .cell)) := by
    apply HasType.letin_pure (.litNat (n := 7)) .empty
    exact .alloc (.var_exact .here (.var_access .here .empty))
  have halloc0 : HasType {} Γ_b (.letin (.litNat 0) (.alloc .here))
      (.exi (.capt (.cvar (.M .epsilon) .here) .cell)) := by
    apply HasType.letin_pure (.litNat (n := 0)) .empty
    exact .alloc (.var_exact .here (.var_access .here .empty))
  have hcase := HasType.caseStructural
    (U_body := {}) (U_fall := {})
    (E := .exi (.capt (.cvar (.M .epsilon) .here) .cell))
    rfl hb hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact .empty)
    (.sub halloc7 .empty .refl (.union .empty .empty))
    rfl .empty halloc0
  exact .sub hcase (.union (.union (.union .empty .empty) .empty) .empty) .refl .empty

theorem match_return_avoid_exi_eval :
    eval 10 Store.empty .empty matchReturnAvoidExp =
      .ok (.loc 0) ⟨[.live 7]⟩ [.alloc 0] := rfl

end Patterns.Examples.CaptureBugs
