import Patterns.Examples.Common

/-!
# Boxed Generic Storage vs. Unboxed Case Classes (`#27643` and `Storage.scala`)

Mechanizes the storage and pattern-unboxing discipline of Scala 3 post-`PostTyper`
(`#27643`, `Setup.boxDeeply`, and `probes/Storage.scala`):
1. **Boxed generic tuple `((□Cell^{c₁})^∅ × (□Cell^{c₂})^∅)^∅`**:
   - Outer capture set is `{}`; matching `(_, _) => 42` charges `{}` (`boxedPair_neither_typed`).
   - Matching `(open a, _) => read(a)` charges only `{c₁}`, leaving `c₂` untouched (`boxedPair_first_typed`).
   - **Liveness independence after `.drop`**: after constructing the boxed pair, `drop(x₁)`
     consumes `c₁` (marking cell `0` `.dead` and demoting `c₁` to `.consumed`), yet
     matching `(_, open b) => read(b)` on the boxed pair typechecks and evaluates on
     the concrete heap to `.ok (.nat 20)` (`boxedPair_survives_dropped_sibling_typed`,
     `boxedPair_survives_dropped_sibling_eval`).
   - Matching `(open a, open b) => read(a)` charges both `c₁` and `c₂` (`boxedPair_both_typed`).
   - Polymorphic projection `passThrough[X]` instantiated at `X := □(Cell^{c₁})` projects
     the boxed element with `{}` effect (`passThrough_poly_typed`).
2. **Direct monomorphic case class `(Cell^{c₁} × Cell^{c₂})^{c₁, c₂}` (`Raw`)** and
   **mixed generic case class `(Cell^{c₁} × (□Cell^{c₂})^∅)^{c₁}` (`Node[□Cell^{c₂}]`)**.
-/

namespace Patterns.Examples.Storage

abbrev P2 : PlatformSpec Sig2 := plat2 10 20
abbrev Γ2 : Ctx Sig2 := P2.toCtx

abbrev c₁ : BVar Sig2 .cvar := .there (.there (.there .here))
abbrev x₁ : BVar Sig2 .var  := .there (.there .here)
abbrev c₂ : BVar Sig2 .cvar := .there .here
abbrev x₂ : BVar Sig2 .var  := .here

theorem lk_c₁ : Γ2.LookupCVar c₁ .consumable .unbound :=
  .there_var (.there_cvar (.there_var .here))
theorem lk_x₁ : Γ2.LookupVar x₁ (.capt (.cvar (.M .epsilon) c₁) .cell) :=
  .there_var (.there_cvar .here)
theorem lk_c₂ : Γ2.LookupCVar c₂ .consumable .unbound :=
  .there_var .here
theorem lk_x₂ : Γ2.LookupVar x₂ (.capt (.cvar (.M .epsilon) c₂) .cell) :=
  .here

theorem use_x₁ (m : Mutability) : Usable Γ2 (.var (.M m) x₁) :=
  Usable.cell_var m lk_x₁ lk_c₁ (by decide)

theorem use_x₂ (m : Mutability) : Usable Γ2 (.var (.M m) x₂) :=
  Usable.cell_var m lk_x₂ lk_c₂ (by decide)

/-- Generic boxed pair type `((□Cell^{c_a})^∅ × (□Cell^{c_b})^∅)^∅`. -/
abbrev BoxedPairTy (s : Sig) (c_a c_b : BVar s .cvar) : Ty .capt s :=
  .pure (.prod (.pure (.box (.capt (.cvar (.M .epsilon) c_a) .cell)))
               (.pure (.box (.capt (.cvar (.M .epsilon) c_b) .cell))))

/-- `let b₁ = box x₁ in let b₂ = box x₂ in (b₁, b₂)` -/
def mkBoxedPairExp : Exp Sig2 :=
  .letin (.box x₁)
    (.letin (.box (.there x₂))
      (.pair (.there .here) .here))

theorem mkBoxedPair_typed :
    HasType {} Γ2 mkBoxedPairExp (.typ (BoxedPairTy Sig2 c₁ c₂)) := by
  apply HasType.letin_pure (.box (.var_exact lk_x₁ (use_x₁ .epsilon))) .empty
  let Γ_b1 := Γ2.pushVar (.pure (.box (.capt (.cvar (.M .epsilon) c₁) .cell)))
  have hlk_x₂' : Γ_b1.LookupVar (.there x₂) (.capt (.cvar (.M .epsilon) (.there c₂)) .cell) :=
    .there_var lk_x₂
  have huse_x₂' : Usable Γ_b1 (.var (.M .epsilon) (.there x₂)) :=
    Usable.cell_var .epsilon hlk_x₂' (.there_var lk_c₂) (by decide)
  apply HasType.letin_pure (.box (.var_exact hlk_x₂' huse_x₂')) .empty
  let Γ_b2 := Γ_b1.pushVar (.pure (.box (.capt (.cvar (.M .epsilon) (.there c₂)) .cell)))
  have hb₁ : HasType {} Γ_b2 (.var (.there .here))
      (.typ (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there c₁))) .cell)))) :=
    .var_pure (.there_var .here) rfl (.var_access (.there_var .here) .empty)
  have hb₂ : HasType {} Γ_b2 (.var .here)
      (.typ (.pure (.box (.capt (.cvar (.M .epsilon) (.there (.there c₂))) .cell)))) :=
    .var_pure .here rfl (.var_access .here .empty)
  exact .sub (.pair hb₁ hb₂) .refl (.typ (.capt Subcapt.idem .refl)) .empty

/-! ### 1. Wildcard Match `(_, _) => 42` Charges `{}` -/

def boxedPairNeitherExp : Exp Sig2 :=
  .letin mkBoxedPairExp
    (.caseStructural .here (.pair .wild .wild) (.litNat 42) (.litNat 0))

theorem boxedPair_neither_typed :
    HasType {} Γ2 boxedPairNeitherExp (.typ (.pure .nat)) := by
  apply HasType.letin_pure mkBoxedPair_typed .empty
  let Γ_p := Γ2.pushVar (BoxedPairTy Sig2 c₁ c₂)
  have hp : HasType {} Γ_p (.var .here) (.typ (BoxedPairTy _ (.there c₁) (.there c₂))) :=
    .var_exact .here (.var_access .here .empty)
  have hpat : ChecksPat Γ_p Rename.id Γ_p {} (BoxedPairTy _ (.there c₁) (.there c₂))
      (.pair .wild .wild) Rename.id Γ_p {} ({} ∪ {} ∪ {}) {} (fun _ => false) := by
    have h := ChecksPat.pair_pure (Γ₀ := Γ_p) (w₁ := Rename.id) (Δ₁ := Γ_p)
      (T₁ := .pure (.box (.capt (.cvar (.M .epsilon) (.there c₁)) .cell)))
      (T₂ := .pure (.box (.capt (.cvar (.M .epsilon) (.there c₂)) .cell)))
      .wild .wild rfl rfl rfl
    rw [Rename.id_comp] at h
    exact h
  have hcase := HasType.caseStructural (U_body := {}) (U_fall := {}) (E := .typ (.pure .nat))
    rfl hp hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact .empty)
    (.sub (.litNat (n := 42)) .empty .refl (.union .empty .empty))
    rfl .empty (.litNat (n := 0))
  exact .sub hcase
    (.union (.union (.union (.union (.union .empty .empty) .empty) .empty) .empty) .empty)
    .refl .empty

/-! ### 2. Selective Unboxing `(open a, _) => read(a)` Charges Only `{c₁}` -/

def boxedPairFirstExp : Exp Sig2 :=
  .letin mkBoxedPairExp
    (.caseStructural .here (.pair (.unbox (.bind .wild)) .wild)
      (.read .here) (.litNat 0))

theorem boxedPair_first_typed :
    HasType (.cvar (.M .epsilon) c₁) Γ2 boxedPairFirstExp (.typ (.pure .nat)) := by
  have huse_c₁ : Usable Γ2 (.cvar (.M .epsilon) c₁) := .cvar_live lk_c₁ (by decide)
  apply HasType.letin_pure mkBoxedPair_typed huse_c₁
  let Γ_p := Γ2.pushVar (BoxedPairTy Sig2 c₁ c₂)
  let c₁_p : BVar (Sig2,x) .cvar := .there c₁
  have hlk_c₁_p : Γ_p.LookupCVar c₁_p .consumable .unbound := .there_var lk_c₁
  have huse_c₁_p : Usable Γ_p (.cvar (.M .epsilon) c₁_p) := .cvar_live hlk_c₁_p (by decide)
  have hp : HasType {} Γ_p (.var .here) (.typ (BoxedPairTy _ c₁_p (.there c₂))) :=
    .var_exact .here (.var_access .here .empty)
  have hunbox₁ := ChecksPat.unbox_bind_wild (Γ₀ := Γ_p) (w₁ := Rename.id) (Δ₁ := Γ_p)
    (T_inner := .capt (.cvar (.M .epsilon) c₁_p) .cell)
    (U_open := .cvar (.M .epsilon) c₁_p) rfl huse_c₁_p .refl
  have hpat : ChecksPat Γ_p Rename.id Γ_p {} (BoxedPairTy _ c₁_p (.there c₂))
      (.pair (.unbox (.bind .wild)) .wild)
      Rename.succ
      (Γ_p.pushVar (.capt (.cvar (.M .epsilon) c₁_p) .cell))
      {}
      ({} ∪ (.cvar (.M .epsilon) c₁_p ∪ {}) ∪ {})
      {}
      (fun _ => false) := by
    have h := ChecksPat.pair_pure
      (T₂ := .pure (.box (.capt (.cvar (.M .epsilon) (.there c₂)) .cell)))
      hunbox₁ .wild rfl rfl rfl
    rw [Rename.comp_id] at h
    exact h
  have hcase := HasType.caseStructural
    (U_body := .cvar (.M .epsilon) c₁_p) (U_fall := {}) (E := .typ (.pure .nat))
    rfl hp hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact huse_c₁_p)
    (HasType.read_here_cell hlk_c₁_p (by decide))
    rfl .empty (.litNat (n := 0))
  refine .sub hcase ?_ .refl huse_c₁_p
  exact .union
    (.union (.union (.union (.union .empty (.union .refl .empty)) .empty) .refl) .empty)
    .empty

/-! ### 3. Dropping `x₁` After Constructing Boxed Pair Still Permits `(_, open b) => read(b)` -/

/-- `let p = mkBoxedPair in let _ = drop x₁ in p match { case (_, open b) => read(b) }` -/
def boxedPairAfterDropExp : Exp Sig2 :=
  .letin mkBoxedPairExp
    (.letin (.drop (.there x₁))
      (.caseStructural (.there .here) (.pair .wild (.unbox (.bind .wild)))
        (.read .here) (.litNat 0)))

theorem boxedPair_survives_dropped_sibling_typed :
    HasType (.var (.M .epsilon) x₁ ∪ .cvar (.M .epsilon) c₁ ∪ .cvar .drop c₁ ∪
             .cvar (.M .epsilon) c₂)
      Γ2 boxedPairAfterDropExp (.typ (.pure .nat)) := by
  let U_d : CaptureSet Sig2 :=
    .var (.M .epsilon) x₁ ∪ .cvar (.M .epsilon) c₁ ∪ .cvar .drop c₁
  have huse_tot : Usable Γ2 (U_d ∪ .cvar (.M .epsilon) c₂) :=
    .union
      (.union (.union (use_x₁ .epsilon) (.cvar_live lk_c₁ (by decide)))
        (.cvar_unbound lk_c₁ (by decide) (fun _ => rfl)))
      (.cvar_live lk_c₂ (by decide))
  apply HasType.letin_pure mkBoxedPair_typed huse_tot
  let Γ_p := Γ2.pushVar (BoxedPairTy Sig2 c₁ c₂)
  let c₁_p : BVar (Sig2,x) .cvar := .there c₁
  let x₁_p : BVar (Sig2,x) .var  := .there x₁
  let c₂_p : BVar (Sig2,x) .cvar := .there c₂
  have hlk_c₁_p : Γ_p.LookupCVar c₁_p .consumable .unbound := .there_var lk_c₁
  have hlk_x₁_p : Γ_p.LookupVar x₁_p (.capt (.cvar (.M .epsilon) c₁_p) .cell) := .there_var lk_x₁
  have hlk_c₂_p : Γ_p.LookupCVar c₂_p .consumable .unbound := .there_var lk_c₂
  have hdrop : HasType (.var (.M .epsilon) x₁_p ∪ .cvar (.M .epsilon) c₁_p ∪ .cvar .drop c₁_p)
      Γ_p (.drop x₁_p) (.typ (.pure .unit)) :=
    .drop hlk_x₁_p (.cvar hlk_c₁_p)
      (.union (.union (Usable.cell_var .epsilon hlk_x₁_p hlk_c₁_p (by decide))
                      (.cvar_live hlk_c₁_p (by decide)))
              (.cvar_unbound hlk_c₁_p (by decide) (fun _ => rfl)))
  let mask_c₁ : BVar (Sig2,x) .cvar → Bool := fun c => decide (c = c₁_p)
  have hseq : SeqComp Γ_p
      (.var (.M .epsilon) x₁_p ∪ .cvar (.M .epsilon) c₁_p ∪ .cvar .drop c₁_p)
      mask_c₁ (.cvar (.M .epsilon) c₂_p) := by
    refine ⟨.union (.union .var_access .cvar_access) (.cvar_drop hlk_c₁_p (by decide)), ?_⟩
    intro c hc
    have hceq : c = c₁_p := of_decide_eq_true hc
    subst hceq
    exact .roots hlk_c₁_p hlk_c₂_p rfl rfl (by decide)
  have hlk_c₂_dem : (Γ_p.demoteMask mask_c₁).LookupCVar c₂_p .consumable .unbound :=
    Ctx.LookupCVar.demoteMask_unmasked hlk_c₂_p mask_c₁ (by decide)
  have huse_c₂_dem : Usable (Γ_p.demoteMask mask_c₁) (.cvar (.M .epsilon) c₂_p) :=
    .cvar_live hlk_c₂_dem (by decide)
  refine HasType.letin hdrop hseq huse_c₂_dem ?_
  let Γ_u := (Γ_p.demoteMask mask_c₁).pushVar (.pure .unit)
  let c₁_u : BVar ((Sig2,x),x) .cvar := .there c₁_p
  let c₂_u : BVar ((Sig2,x),x) .cvar := .there c₂_p
  have hlk_c₂_u : Γ_u.LookupCVar c₂_u .consumable .unbound := .there_var hlk_c₂_dem
  have huse_c₂_u : Usable Γ_u (.cvar (.M .epsilon) c₂_u) := .cvar_live hlk_c₂_u (by decide)
  have hlk_p_u : Γ_u.LookupVar (.there .here) (BoxedPairTy _ c₁_u c₂_u) :=
    .there_var (Ctx.LookupVar.demoteMask .here mask_c₁)
  have hp_u : HasType {} Γ_u (.var (.there .here)) (.typ (BoxedPairTy _ c₁_u c₂_u)) :=
    .var_exact hlk_p_u (.var_access hlk_p_u .empty)
  have hunbox₂ : ChecksPat Γ_u (Rename.id.comp Rename.id) Γ_u {}
      ((Ty.pure (.box (.capt (.cvar (.M .epsilon) c₂_u) .cell))).rename Rename.id)
      (.unbox (.bind .wild))
      Rename.succ
      (Γ_u.pushVar (.capt (.cvar (.M .epsilon) c₂_u) .cell))
      {}
      (.cvar (.M .epsilon) c₂_u ∪ {}) (.cvar (.M .epsilon) c₂_u ∪ {}) (fun _ => false) :=
    ChecksPat.unbox_bind_wild rfl huse_c₂_u .refl
  have hpat : ChecksPat Γ_u Rename.id Γ_u {} (BoxedPairTy _ c₁_u c₂_u)
      (.pair .wild (.unbox (.bind .wild)))
      Rename.succ
      (Γ_u.pushVar (.capt (.cvar (.M .epsilon) c₂_u) .cell))
      {}
      ({} ∪ {} ∪ (.cvar (.M .epsilon) c₂_u ∪ {}))
      {}
      (fun _ => false) := by
    have h := ChecksPat.pair_pure
      (T₁ := .pure (.box (.capt (.cvar (.M .epsilon) c₁_u) .cell)))
      .wild hunbox₂ rfl rfl rfl
    rw [Rename.id_comp] at h
    exact h
  have hcase := HasType.caseStructural
    (U_body := .cvar (.M .epsilon) c₂_u) (U_fall := {}) (E := .typ (.pure .nat))
    rfl hp_u hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact huse_c₂_u)
    (HasType.read_here_cell hlk_c₂_u (by decide))
    rfl .empty (.litNat (n := 0))
  refine .sub hcase ?_ .refl huse_c₂_u
  exact .union
    (.union (.union (.union (.union .empty .empty) (.union .refl .empty)) .refl) .empty)
    .empty

/-- Concrete store verification: `boxedPairAfterDropExp` drops cell `0` (marking it `.dead`)
    and then unboxes and reads cell `1` (`20`), emitting `[.drop 0, .read 1]`. -/
theorem boxedPair_survives_dropped_sibling_eval :
    eval 10 P2.toStore P2.toSemEnv.toValEnv boxedPairAfterDropExp =
      .ok (.nat 20) ⟨[.dead, .live 20]⟩ [.drop 0, .read 1] := rfl

/-! ### 4. Unboxing Both Binders `(open a, open b) => read(a)` Charges `{c₁, c₂}` -/

def boxedPairBothExp : Exp Sig2 :=
  .letin mkBoxedPairExp
    (.caseStructural .here (.pair (.unbox (.bind .wild)) (.unbox (.bind .wild)))
      (.read (.there .here)) (.litNat 0))

theorem boxedPair_both_typed :
    HasType (.cvar (.M .epsilon) c₁ ∪ .cvar (.M .epsilon) c₂)
      Γ2 boxedPairBothExp (.typ (.pure .nat)) := by
  have huse₁₂ : Usable Γ2 (.cvar (.M .epsilon) c₁ ∪ .cvar (.M .epsilon) c₂) :=
    .union (.cvar_live lk_c₁ (by decide)) (.cvar_live lk_c₂ (by decide))
  apply HasType.letin_pure mkBoxedPair_typed huse₁₂
  let Γ_p := Γ2.pushVar (BoxedPairTy Sig2 c₁ c₂)
  let c₁_p : BVar (Sig2,x) .cvar := .there c₁
  let c₂_p : BVar (Sig2,x) .cvar := .there c₂
  have hlk_c₁_p : Γ_p.LookupCVar c₁_p .consumable .unbound := .there_var lk_c₁
  have hlk_c₂_p : Γ_p.LookupCVar c₂_p .consumable .unbound := .there_var lk_c₂
  have huse₁_p : Usable Γ_p (.cvar (.M .epsilon) c₁_p) := .cvar_live hlk_c₁_p (by decide)
  have huse₂_p : Usable Γ_p (.cvar (.M .epsilon) c₂_p) := .cvar_live hlk_c₂_p (by decide)
  have hp : HasType {} Γ_p (.var .here) (.typ (BoxedPairTy _ c₁_p c₂_p)) :=
    .var_exact .here (.var_access .here .empty)
  let Δ_a := Γ_p.pushVar (.capt (.cvar (.M .epsilon) c₁_p) .cell)
  let Δ_ab := Δ_a.pushVar (.capt (.cvar (.M .epsilon) (.there c₂_p)) .cell)
  have hunbox₁ := ChecksPat.unbox_bind_wild (Γ₀ := Γ_p) (w₁ := Rename.id) (Δ₁ := Γ_p)
    (T_inner := .capt (.cvar (.M .epsilon) c₁_p) .cell)
    (U_open := .cvar (.M .epsilon) c₁_p) rfl huse₁_p .refl
  have hunbox₂ : ChecksPat Γ_p (Rename.id.comp Rename.succ) Δ_a {}
      ((Ty.pure (.box (.capt (.cvar (.M .epsilon) c₂_p) .cell))).rename Rename.succ)
      (.unbox (.bind .wild)) Rename.succ Δ_ab {}
      (.cvar (.M .epsilon) c₂_p ∪ {}) (.cvar (.M .epsilon) c₂_p ∪ {}) (fun _ => false) :=
    ChecksPat.unbox_bind_wild rfl huse₂_p .refl
  have hpat := ChecksPat.pair_pure hunbox₁ hunbox₂ rfl rfl rfl
  have hlk_c₁_ab : Δ_ab.LookupCVar (.there (.there c₁_p)) .consumable .unbound :=
    .there_var (.there_var hlk_c₁_p)
  have hlk_a_ab : Δ_ab.LookupVar (.there .here)
      (.capt (.cvar (.M .epsilon) (.there (.there c₁_p))) .cell) :=
    .there_var .here
  have hread_a : HasType
      (((CaptureSet.cvar (.M .epsilon) c₁_p).rename (Rename.succ.comp Rename.succ)) ∪ {})
      Δ_ab (.read (.there .here)) (.typ (.pure .nat)) := by
    have hr := HasType.read_cell hlk_a_ab
      (Usable.cell_var .epsilon hlk_a_ab hlk_c₁_ab (by decide))
      (Usable.cell_var .ro hlk_a_ab hlk_c₁_ab (by decide))
    refine .sub hr (.trans ?_ .union_l) .refl
      (.union (.cvar_live hlk_c₁_ab (by decide)) .empty)
    exact .trans (.access_mono (a := .M .ro) (.var hlk_a_ab))
      (.access (C := .cvar (.M .epsilon) (.there (.there c₁_p))) (.M .ro_eps))
  have hcase := HasType.caseStructural
    (U_body := .cvar (.M .epsilon) c₁_p) (U_fall := {}) (E := .typ (.pure .nat))
    rfl hp hpat (SeqComp.of_accessOnly rfl)
    (by simp only [Ctx.demoteMask_false]; exact huse₁_p)
    hread_a rfl .empty (.litNat (n := 0))
  refine .sub hcase ?_ .refl (.union huse₁_p huse₂_p)
  exact .union
    (.union
      (.union (.union (.union .empty (.union .union_l .empty)) (.union .union_r .empty)) .union_l)
      .empty)
    .empty

/-! ### 5. Polymorphic Projection `passThrough[X]` Instantiated at `X := □(Cell^{c₁})` -/

/-- `ΛX<:Top. λp : (X^∅ × Top^∅)^∅. p match { case (a, _) => Some(a); case _ => None }` -/
def passThroughPolyExp : Exp [] :=
  .tabs (.abs
    (.caseStructural .here (.pair (.bind .wild) .wild)
      (.inr .here)
      (.letin .unit (.inl .here))))

theorem passThrough_poly_typed :
    HasType {} .empty passThroughPolyExp
      (.typ (.pure (.poly .top
        (.typ (.pure (.arrow
          (.pure (.prod (.pure (.tvar .here)) (.pure .top)))
          (.typ (.pure (.sum (.pure .unit) (.pure (.tvar (.there .here)))))))))))) := by
  refine .tabs (keep := fun c => (nomatch c)) rfl .empty (fun c => (nomatch c)) ?_
  refine .abs (keep := fun c => (nomatch c)) rfl .empty (fun c => (nomatch c)) ?_
  let Γ_xp : Ctx (([],X),x) :=
    (Ctx.empty.pushTVar .top).pushVar (.pure (.prod (.pure (.tvar .here)) (.pure .top)))
  have hp : HasType {} Γ_xp (.var .here)
      (.typ (.pure (.prod (.pure (.tvar (.there .here))) (.pure .top)))) :=
    .var_exact .here (.var_access .here .empty)
  have hpat : ChecksPat Γ_xp Rename.id Γ_xp {}
      (.pure (.prod (.pure (.tvar (.there .here))) (.pure .top)))
      (.pair (.bind .wild) .wild)
      Rename.succ
      (Γ_xp.pushVar (.pure (.tvar (.there .here))))
      {} ({} ∪ {} ∪ {}) {} (fun _ => false) := by
    have h := ChecksPat.pair_pure (Γ₀ := Γ_xp) (w₁ := Rename.id) (Δ₁ := Γ_xp)
      (T₁ := .pure (.tvar (.there .here))) (T₂ := .pure .top)
      .bind_wild .wild rfl rfl rfl
    rw [Rename.comp_id] at h
    exact h
  let Γ_out := Γ_xp.pushVar (.pure (.tvar (.there .here)))
  have ha : HasType (({} : CaptureSet _).rename Rename.succ ∪ {}) Γ_out (.inr .here)
      (.typ (.pure (.sum (.pure .unit) (.pure (.tvar (.there (.there .here))))))) :=
    .sub (.inr (.var_exact .here (.var_access .here .empty))) .empty .refl (.union .empty .empty)
  have hnone : HasType {} Γ_xp (.letin .unit (.inl .here))
      (.typ (.pure (.sum (.pure .unit) (.pure (.tvar (.there .here)))))) := by
    apply HasType.letin_pure .unit .empty
    exact .sub (.inl (.var_exact .here (.var_access .here .empty))) .empty .refl .empty
  have hcase := HasType.caseStructural
    (U_body := {}) (U_fall := {})
    (E := .typ (.pure (.sum (.pure .unit) (.pure (.tvar (.there .here))))))
    rfl hp hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact .empty)
    ha rfl .empty hnone
  exact .sub hcase
    (.union (.union (.union (.union (.union .empty .empty) .empty) .empty) .empty) .empty)
    .refl (.union .empty (.var_access .here .empty))

/-! ### 6. Direct Monomorphic Case Class `Raw` vs. Mixed Generic Case Class `Node[□Cell^{c₂}]` -/

/-- Direct unboxed case class `(Cell^{c₁} × Cell^{c₂})^{c₁, c₂}` -/
def RawPairTy : Ty .capt Sig2 :=
  .capt (.cvar (.M .epsilon) c₁ ∪ .cvar (.M .epsilon) c₂)
    (.prod (.capt (.cvar (.M .epsilon) c₁) .cell)
           (.capt (.cvar (.M .epsilon) c₂) .cell))

theorem mkRawPair_typed :
    HasType {} Γ2 (.pair x₁ x₂) (.typ RawPairTy) :=
  .pair (.var_exact lk_x₁ (use_x₁ .epsilon)) (.var_exact lk_x₂ (use_x₂ .epsilon))

/-- Mixed generic case class `(Cell^{c₁} × (□Cell^{c₂})^∅)^{c₁}` -/
abbrev MixedNodeTy (s : Sig) (c_a c_b : BVar s .cvar) : Ty .capt s :=
  .capt (.cvar (.M .epsilon) c_a)
    (.prod (.capt (.cvar (.M .epsilon) c_a) .cell)
           (.pure (.box (.capt (.cvar (.M .epsilon) c_b) .cell))))

def mkMixedNodeAfterDropExp : Exp Sig2 :=
  .letin (.box x₂)
    (.letin (.pair (.there x₁) .here)
      (.letin (.drop (.there (.there x₂)))
        (.caseStructural (.there .here) (.pair (.bind .wild) .wild)
          (.read .here) (.litNat 0))))

theorem mixedNode_survives_dropped_boxed_field_typed :
    HasType (.var (.M .epsilon) x₂ ∪ .cvar (.M .epsilon) c₂ ∪ .cvar .drop c₂ ∪
             .cvar (.M .epsilon) c₁)
      Γ2 mkMixedNodeAfterDropExp (.typ (.pure .nat)) := by
  let U_tot : CaptureSet Sig2 :=
    .var (.M .epsilon) x₂ ∪ .cvar (.M .epsilon) c₂ ∪ .cvar .drop c₂ ∪ .cvar (.M .epsilon) c₁
  have huse_tot : Usable Γ2 U_tot :=
    .union
      (.union (.union (use_x₂ .epsilon) (.cvar_live lk_c₂ (by decide)))
              (.cvar_unbound lk_c₂ (by decide) (fun _ => rfl)))
      (.cvar_live lk_c₁ (by decide))
  apply HasType.letin_pure (.box (.var_exact lk_x₂ (use_x₂ .epsilon))) huse_tot
  let Γ_b := Γ2.pushVar (.pure (.box (.capt (.cvar (.M .epsilon) c₂) .cell)))
  have hlk_c₁_b : Γ_b.LookupCVar (.there c₁) .consumable .unbound := .there_var lk_c₁
  have hlk_x₁_b : Γ_b.LookupVar (.there x₁) (.capt (.cvar (.M .epsilon) (.there c₁)) .cell) :=
    .there_var lk_x₁
  have hmk_node : HasType {} Γ_b (.pair (.there x₁) .here)
      (.typ (MixedNodeTy _ (.there c₁) (.there c₂))) := by
    have hx₁_b := HasType.var_exact hlk_x₁_b
      (Usable.cell_var .epsilon hlk_x₁_b hlk_c₁_b (by decide))
    have hb_b : HasType {} Γ_b (.var .here)
        (.typ (.pure (.box (.capt (.cvar (.M .epsilon) (.there c₂)) .cell)))) :=
      .var_pure .here rfl (.var_access .here .empty)
    exact .sub (.pair hx₁_b hb_b) .refl (.typ (.capt Subcapt.union_empty_r .refl)) .empty
  have huse_tot_b : Usable Γ_b (U_tot.rename Rename.succ) :=
    .union
      (.union (.union (Usable.cell_var .epsilon (.there_var lk_x₂) (.there_var lk_c₂) (by decide))
                      (.cvar_live (.there_var lk_c₂) (by decide)))
              (.cvar_unbound (.there_var lk_c₂) (by decide) (fun _ => rfl)))
      (.cvar_live hlk_c₁_b (by decide))
  apply HasType.letin_pure hmk_node huse_tot_b
  let Γ_n := Γ_b.pushVar (MixedNodeTy _ (.there c₁) (.there c₂))
  let c₁_n : BVar ((Sig2,x),x) .cvar := .there (.there c₁)
  let c₂_n : BVar ((Sig2,x),x) .cvar := .there (.there c₂)
  let x₂_n : BVar ((Sig2,x),x) .var  := .there (.there x₂)
  have hlk_c₁_n : Γ_n.LookupCVar c₁_n .consumable .unbound := .there_var hlk_c₁_b
  have hlk_c₂_n : Γ_n.LookupCVar c₂_n .consumable .unbound := .there_var (.there_var lk_c₂)
  have hlk_x₂_n : Γ_n.LookupVar x₂_n (.capt (.cvar (.M .epsilon) c₂_n) .cell) :=
    .there_var (.there_var lk_x₂)
  have hdrop₂ : HasType (.var (.M .epsilon) x₂_n ∪ .cvar (.M .epsilon) c₂_n ∪ .cvar .drop c₂_n)
      Γ_n (.drop x₂_n) (.typ (.pure .unit)) :=
    .drop hlk_x₂_n (.cvar hlk_c₂_n)
      (.union (.union (Usable.cell_var .epsilon hlk_x₂_n hlk_c₂_n (by decide))
                      (.cvar_live hlk_c₂_n (by decide)))
              (.cvar_unbound hlk_c₂_n (by decide) (fun _ => rfl)))
  let mask_c₂ : BVar ((Sig2,x),x) .cvar → Bool := fun c => decide (c = c₂_n)
  have hseq : SeqComp Γ_n
      (.var (.M .epsilon) x₂_n ∪ .cvar (.M .epsilon) c₂_n ∪ .cvar .drop c₂_n)
      mask_c₂ (.cvar (.M .epsilon) c₁_n) := by
    refine ⟨.union (.union .var_access .cvar_access) (.cvar_drop hlk_c₂_n (by decide)), ?_⟩
    intro c hc
    have hceq : c = c₂_n := of_decide_eq_true hc
    subst hceq
    exact .roots hlk_c₂_n hlk_c₁_n rfl rfl (by decide)
  have hlk_c₁_dem : (Γ_n.demoteMask mask_c₂).LookupCVar c₁_n .consumable .unbound :=
    Ctx.LookupCVar.demoteMask_unmasked hlk_c₁_n mask_c₂ (by decide)
  refine HasType.letin hdrop₂ hseq (.cvar_live hlk_c₁_dem (by decide)) ?_
  let Γ_u := (Γ_n.demoteMask mask_c₂).pushVar (.pure .unit)
  let c₁_u : BVar (((Sig2,x),x),x) .cvar := .there c₁_n
  let c₂_u : BVar (((Sig2,x),x),x) .cvar := .there c₂_n
  have hlk_c₁_u : Γ_u.LookupCVar c₁_u .consumable .unbound := .there_var hlk_c₁_dem
  have huse_c₁_u : Usable Γ_u (.cvar (.M .epsilon) c₁_u) := .cvar_live hlk_c₁_u (by decide)
  have huse_c₁_ro : Usable Γ_u (.cvar (.M .ro) c₁_u) := .cvar_live hlk_c₁_u (by decide)
  have hlk_node_u : Γ_u.LookupVar (.there .here) (MixedNodeTy _ c₁_u c₂_u) :=
    .there_var (Ctx.LookupVar.demoteMask .here mask_c₂)
  have hnode_u : HasType {} Γ_u (.var (.there .here)) (.typ (MixedNodeTy _ c₁_u c₂_u)) :=
    .var_exact hlk_node_u (.var_access hlk_node_u huse_c₁_u)
  have hpat : ChecksPat Γ_u Rename.id Γ_u {} (MixedNodeTy _ c₁_u c₂_u)
      (.pair (.bind .wild) .wild)
      Rename.succ
      (Γ_u.pushVar (.capt (.cvar (.M .epsilon) c₁_u) .cell))
      {}
      (.cvar (.M .ro) c₁_u ∪ {} ∪ {})
      (.cvar (.M .ro) c₁_u)
      (fun _ => false) := by
    have h := ChecksPat.pair_structural (.cvar (.M .epsilon) c₁_u) (.cvar (.M .ro) c₁_u)
      (Γ₀ := Γ_u) (w₁ := Rename.id) (Δ₁ := Γ_u)
      (T₁ := .capt (.cvar (.M .epsilon) c₁_u) .cell)
      (T₂ := .pure (.box (.capt (.cvar (.M .epsilon) c₂_u) .cell)))
      .bind_wild .wild rfl rfl .union_l rfl huse_c₁_ro rfl
    rw [Rename.comp_id] at h
    exact h
  have hcase := HasType.caseStructural
    (U_body := .cvar (.M .epsilon) c₁_u) (U_fall := {}) (E := .typ (.pure .nat))
    rfl hnode_u hpat (SeqComp.of_accessOnly rfl)
    (by rw [Ctx.demoteMask_false]; exact huse_c₁_u)
    (HasType.read_here_cell hlk_c₁_u (by decide))
    rfl .empty (.litNat (n := 0))
  have hro_le_eps : Subcapt Γ_u (.cvar (.M .ro) c₁_u) (.cvar (.M .epsilon) c₁_u) :=
    .access (C := .cvar (.M .epsilon) c₁_u) (.M .ro_eps)
  refine .sub hcase ?_ .refl huse_c₁_u
  exact .union
    (.union (.union (.union (.union hro_le_eps .empty) .empty) .refl) hro_le_eps)
    .empty

theorem mixedNode_survives_dropped_boxed_field_eval :
    eval 10 P2.toStore P2.toSemEnv.toValEnv mkMixedNodeAfterDropExp =
      .ok (.nat 10) ⟨[.live 10, .dead]⟩ [.drop 1, .read 0] := rfl

end Patterns.Examples.Storage
