import Patterns.Denotation.Props

/-!
# Semantic Soundness of Auxiliary Judgments

Proves semantic soundness of:
- `Subcapt`, `Subbound`, `HasKind`
- `ConsumableCap`, `ExclusiveCap`, `DisjointCap`
- `SepCheck` (universal non-interference across `.ro` and disjoint roots)
- `DropCover` and `SeqComp` (liveness preservation across sequential composition)
- `TagRefine`, `Subtyp`, and `CtxJoinLe`
- Context demotion and binder extension/popping lemmas for `EnvDenot` and `SepRootsInDom`
-/

namespace Patterns

/-! ### Typed Renaming, Pure Shape, and Existential Monotonicity Helpers -/

theorem Ty.shape_denot_rename {s₁ s₂ : Sig} (S : Ty .shape s₁)
    {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hsub : SemEnv.SubEnv f γ₁ γ₂) (A : CapAuth) (v : Val) :
    (S.rename f).denot γ₂ A v ↔ S.denot γ₁ A v :=
  Ty.denot_rename (sort := .shape) S hsub A v

theorem Ty.capt_denot_rename {s₁ s₂ : Sig} (T : Ty .capt s₁)
    {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hsub : SemEnv.SubEnv f γ₁ γ₂) (A : CapAuth) (v : Val) :
    (T.rename f).denot γ₂ A v ↔ T.denot γ₁ A v :=
  Ty.denot_rename (sort := .capt) T hsub A v

theorem Ty.exi_denot_rename {s₁ s₂ : Sig} (E : Ty .exi s₁)
    {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hsub : SemEnv.SubEnv f γ₁ γ₂) (σ₀ : Store) (U : UseAuth) (σ₁ : Store) (v : Val) :
    (E.rename f).denot γ₂ σ₀ U σ₁ v ↔ E.denot γ₁ σ₀ U σ₁ v :=
  Ty.denot_rename (sort := .exi) E hsub σ₀ U σ₁ v

theorem ShapeDenot.of_isPureShape {γ : SemEnv s} {S : Ty .shape s} {A A' : CapAuth} {v : Val}
    (hpure : S.isPureShape = true) (h : S.denot γ A v) : S.denot γ A' v := by
  cases S <;> simp [Ty.isPureShape] at hpure <;> exact h

theorem ExiDenot.mono_use {γ : SemEnv s} {E : Ty .exi s} {σ₀ σ₁ : Store}
    {U₁ U₂ : UseAuth} {v : Val}
    (hle : U₁ ≤ U₂) (h : ExiDenot γ E σ₀ U₁ σ₁ v) :
    ExiDenot γ E σ₀ U₂ σ₁ v := by
  cases E with
  | typ _ => exact h
  | exi T =>
    obtain ⟨A_c, A_v, hf, hl, hb, hT⟩ := h
    exact ⟨A_c, A_v, hf, hl, fun l hlt hr => hle.2.2 l (hb l hlt hr), hT⟩

theorem CaptDenot.le_captureSet {γ : SemEnv s} {T : Ty .capt s} {A : CapAuth} {v : Val}
    (h : T.denot γ A v) : A ≤ (T.captureSet.denot γ).toCapAuth := by
  cases T
  exact h.1

theorem UseAuth.ofAccess_readLocs (a : Access) (A : CapAuth) (l : Loc) :
    (UseAuth.ofAccess a A).readLocs l ↔ A.readLocs l := by
  cases a with
  | drop => exact Iff.rfl
  | M m => cases m <;> exact Iff.rfl

/-! ### Demotion and Extension Inversion on `Ctx` -/

theorem Ctx.LookupCVar.demoteMask_inv {Γ : Ctx s} {mask : BVar s .cvar → Bool}
    {c : BVar s .cvar} {auth' : Authority} {B : CaptureBound s}
    (h : (Γ.demoteMask mask).LookupCVar c auth' B) :
    ∃ auth, Γ.LookupCVar c auth B ∧ auth' = (if mask c then auth.demote else auth) := by
  induction Γ with
  | empty => nomatch c
  | pushVar Γ₀ T₀ ih =>
    cases h with
    | there_var h₀ =>
      obtain ⟨auth, hlk, heq⟩ := ih h₀
      exact ⟨auth, .there_var hlk, heq⟩
  | pushTVar Γ₀ S₀ ih =>
    cases h with
    | there_tvar h₀ =>
      obtain ⟨auth, hlk, heq⟩ := ih h₀
      exact ⟨auth, .there_tvar hlk, heq⟩
  | pushCVar Γ₀ a₀ B₀ ih =>
    cases h with
    | here =>
      exact ⟨a₀, .here, rfl⟩
    | there_cvar h₀ =>
      obtain ⟨auth, hlk, heq⟩ := ih h₀
      exact ⟨auth, .there_cvar hlk, heq⟩

theorem Ctx.LookupCVar.peel_pushVar_unbound {Γ : Ctx s} {T : Ty .capt s}
    {c : BVar (s,x) .cvar} {auth : Authority}
    (h : (Γ.pushVar T).LookupCVar c auth .unbound) :
    ∃ c₀, c = .there c₀ ∧ Γ.LookupCVar c₀ auth .unbound := by
  generalize hB : (CaptureBound.unbound : CaptureBound (s,x)) = B' at h
  cases h with
  | @there_var _ _ c₀ _ B₀ _ h₀ =>
    cases B₀ with
    | unbound => exact ⟨c₀, rfl, h₀⟩
    | bound _ => simp [CaptureBound.rename] at hB

theorem Ctx.LookupCVar.peel_pushTVar_unbound {Γ : Ctx s} {S : Ty .shape s}
    {c : BVar (s,X) .cvar} {auth : Authority}
    (h : (Γ.pushTVar S).LookupCVar c auth .unbound) :
    ∃ c₀, c = .there c₀ ∧ Γ.LookupCVar c₀ auth .unbound := by
  generalize hB : (CaptureBound.unbound : CaptureBound (s,X)) = B' at h
  cases h with
  | @there_tvar _ _ c₀ _ B₀ _ h₀ =>
    cases B₀ with
    | unbound => exact ⟨c₀, rfl, h₀⟩
    | bound _ => simp [CaptureBound.rename] at hB

theorem Ctx.LookupCVar.peel_pushCVar_unbound {Γ : Ctx s} {a₀ : Authority} {B_top : CaptureBound s}
    {c : BVar (s,C) .cvar} {auth : Authority}
    (h : (Γ.pushCVar a₀ B_top).LookupCVar c auth .unbound) :
    (c = .here ∧ auth = a₀ ∧ B_top = .unbound) ∨
    (∃ c₀, c = .there c₀ ∧ Γ.LookupCVar c₀ auth .unbound) := by
  generalize hB : (CaptureBound.unbound : CaptureBound (s,C)) = B' at h
  cases h with
  | here =>
    cases B_top with
    | unbound => exact .inl ⟨rfl, rfl, rfl⟩
    | bound _ => simp [CaptureBound.rename] at hB
  | @there_cvar _ _ c₀ _ B₀ _ _ h₀ =>
    cases B₀ with
    | unbound => exact .inr ⟨c₀, rfl, h₀⟩
    | bound _ => simp [CaptureBound.rename] at hB

theorem Authority.demote_not_separate (a : Authority) :
    a.demote.isSeparateRoot = false := by
  cases a <;> rfl

theorem Authority.demote_ne_consumable (a : Authority) :
    a.demote ≠ .consumable := by
  cases a <;> decide

theorem Ctx.LookupCVar.demoteMask_separate_inv {Γ : Ctx s} {mask : BVar s .cvar → Bool}
    {c : BVar s .cvar} {auth' : Authority} {B : CaptureBound s}
    (h : (Γ.demoteMask mask).LookupCVar c auth' B)
    (hsep : auth'.isSeparateRoot = true) :
    mask c = false ∧ Γ.LookupCVar c auth' B := by
  obtain ⟨auth, hlk, heq⟩ := Ctx.LookupCVar.demoteMask_inv h
  cases hm : mask c with
  | true =>
    simp only [hm, ↓reduceIte] at heq
    rw [heq, Authority.demote_not_separate] at hsep
    cases hsep
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at heq
    subst heq
    exact ⟨rfl, hlk⟩

theorem Ctx.LookupVar.demoteMask_inv {Γ : Ctx s} {mask : BVar s .cvar → Bool}
    {x : BVar s .var} {T : Ty .capt s}
    (h : (Γ.demoteMask mask).LookupVar x T) : Γ.LookupVar x T := by
  induction Γ with
  | empty => nomatch x
  | pushVar _ _ ih =>
    cases h with
    | here => exact .here
    | there_var h₀ => exact .there_var (ih h₀)
  | pushTVar _ _ ih =>
    cases h with | there_tvar h₀ => exact .there_tvar (ih h₀)
  | pushCVar _ _ _ ih =>
    cases h with | there_cvar h₀ => exact .there_cvar (ih h₀)

theorem Ctx.LookupTVar.demoteMask_inv {Γ : Ctx s} {mask : BVar s .cvar → Bool}
    {X : BVar s .tvar} {S : Ty .shape s}
    (h : (Γ.demoteMask mask).LookupTVar X S) : Γ.LookupTVar X S := by
  induction Γ with
  | empty => nomatch X
  | pushVar _ _ ih =>
    cases h with | there_var h₀ => exact .there_var (ih h₀)
  | pushTVar _ _ ih =>
    cases h with
    | here => exact .here
    | there_tvar h₀ => exact .there_tvar (ih h₀)
  | pushCVar _ _ _ ih =>
    cases h with | there_cvar h₀ => exact .there_cvar (ih h₀)

/-! ### `EnvDenot` and `SepRootsInDom` Preservation Lemmas -/

theorem EnvDenot.demoteMask {Γ : Ctx s} {γ : SemEnv s}
    (henv : EnvDenot Γ γ) (mask : BVar s .cvar → Bool) :
    EnvDenot (Γ.demoteMask mask) γ where
  vars_ok hlk := henv.vars_ok (Ctx.LookupVar.demoteMask_inv hlk)
  tvars_ok hlk := henv.tvars_ok (Ctx.LookupTVar.demoteMask_inv hlk)
  cvars_bound := by
    intro c auth' B hlk
    obtain ⟨auth, hlk₀, heq⟩ := Ctx.LookupCVar.demoteMask_inv hlk
    obtain ⟨hb, hcons⟩ := henv.cvars_bound hlk₀
    refine ⟨hb, fun hc => hcons ?_⟩
    cases hm : mask c with
    | true =>
      simp only [hm, ↓reduceIte] at heq
      rw [heq] at hc
      exact absurd hc (Authority.demote_ne_consumable auth)
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at heq
      rwa [← heq]
  roots_sep h₁ h₂ hs₁ hs₂ hne := by
    obtain ⟨_, h₁'⟩ := Ctx.LookupCVar.demoteMask_separate_inv h₁ hs₁
    obtain ⟨_, h₂'⟩ := Ctx.LookupCVar.demoteMask_separate_inv h₂ hs₂
    exact henv.roots_sep h₁' h₂' hs₁ hs₂ hne

theorem SepRootsInDom.demoteMask {Γ : Ctx s} {γ : SemEnv s} {σ : Store}
    (hdom : SepRootsInDom Γ γ σ) (mask : BVar s .cvar → Bool) :
    SepRootsInDom (Γ.demoteMask mask) γ σ := by
  intro c auth B hlk hsep
  obtain ⟨_, hlk'⟩ := Ctx.LookupCVar.demoteMask_separate_inv hlk hsep
  exact hdom hlk' hsep

theorem SepRootsInDom.mono_store {Γ : Ctx s} {γ : SemEnv s} {σ₁ σ₂ : Store}
    (hsize : σ₁.size ≤ σ₂.size) (hdom : SepRootsInDom Γ γ σ₁) :
    SepRootsInDom Γ γ σ₂ :=
  fun hlk hsep l hl => Nat.lt_of_lt_of_le (hdom hlk hsep l hl) hsize

theorem EnvDenot.pushVar {Γ : Ctx s} {γ : SemEnv s} {T : Ty .capt s} {v : Val} {A : CapAuth}
    (henv : EnvDenot Γ γ) (hT : T.denot γ A v) :
    EnvDenot (Γ.pushVar T) (γ.pushVar v A) where
  vars_ok hlk := by
    cases hlk with
    | here =>
      exact (Ty.capt_denot_rename T (SemEnv.SubEnv.succ_var γ v A) A v).mpr hT
    | there_var h₀ =>
      exact (Ty.capt_denot_rename _ (SemEnv.SubEnv.succ_var γ v A) _ _).mpr (henv.vars_ok h₀)
  tvars_ok hlk := by
    cases hlk with
    | there_var h₀ =>
      intro A' v' hp
      exact (Ty.shape_denot_rename _ (SemEnv.SubEnv.succ_var γ v A) A' v').mpr (henv.tvars_ok h₀ A' v' hp)
  cvars_bound hlk := by
    cases hlk with
    | there_var h₀ =>
      obtain ⟨hb, hc⟩ := henv.cvars_bound h₀
      exact ⟨(CaptureBound.Allows_rename (SemEnv.SubEnv.succ_var γ v A) _ _).mpr hb, hc⟩
  roots_sep h₁ h₂ hs₁ hs₂ hne := by
    obtain ⟨c₁, rfl, h₁'⟩ := Ctx.LookupCVar.peel_pushVar_unbound h₁
    obtain ⟨c₂, rfl, h₂'⟩ := Ctx.LookupCVar.peel_pushVar_unbound h₂
    exact henv.roots_sep h₁' h₂' hs₁ hs₂ (fun heq => hne (by rw [heq]))

theorem EnvDenot.popVar {Γ : Ctx s} {T : Ty .capt s} {γ : SemEnv s} {v : Val} {A : CapAuth}
    (henv : EnvDenot (Γ.pushVar T) (γ.pushVar v A)) :
    EnvDenot Γ γ where
  vars_ok hlk :=
    (Ty.capt_denot_rename _ (SemEnv.SubEnv.succ_var γ v A) _ _).mp (henv.vars_ok (.there_var hlk))
  tvars_ok hlk A' v' hp :=
    (Ty.shape_denot_rename _ (SemEnv.SubEnv.succ_var γ v A) A' v').mp (henv.tvars_ok (.there_var hlk) A' v' hp)
  cvars_bound hlk := by
    obtain ⟨hb, hc⟩ := henv.cvars_bound (.there_var hlk)
    exact ⟨(CaptureBound.Allows_rename (SemEnv.SubEnv.succ_var γ v A) _ _).mp hb, hc⟩
  roots_sep h₁ h₂ hs₁ hs₂ hne :=
    henv.roots_sep (.there_var h₁) (.there_var h₂) hs₁ hs₂ (fun heq => by cases heq; exact hne rfl)

theorem SepRootsInDom.pushVar {Γ : Ctx s} {γ : SemEnv s} {σ : Store}
    {T : Ty .capt s} {v : Val} {A : CapAuth}
    (hdom : SepRootsInDom Γ γ σ) :
    SepRootsInDom (Γ.pushVar T) (γ.pushVar v A) σ := by
  intro c auth B hlk hsep
  cases hlk with
  | there_var h₀ => exact hdom h₀ hsep

theorem EnvDenot.pushTVar {Γ : Ctx s} {γ : SemEnv s} {S : Ty .shape s} {P : PreDenot}
    (henv : EnvDenot Γ γ) (hP : ∀ A v, P.pred A v → S.denot γ A v) :
    EnvDenot (Γ.pushTVar S) (γ.pushTVar P) where
  vars_ok hlk := by
    cases hlk with
    | there_tvar h₀ =>
      exact (Ty.capt_denot_rename _ (SemEnv.SubEnv.succ_tvar γ P) _ _).mpr (henv.vars_ok h₀)
  tvars_ok hlk := by
    cases hlk with
    | here =>
      intro A' v' hp
      exact (Ty.shape_denot_rename S (SemEnv.SubEnv.succ_tvar γ P) A' v').mpr (hP A' v' hp)
    | there_tvar h₀ =>
      intro A' v' hp
      exact (Ty.shape_denot_rename _ (SemEnv.SubEnv.succ_tvar γ P) A' v').mpr (henv.tvars_ok h₀ A' v' hp)
  cvars_bound hlk := by
    cases hlk with
    | there_tvar h₀ =>
      obtain ⟨hb, hc⟩ := henv.cvars_bound h₀
      exact ⟨(CaptureBound.Allows_rename (SemEnv.SubEnv.succ_tvar γ P) _ _).mpr hb, hc⟩
  roots_sep h₁ h₂ hs₁ hs₂ hne := by
    obtain ⟨c₁, rfl, h₁'⟩ := Ctx.LookupCVar.peel_pushTVar_unbound h₁
    obtain ⟨c₂, rfl, h₂'⟩ := Ctx.LookupCVar.peel_pushTVar_unbound h₂
    exact henv.roots_sep h₁' h₂' hs₁ hs₂ (fun heq => hne (by rw [heq]))

theorem EnvDenot.popTVar {Γ : Ctx s} {S : Ty .shape s} {γ : SemEnv s} {P : PreDenot}
    (henv : EnvDenot (Γ.pushTVar S) (γ.pushTVar P)) :
    EnvDenot Γ γ where
  vars_ok hlk :=
    (Ty.capt_denot_rename _ (SemEnv.SubEnv.succ_tvar γ P) _ _).mp (henv.vars_ok (.there_tvar hlk))
  tvars_ok hlk A' v' hp :=
    (Ty.shape_denot_rename _ (SemEnv.SubEnv.succ_tvar γ P) A' v').mp (henv.tvars_ok (.there_tvar hlk) A' v' hp)
  cvars_bound hlk := by
    obtain ⟨hb, hc⟩ := henv.cvars_bound (.there_tvar hlk)
    exact ⟨(CaptureBound.Allows_rename (SemEnv.SubEnv.succ_tvar γ P) _ _).mp hb, hc⟩
  roots_sep h₁ h₂ hs₁ hs₂ hne :=
    henv.roots_sep (.there_tvar h₁) (.there_tvar h₂) hs₁ hs₂ (fun heq => by cases heq; exact hne rfl)

theorem SepRootsInDom.pushTVar {Γ : Ctx s} {γ : SemEnv s} {σ : Store}
    {S : Ty .shape s} {P : PreDenot}
    (hdom : SepRootsInDom Γ γ σ) :
    SepRootsInDom (Γ.pushTVar S) (γ.pushTVar P) σ := by
  intro c auth B hlk hsep
  cases hlk with
  | there_tvar h₀ => exact hdom h₀ hsep

theorem EnvDenot.pushCVar {Γ : Ctx s} {γ : SemEnv s} {auth : Authority}
    {B : CaptureBound s} {A : CapAuth}
    (henv : EnvDenot Γ γ)
    (hB : B.Allows γ A)
    (hfull : auth = .consumable → A.IsFull)
    (hsep : auth.isSeparateRoot = true → B = .unbound →
            ∀ c₀ auth₀, Γ.LookupCVar c₀ auth₀ .unbound → auth₀.isSeparateRoot = true →
            CapAuth.Disjoint A (γ.lookupCVar c₀)) :
    EnvDenot (Γ.pushCVar auth B) (γ.pushCVar A) where
  vars_ok hlk := by
    cases hlk with
    | there_cvar h₀ =>
      exact (Ty.capt_denot_rename _ (SemEnv.SubEnv.succ_cvar γ A) _ _).mpr (henv.vars_ok h₀)
  tvars_ok hlk := by
    cases hlk with
    | there_cvar h₀ =>
      intro A' v' hp
      exact (Ty.shape_denot_rename _ (SemEnv.SubEnv.succ_cvar γ A) A' v').mpr (henv.tvars_ok h₀ A' v' hp)
  cvars_bound hlk := by
    cases hlk with
    | here =>
      exact ⟨(CaptureBound.Allows_rename (SemEnv.SubEnv.succ_cvar γ A) B A).mpr hB, hfull⟩
    | there_cvar h₀ =>
      obtain ⟨hb, hc⟩ := henv.cvars_bound h₀
      exact ⟨(CaptureBound.Allows_rename (SemEnv.SubEnv.succ_cvar γ A) _ _).mpr hb, hc⟩
  roots_sep h₁ h₂ hs₁ hs₂ hne := by
    rcases Ctx.LookupCVar.peel_pushCVar_unbound h₁ with ⟨rfl, rfl, rfl⟩ | ⟨c₁, rfl, h₁'⟩
    · rcases Ctx.LookupCVar.peel_pushCVar_unbound h₂ with ⟨rfl, _, _⟩ | ⟨c₂, rfl, h₂'⟩
      · exact absurd rfl hne
      · exact hsep hs₁ rfl c₂ _ h₂' hs₂
    · rcases Ctx.LookupCVar.peel_pushCVar_unbound h₂ with ⟨rfl, rfl, rfl⟩ | ⟨c₂, rfl, h₂'⟩
      · exact (hsep hs₂ rfl c₁ _ h₁' hs₁).symm
      · exact henv.roots_sep h₁' h₂' hs₁ hs₂ (fun heq => hne (by rw [heq]))

theorem EnvDenot.popCVar {Γ : Ctx s} {auth : Authority} {B : CaptureBound s}
    {γ : SemEnv s} {A : CapAuth}
    (henv : EnvDenot (Γ.pushCVar auth B) (γ.pushCVar A)) :
    EnvDenot Γ γ where
  vars_ok hlk :=
    (Ty.capt_denot_rename _ (SemEnv.SubEnv.succ_cvar γ A) _ _).mp (henv.vars_ok (.there_cvar hlk))
  tvars_ok hlk A' v' hp :=
    (Ty.shape_denot_rename _ (SemEnv.SubEnv.succ_cvar γ A) A' v').mp (henv.tvars_ok (.there_cvar hlk) A' v' hp)
  cvars_bound hlk := by
    obtain ⟨hb, hc⟩ := henv.cvars_bound (.there_cvar hlk)
    exact ⟨(CaptureBound.Allows_rename (SemEnv.SubEnv.succ_cvar γ A) _ _).mp hb, hc⟩
  roots_sep h₁ h₂ hs₁ hs₂ hne :=
    henv.roots_sep (.there_cvar h₁) (.there_cvar h₂) hs₁ hs₂ (fun heq => by cases heq; exact hne rfl)

theorem SepRootsInDom.pushCVar {Γ : Ctx s} {γ : SemEnv s} {σ : Store}
    {auth : Authority} {B : CaptureBound s} {A : CapAuth}
    (hdom : SepRootsInDom Γ γ σ)
    (hA : auth.isSeparateRoot = true → ∀ l, A.readLocs l → l < σ.size) :
    SepRootsInDom (Γ.pushCVar auth B) (γ.pushCVar A) σ := by
  intro c auth' B' hlk hsep
  cases hlk with
  | here => exact hA hsep
  | there_cvar h₀ => exact hdom h₀ hsep

/-! ### Soundness of Capture, Separation, and Sequencing Judgments -/

theorem Subcapt.sound {Γ : Ctx s} {C₁ C₂ : CaptureSet s} {γ : SemEnv s}
    (h : Subcapt Γ C₁ C₂) (henv : EnvDenot Γ γ) :
    C₁.denot γ ≤ C₂.denot γ := by
  induction h with
  | refl => exact UseAuth.Le.refl _
  | trans _ _ ih₁ ih₂ => exact UseAuth.Le.trans (ih₁ henv) (ih₂ henv)
  | empty => exact UseAuth.Le.empty _
  | union_l => exact UseAuth.Le.union_l _ _
  | union_r => exact UseAuth.Le.union_r _ _
  | union _ _ ih₁ ih₂ => exact UseAuth.Le.union (ih₁ henv) (ih₂ henv)
  | access hle =>
    simp only [CaptureSet.denot_applyAccess]
    exact UseAuth.applyAccess_mono_mode hle _
  | access_mono _ ih =>
    simp only [CaptureSet.denot_applyAccess]
    exact UseAuth.applyAccess_mono_set _ (ih henv)
  | var hlk =>
    have hA := CaptDenot.le_captureSet (henv.vars_ok hlk)
    exact ⟨hA.1, hA.2, fun _ hd => False.elim hd⟩
  | cvar hlk =>
    obtain ⟨hB, _⟩ := henv.cvars_bound hlk
    exact ⟨hB.1, hB.2, fun _ hd => False.elim hd⟩

theorem Subbound.sound {Γ : Ctx s} {B₁ B₂ : CaptureBound s} {γ : SemEnv s} {A : CapAuth}
    (h : Subbound Γ B₁ B₂) (henv : EnvDenot Γ γ) (hA : B₁.Allows γ A) :
    B₂.Allows γ A := by
  cases h with
  | top => trivial
  | bound hsub => exact CapAuth.Le.trans hA (Subcapt.sound hsub henv).toCapAuth

theorem HasKind.sound_ro {Γ : Ctx s} {C : CaptureSet s} {γ : SemEnv s}
    (h : HasKind Γ C .ro) (henv : EnvDenot Γ γ) :
    (∀ l, ¬ (C.denot γ).writeLocs l) ∧ (∀ l, ¬ (C.denot γ).dropLocs l) := by
  generalize hm : Mutability.ro = m at h
  induction h with
  | empty => exact ⟨fun _ hw => hw, fun _ hd => hd⟩
  | union _ _ ih₁ ih₂ =>
    obtain ⟨w₁, d₁⟩ := ih₁ hm
    obtain ⟨w₂, d₂⟩ := ih₂ hm
    exact ⟨fun l h => h.elim (w₁ l) (w₂ l), fun l h => h.elim (d₁ l) (d₂ l)⟩
  | eps => cases hm
  | ro hacc =>
    simp only [CaptureSet.denot_applyAccess]
    have hnd := CaptureSet.denot_isAccessOnly_no_drop γ hacc
    exact ⟨hnd, hnd⟩
  | sub hsc _ ih =>
    obtain ⟨hw, hd⟩ := ih hm
    have hle := Subcapt.sound hsc henv
    exact ⟨fun l h => hw l (hle.2.1 l h), fun l h => hd l (hle.2.2 l h)⟩

theorem ConsumableCap.sound_full {Γ : Ctx s} {C : CaptureSet s} {γ : SemEnv s}
    (h : ConsumableCap Γ C) (henv : EnvDenot Γ γ) :
    (C.denot γ).toCapAuth.IsFull := by
  induction h with
  | empty => exact CapAuth.IsFull.empty
  | union _ _ ih₁ ih₂ => exact CapAuth.IsFull.union ih₁ ih₂
  | cvar hlk => exact (henv.cvars_bound hlk).2 rfl

theorem ConsumableCap.read_to_drop {Γ : Ctx s} {C : CaptureSet s} {γ : SemEnv s}
    (h : ConsumableCap Γ C) (henv : EnvDenot Γ γ) {l : Loc}
    (hr : (C.denot γ).readLocs l) :
    (C.applyDrop.denot γ).dropLocs l := by
  simp only [CaptureSet.denot_applyAccess]
  exact ConsumableCap.sound_full h henv l hr

theorem DisjointCap.sound {Γ : Ctx s} {C₁ C₂ : CaptureSet s} {γ : SemEnv s}
    (h : DisjointCap Γ C₁ C₂) (henv : EnvDenot Γ γ) :
    CapAuth.Disjoint (C₁.denot γ).toCapAuth (C₂.denot γ).toCapAuth := by
  induction h with
  | symm _ ih => exact (ih henv).symm
  | empty => intro _ h₁ _; exact False.elim h₁
  | union _ _ ih₁ ih₂ =>
    intro l h₁₂ h₃
    exact h₁₂.elim (fun h₁ => ih₁ henv l h₁ h₃) (fun h₂ => ih₂ henv l h₂ h₃)
  | sub hsc _ ih =>
    have hle := Subcapt.sound hsc henv
    intro l h₁' h₂
    exact ih henv l (hle.1 l h₁') h₂
  | roots h₁ h₂ hs₁ hs₂ hne =>
    intro l hr₁ hr₂
    exact henv.roots_sep h₁ h₂ hs₁ hs₂ hne l
      ((UseAuth.ofAccess_readLocs _ _ l).mp hr₁)
      ((UseAuth.ofAccess_readLocs _ _ l).mp hr₂)

/-- **Universal Non-Interference Theorem for `SepCheck`:**
    Whether separation was established by disjoint roots or shared `.ro` borrows,
    `C₁` and `C₂` have zero write/read, write/write, or drop/read conflicts. -/
theorem SepCheck.sound {Γ : Ctx s} {C₁ C₂ : CaptureSet s} {γ : SemEnv s}
    (h : SepCheck Γ C₁ C₂) (henv : EnvDenot Γ γ) :
    (∀ l, (C₁.denot γ).writeLocs l → (C₂.denot γ).readLocs l → False) ∧
    (∀ l, (C₁.denot γ).readLocs l → (C₂.denot γ).writeLocs l → False) ∧
    (∀ l, (C₁.denot γ).dropLocs l → (C₂.denot γ).readLocs l → False) ∧
    (∀ l, (C₁.denot γ).readLocs l → (C₂.denot γ).dropLocs l → False) := by
  induction h with
  | disj hdisj =>
    have hd := DisjointCap.sound hdisj henv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hw₁ hr₂; exact hd l (UseAuth.w_sub_r _ l hw₁) hr₂
    · intro l hr₁ hw₂; exact hd l hr₁ (UseAuth.w_sub_r _ l hw₂)
    · intro l hd₁ hr₂; exact hd l (UseAuth.w_sub_r _ l (UseAuth.d_sub_w _ l hd₁)) hr₂
    · intro l hr₁ hd₂; exact hd l hr₁ (UseAuth.w_sub_r _ l (UseAuth.d_sub_w _ l hd₂))
  | symm _ ih =>
    exact ⟨fun l a b => ih.2.1 l b a,
           fun l a b => ih.1 l b a,
           fun l a b => ih.2.2.2 l b a,
           fun l a b => ih.2.2.1 l b a⟩
  | empty =>
    exact ⟨fun _ h _ => h, fun _ h _ => h, fun _ h _ => h, fun _ h _ => h⟩
  | union _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l h₁₂ h₃; exact h₁₂.elim (fun h => ih₁.1 l h h₃) (fun h => ih₂.1 l h h₃)
    · intro l h₁₂ h₃; exact h₁₂.elim (fun h => ih₁.2.1 l h h₃) (fun h => ih₂.2.1 l h h₃)
    · intro l h₁₂ h₃; exact h₁₂.elim (fun h => ih₁.2.2.1 l h h₃) (fun h => ih₂.2.2.1 l h h₃)
    · intro l h₁₂ h₃; exact h₁₂.elim (fun h => ih₁.2.2.2 l h h₃) (fun h => ih₂.2.2.2 l h h₃)
  | ro hro₁ hro₂ =>
    obtain ⟨hw₁, hd₁⟩ := HasKind.sound_ro hro₁ henv
    obtain ⟨hw₂, hd₂⟩ := HasKind.sound_ro hro₂ henv
    exact ⟨fun l hw _ => hw₁ l hw,
           fun l _ hw => hw₂ l hw,
           fun l hd _ => hd₁ l hd,
           fun l _ hd => hd₂ l hd⟩
  | sub hsc _ ih =>
    have hle := Subcapt.sound hsc henv
    exact ⟨fun l hw hr => ih.1 l (hle.2.1 l hw) hr,
           fun l hr hw => ih.2.1 l (hle.1 l hr) hw,
           fun l hd hr => ih.2.2.1 l (hle.2.2 l hd) hr,
           fun l hr hd => ih.2.2.2 l (hle.1 l hr) hd⟩

theorem DropCover.sound {Γ : Ctx s} {U : CaptureSet s} {mask : BVar s .cvar → Bool} {γ : SemEnv s}
    (h : DropCover Γ U mask) (henv : EnvDenot Γ γ) :
    ∀ l, (U.denot γ).dropLocs l →
      ∃ c, Γ.LookupCVar c .consumable .unbound ∧ mask c = true ∧ (γ.lookupCVar c).readLocs l := by
  induction h with
  | empty => intro _ hd; exact False.elim hd
  | union _ _ ih₁ ih₂ =>
    intro l hd
    exact hd.elim (ih₁ henv l) (ih₂ henv l)
  | @var_access _ m _ _ =>
    intro _ hd
    cases m <;> exact False.elim hd
  | @cvar_access _ m _ _ =>
    intro _ hd
    cases m <;> exact False.elim hd
  | var_drop hlk _ ih =>
    intro l hd
    have hA := CaptDenot.le_captureSet (henv.vars_ok hlk)
    exact ih henv l (by simp only [CaptureSet.denot_applyAccess]; exact hA.2 l hd)
  | cvar_drop hlk hmask =>
    intro l hd
    exact ⟨_, hlk, hmask, (γ.lookupCVar _).sub l hd⟩

theorem SeqComp.sound {Γ : Ctx s} {U₁ U₂ : CaptureSet s} {mask : BVar s .cvar → Bool} {γ : SemEnv s}
    (hseq : SeqComp Γ U₁ mask U₂) (henv : EnvDenot Γ γ) :
    ∀ l, (U₁.denot γ).dropLocs l → (U₂.denot γ).readLocs l → False := by
  intro l hd₁ hr₂
  obtain ⟨c, _, hmask, hrc⟩ := DropCover.sound hseq.cover henv l hd₁
  have hdisj := DisjointCap.sound (hseq.disjoint c hmask) henv
  exact hdisj l hrc hr₂

theorem SeqComp.live_after {Γ : Ctx s} {U₁ U₂ : CaptureSet s} {mask : BVar s .cvar → Bool}
    {γ : SemEnv s} {σ₀ σ₁ : Store} {τ₁ : Trace}
    (hseq : SeqComp Γ U₁ mask U₂) (henv : EnvDenot Γ γ)
    (hlive₂ : (U₂.denot γ).LiveIn σ₀)
    (heff₁ : StepEffect (U₁.denot γ) σ₀ τ₁ σ₁) :
    (U₂.denot γ).LiveIn σ₁ := by
  intro l hr₂
  obtain ⟨n, hn⟩ := hlive₂ l hr₂
  exact heff₁.frame_live l n hn (fun hd₁ => SeqComp.sound hseq henv l hd₁ hr₂)

/-- Every separate root surviving in `Γ.demoteMask mask` is strictly disjoint from any
    freshly allocated or `U₁`-dropped authority `A_c`. -/
theorem DropCover.fresh_disjoint {Γ : Ctx s} {U₁ : CaptureSet s} {mask : BVar s .cvar → Bool}
    {γ : SemEnv s} {σ₀ : Store} {A_c : CapAuth}
    (hcov : DropCover Γ U₁ mask)
    (henv : EnvDenot Γ γ)
    (hdom : SepRootsInDom Γ γ σ₀)
    (hpack : ∀ l, l < σ₀.size → A_c.readLocs l → (U₁.denot γ).dropLocs l) :
    ∀ c₀ auth₀, (Γ.demoteMask mask).LookupCVar c₀ auth₀ .unbound →
      auth₀.isSeparateRoot = true →
      CapAuth.Disjoint A_c (γ.lookupCVar c₀) := by
  intro c₀ auth₀ hlk₀ hsep₀ l hAc hrc₀
  obtain ⟨hmask_false, hlk_orig⟩ := Ctx.LookupCVar.demoteMask_separate_inv hlk₀ hsep₀
  have hlt : l < σ₀.size := hdom hlk_orig hsep₀ l hrc₀
  have hd₁ : (U₁.denot γ).dropLocs l := hpack l hlt hAc
  obtain ⟨c_drop, hlk_drop, hmask_true, hrc_drop⟩ := DropCover.sound hcov henv l hd₁
  have hne : c_drop ≠ c₀ := by
    intro heq; subst heq; rw [hmask_false] at hmask_true; cases hmask_true
  exact henv.roots_sep hlk_drop hlk_orig rfl hsep₀ hne l hrc_drop hrc₀

/-! ### Soundness of `TagRefine`, `Subtyp`, and `CtxJoinLe` -/

theorem TagRefine.sound {S S' : Ty .shape s} {κ : DataTag} {γ : SemEnv s} {A : CapAuth} {v : Val}
    (href : TagRefine S κ S')
    (htag : v.hasTag κ = true)
    (hS : S.denot γ A v) :
    S'.denot γ A v := by
  cases href with
  | top_unit => cases v <;> simp [Val.hasTag] at htag; rfl
  | top_bool => cases v with | bool b => exact ⟨b, rfl⟩ | _ => simp [Val.hasTag] at htag
  | top_nat  => cases v with | nat n => exact ⟨n, rfl⟩ | _ => simp [Val.hasTag] at htag
  | unit | bool | nat | box | prod | linProd => exact hS
  | sum_inl | sum_inr => exact ⟨htag, hS⟩

@[reducible] def DenotImplies : {sort : TySort} → DenotSort sort → DenotSort sort → Prop
  | .shape, d₁, d₂ => ∀ A v, d₁ A v → d₂ A v
  | .capt,  d₁, d₂ => ∀ A v, d₁ A v → d₂ A v
  | .exi,   d₁, d₂ => ∀ σ₀ U σ₁ v, d₁ σ₀ U σ₁ v → d₂ σ₀ U σ₁ v

theorem DenotImplies.refl {sort : TySort} (d : DenotSort sort) : DenotImplies d d := by
  cases sort with
  | shape | capt => exact fun _ _ h => h
  | exi => exact fun _ _ _ _ h => h

theorem DenotImplies.trans {sort : TySort} {d₁ d₂ d₃ : DenotSort sort}
    (h₁ : DenotImplies d₁ d₂) (h₂ : DenotImplies d₂ d₃) : DenotImplies d₁ d₃ := by
  cases sort with
  | shape | capt => exact fun A v h => h₂ A v (h₁ A v h)
  | exi => exact fun σ₀ U σ₁ v h => h₂ σ₀ U σ₁ v (h₁ σ₀ U σ₁ v h)

theorem Subtyp.sound {sort : TySort} {Γ : Ctx s} {T₁ T₂ : Ty sort s}
    (h : Subtyp Γ T₁ T₂) :
    ∀ {γ : SemEnv s}, EnvDenot Γ γ → DenotImplies (T₁.denot γ) (T₂.denot γ) := by
  induction h with
  | refl => intro _ _; exact DenotImplies.refl _
  | trans _ _ ih₁ ih₂ => intro _ henv; exact DenotImplies.trans (ih₁ henv) (ih₂ henv)
  | top => intro _ _ _ _ _; trivial
  | tvar hlk => intro γ henv A v h; exact henv.tvars_ok hlk A v h
  | cell_reader =>
    rintro _ _ A _ ⟨l, rfl, hw⟩
    exact ⟨l, rfl, A.sub l hw⟩
  | box _ ih =>
    rintro γ henv _ _ ⟨u, B, rfl, hT⟩
    exact ⟨u, B, rfl, ih henv B u hT⟩
  | prod _ _ ih₁ ih₂ =>
    rintro γ henv A _ ⟨v₁, v₂, A₁, A₂, rfl, h₁, h₂, d₁, d₂⟩
    exact ⟨v₁, v₂, A₁, A₂, rfl, h₁, h₂, ih₁ henv A₁ v₁ d₁, ih₂ henv A₂ v₂ d₂⟩
  | linProd _ _ ih₁ ih₂ =>
    rintro γ henv A _ ⟨v₁, v₂, A₁, A₂, B₁, B₂, rfl, hdisj, hf₁, hf₂, hA, d₁, d₂⟩
    have henv₁ := henv.pushCVar (auth := .shared) (B := .unbound) (A := A₁) trivial (by nofun) (by nofun)
    have henv₂ := henv.pushCVar (auth := .shared) (B := .unbound) (A := A₂) trivial (by nofun) (by nofun)
    exact ⟨v₁, v₂, A₁, A₂, B₁, B₂, rfl, hdisj, hf₁, hf₂, hA,
           ih₁ henv₁ B₁ v₁ d₁, ih₂ henv₂ B₂ v₂ d₂⟩
  | sum _ _ ih₁ ih₂ =>
    intro γ henv A v h
    rcases h with ⟨v₁, A₁, rfl, hA, d₁⟩ | ⟨v₂, A₂, rfl, hA, d₂⟩
    · exact .inl ⟨v₁, A₁, rfl, hA, ih₁ henv A₁ v₁ d₁⟩
    · exact .inr ⟨v₂, A₂, rfl, hA, ih₂ henv A₂ v₂ d₂⟩
  | tagged_forget => rintro _ _ _ _ ⟨_, hs⟩; exact hs
  | tagged_mono _ ih => rintro γ henv A v ⟨ht, hs⟩; exact ⟨ht, ih henv A v hs⟩
  | arrow _ _ ih₁ ih₂ =>
    rintro γ henv A _ ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩
    refine ⟨s_f, ρ_f, body, A₀, rfl, hA₀, fun σ v_arg A_arg hT₂ hlive => ?_⟩
    have hT₁ := ih₁ henv A_arg v_arg hT₂
    obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ := hcall σ v_arg A_arg hT₁ hlive
    exact ⟨fuel, vr, σ', τ, hev, heff,
           ih₂ (henv.pushVar hT₂) σ _ σ' vr hex⟩
  | consumer _ _ ih₁ ih₂ =>
    rintro γ henv A _ ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩
    refine ⟨s_f, ρ_f, body, A₀, rfl, hA₀, fun σ v_arg A_c B_arg hf hd hT₂ hlive => ?_⟩
    have henv_c := henv.pushCVar (auth := .shared) (B := .unbound) (A := A_c) trivial (by nofun) (by nofun)
    have hT₁ := ih₁ henv_c B_arg v_arg hT₂
    obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ := hcall σ v_arg A_c B_arg hf hd hT₁ hlive
    exact ⟨fuel, vr, σ', τ, hev, heff, ih₂ henv σ _ σ' vr hex⟩
  | poly _ _ ih₁ ih₂ =>
    rintro γ henv A _ ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩
    refine ⟨s_f, ρ_f, body, A₀, rfl, hA₀, fun σ P hP hlive => ?_⟩
    obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
      hcall σ P (fun A_p v_p hp => ih₁ henv A_p v_p (hP A_p v_p hp)) hlive
    exact ⟨fuel, vr, σ', τ, hev, heff,
           ih₂ (henv.pushTVar hP) σ _ σ' vr hex⟩
  | cpoly hb _ ih =>
    rintro γ henv A _ ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩
    refine ⟨s_f, ρ_f, body, A₀, rfl, hA₀, fun σ A_c hB₂ hexcl hlive => ?_⟩
    have hB₁ := Subbound.sound hb henv hB₂
    have henv_c := henv.pushCVar (auth := .shared) hB₂ (by nofun) (by nofun)
    obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ := hcall σ A_c hB₁ hexcl hlive
    exact ⟨fuel, vr, σ', τ, hev, heff, ih henv_c σ _ σ' vr hex⟩
  | capt hsc _ ih =>
    rintro γ henv A v ⟨hA, hs⟩
    exact ⟨CapAuth.Le.trans hA (Subcapt.sound hsc henv).toCapAuth, ih henv A v hs⟩
  | typ _ ih =>
    rintro γ henv _ _ _ v ⟨A, hT⟩
    exact ⟨A, ih henv A v hT⟩
  | exi _ ih =>
    rintro γ henv _ _ _ v ⟨A_c, A_v, hf, hl, hb, hT⟩
    have henv_c := henv.pushCVar (auth := .shared) (B := .unbound) (A := A_c) trivial (by nofun) (by nofun)
    exact ⟨A_c, A_v, hf, hl, hb, ih henv_c A_v v hT⟩

/-! ### Soundness of `CtxJoinLe` -/

theorem CtxJoinLe.lookupCVar_sep {Γ₁ Γ₂ : Ctx s} (h : CtxJoinLe Γ₁ Γ₂) :
    ∀ {c : BVar s .cvar} {auth₂ : Authority},
      Γ₂.LookupCVar c auth₂ .unbound → auth₂.isSeparateRoot = true →
      Γ₁.LookupCVar c auth₂ .unbound := by
  induction h with
  | empty => intro c; nomatch c
  | pushVar _ _ ih =>
    intro c auth₂ hlk hsep
    obtain ⟨c₀, rfl, h₀⟩ := Ctx.LookupCVar.peel_pushVar_unbound hlk
    exact .there_var (ih h₀ hsep)
  | pushTVar _ ih =>
    intro c auth₂ hlk hsep
    obtain ⟨c₀, rfl, h₀⟩ := Ctx.LookupCVar.peel_pushTVar_unbound hlk
    exact .there_tvar (ih h₀ hsep)
  | pushCVar _ ha ih =>
    intro c auth₂ hlk hsep
    rcases Ctx.LookupCVar.peel_pushCVar_unbound hlk with ⟨rfl, rfl, rfl⟩ | ⟨c₀, rfl, h₀⟩
    · have hne : auth₂ ≠ .consumed := by intro hc; rw [hc] at hsep; cases hsep
      rw [ha hne]
      exact .here (B := .unbound)
    · exact .there_cvar (ih h₀ hsep)

theorem CtxJoinLe.sound {Γ₁ Γ₂ : Ctx s} (h : CtxJoinLe Γ₁ Γ₂) :
    ∀ {γ : SemEnv s} {σ : Store},
      EnvDenot Γ₁ γ → SepRootsInDom Γ₁ γ σ →
      EnvDenot Γ₂ γ ∧ SepRootsInDom Γ₂ γ σ := by
  induction h with
  | empty =>
    intro γ σ henv hdom
    exact ⟨henv, hdom⟩
  | pushVar _ hsub ih =>
    intro γ σ henv hdom
    cases γ with
    | pushVar γ₀ v₀ A₀ =>
      obtain ⟨henv₂, hdom₂⟩ := ih henv.popVar (fun hlk hs => hdom (.there_var hlk) hs)
      have hT₁ := (Ty.capt_denot_rename _ (SemEnv.SubEnv.succ_var γ₀ v₀ A₀) A₀ v₀).mp (henv.vars_ok .here)
      have hT₂ := Subtyp.sound hsub henv.popVar A₀ v₀ hT₁
      exact ⟨henv₂.pushVar hT₂, hdom₂.pushVar⟩
  | pushTVar _ ih =>
    intro γ σ henv hdom
    cases γ with
    | pushTVar γ₀ P₀ =>
      obtain ⟨henv₂, hdom₂⟩ := ih henv.popTVar (fun hlk hs => hdom (.there_tvar hlk) hs)
      have hP : ∀ A v, P₀.pred A v → _ := fun A v hp =>
        (Ty.shape_denot_rename _ (SemEnv.SubEnv.succ_tvar γ₀ P₀) A v).mp (henv.tvars_ok .here A v hp)
      exact ⟨henv₂.pushTVar hP, hdom₂.pushTVar⟩
  | pushCVar h₀ ha ih =>
    intro γ σ henv hdom
    cases γ with
    | pushCVar γ₀ A₀ =>
      obtain ⟨henv₂, hdom₂⟩ := ih henv.popCVar (fun hlk hs => hdom (.there_cvar hlk) hs)
      obtain ⟨hB_ext, hfull_ext⟩ := henv.cvars_bound .here
      have hB := (CaptureBound.Allows_rename (SemEnv.SubEnv.succ_cvar γ₀ A₀) _ A₀).mp hB_ext
      refine ⟨henv₂.pushCVar hB
        (fun hc => hfull_ext (by rw [ha (by rw [hc]; decide), hc]))
        (fun hsep₂ hBu c₀ auth₀ hlk₂ hs₀ => ?_),
        hdom₂.pushCVar (fun hsep₂ => ?_)⟩
      · subst hBu
        have ha_eq := ha (fun hc => by rw [hc] at hsep₂; cases hsep₂)
        rw [← ha_eq] at hsep₂
        have hlk₁ := CtxJoinLe.lookupCVar_sep h₀ hlk₂ hs₀
        exact henv.roots_sep (c₁ := .here) (c₂ := .there c₀) (.here (B := .unbound)) (.there_cvar hlk₁) hsep₂ hs₀ (by nofun)
      · have ha_eq := ha (fun hc => by rw [hc] at hsep₂; cases hsep₂)
        rw [← ha_eq] at hsep₂
        exact hdom .here hsep₂

end Patterns
