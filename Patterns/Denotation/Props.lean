import Patterns.Denotation

/-!
# Structural Properties of Type Denotations

Establishes authority monotonicity (`ShapeDenot.mono`), renaming invariance
(`Ty.denot_rename` / `ShapeDenot.rename_iff` / `CaptDenot.rename_iff` / `ExiDenot.rename_iff`),
and semantic substitution invariance (`Ty.denot_subst` / `ShapeDenot.subst_iff` /
`CaptDenot.subst_iff` / `ExiDenot.subst_iff`) by single structural inductions on `Ty`.
-/

namespace Patterns

/-! ### Extensionality for `CapAuth` and `UseAuth` -/

theorem CapAuth.ext {A₁ A₂ : CapAuth}
    (hr : ∀ l, A₁.readLocs l ↔ A₂.readLocs l)
    (hw : ∀ l, A₁.writeLocs l ↔ A₂.writeLocs l) : A₁ = A₂ := by
  cases A₁; cases A₂
  congr
  · funext l; exact propext (hr l)
  · funext l; exact propext (hw l)

theorem UseAuth.ext {U₁ U₂ : UseAuth}
    (hr : ∀ l, U₁.readLocs l ↔ U₂.readLocs l)
    (hw : ∀ l, U₁.writeLocs l ↔ U₂.writeLocs l)
    (hd : ∀ l, U₁.dropLocs l ↔ U₂.dropLocs l) : U₁ = U₂ := by
  cases U₁; cases U₂
  congr
  · funext l; exact propext (hr l)
  · funext l; exact propext (hw l)
  · funext l; exact propext (hd l)

theorem UseAuth.ofAccess_toCapAuth_eq (a : Access) (U : UseAuth)
    (hnd : ∀ l, ¬ U.dropLocs l) :
    UseAuth.ofAccess a U.toCapAuth = U.applyAccess a := by
  cases a with
  | drop => rfl
  | M m =>
    cases m with
    | epsilon =>
      apply UseAuth.ext
      · intro _; exact Iff.rfl
      · intro _; exact Iff.rfl
      · intro l; exact ⟨False.elim, fun hd => False.elim (hnd l hd)⟩
    | ro =>
      apply UseAuth.ext
      · intro _; exact Iff.rfl
      · intro l; exact ⟨False.elim, fun hd => False.elim (hnd l hd)⟩
      · intro l; exact ⟨False.elim, fun hd => False.elim (hnd l hd)⟩

/-! ### Authority Monotonicity of `ShapeDenot` -/

theorem ShapeDenot.mono {γ : SemEnv s} {S : Ty .shape s} {A₁ A₂ : CapAuth} {v : Val}
    (hle : A₁ ≤ A₂) (h : ShapeDenot γ S A₁ v) : ShapeDenot γ S A₂ v := by
  cases S with
  | top | unit | bool | nat | box _ => exact h
  | tvar X => exact (γ.lookupTVar X).mono hle h
  | cell =>
    obtain ⟨l, rfl, hw⟩ := h
    exact ⟨l, rfl, hle.2 l hw⟩
  | reader =>
    obtain ⟨l, rfl, hr⟩ := h
    exact ⟨l, rfl, hle.1 l hr⟩
  | prod T₁ T₂ =>
    obtain ⟨v₁, v₂, B₁, B₂, rfl, hB₁, hB₂, rest⟩ := h
    exact ⟨v₁, v₂, B₁, B₂, rfl, CapAuth.Le.trans hB₁ hle, CapAuth.Le.trans hB₂ hle, rest⟩
  | linProd T₁ T₂ =>
    obtain ⟨v₁, v₂, B₁, B₂, C₁, C₂, rfl, hdisj, hf₁, hf₂, hB, rest⟩ := h
    exact ⟨v₁, v₂, B₁, B₂, C₁, C₂, rfl, hdisj, hf₁, hf₂, CapAuth.Le.trans hB hle, rest⟩
  | sum T₁ T₂ =>
    rcases h with ⟨v₁, B₁, rfl, hB₁, rest⟩ | ⟨v₂, B₂, rfl, hB₂, rest⟩
    · exact .inl ⟨v₁, B₁, rfl, CapAuth.Le.trans hB₁ hle, rest⟩
    · exact .inr ⟨v₂, B₂, rfl, CapAuth.Le.trans hB₂ hle, rest⟩
  | tagged κ S₀ =>
    exact ⟨h.1, ShapeDenot.mono hle h.2⟩
  | arrow T₁ E₂ =>
    obtain ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩ := h
    exact ⟨s_f, ρ_f, body, A₀, rfl, CapAuth.Le.trans hA₀ hle, hcall⟩
  | consumer T₁ E₂ =>
    obtain ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩ := h
    exact ⟨s_f, ρ_f, body, A₀, rfl, CapAuth.Le.trans hA₀ hle, hcall⟩
  | poly S₁ E₂ =>
    obtain ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩ := h
    exact ⟨s_f, ρ_f, body, A₀, rfl, CapAuth.Le.trans hA₀ hle, hcall⟩
  | cpoly a B E₂ =>
    obtain ⟨s_f, ρ_f, body, A₀, rfl, hA₀, hcall⟩ := h
    exact ⟨s_f, ρ_f, body, A₀, rfl, CapAuth.Le.trans hA₀ hle, hcall⟩

/-- Package `ShapeDenot γ S` as a `PreDenot` for `openTVar`. -/
def ShapeDenot.toPreDenot (γ : SemEnv s) (S : Ty .shape s) : PreDenot where
  pred := ShapeDenot γ S
  mono := ShapeDenot.mono

/-! ### Unified Renaming Invariance (`Ty.denot_rename`) -/

theorem SemEnv.SubEnv.lift_tvar {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (h : SemEnv.SubEnv f γ₁ γ₂) (P : PreDenot) :
    SemEnv.SubEnv (f.lift (k := .tvar)) (γ₁.pushTVar P) (γ₂.pushTVar P) where
  var_eq  := fun | .there x => h.var_eq x
  tvar_eq := fun | .here => rfl | .there X => h.tvar_eq X
  cvar_eq := fun | .there c => h.cvar_eq c

theorem CaptureBound.Allows_rename {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hsub : SemEnv.SubEnv f γ₁ γ₂) (B : CaptureBound s₁) (A : CapAuth) :
    (B.rename f).Allows γ₂ A ↔ B.Allows γ₁ A := by
  cases B with
  | unbound => exact Iff.rfl
  | bound C => simp [CaptureBound.rename, CaptureBound.Allows, CaptureSet.denot_rename hsub]

@[reducible] def DenotEquiv : {sort : TySort} → DenotSort sort → DenotSort sort → Prop
  | .shape, d₁, d₂ => ∀ A v, d₁ A v ↔ d₂ A v
  | .capt,  d₁, d₂ => ∀ A v, d₁ A v ↔ d₂ A v
  | .exi,   d₁, d₂ => ∀ σ₀ U σ₁ v, d₁ σ₀ U σ₁ v ↔ d₂ σ₀ U σ₁ v

theorem Ty.denot_rename {sort : TySort} {s₁ s₂ : Sig} (T : Ty sort s₁)
    {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hsub : SemEnv.SubEnv f γ₁ γ₂) :
    DenotEquiv ((T.rename f).denot γ₂) (T.denot γ₁) := by
  induction T generalizing s₂ with
  | top | unit | bool | nat | cell | reader => intro _ _; exact Iff.rfl
  | tvar X => intro A v; simp [Ty.rename, Ty.denot, hsub.tvar_eq X]
  | box T₀ ih =>
    intro A v; simp only [Ty.rename, Ty.denot]
    exact ⟨fun ⟨u, B, hu, hT⟩ => ⟨u, B, hu, (ih hsub B u).mp hT⟩,
           fun ⟨u, B, hu, hT⟩ => ⟨u, B, hu, (ih hsub B u).mpr hT⟩⟩
  | prod T₁ T₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.rename, Ty.denot]
    exact ⟨fun ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, d₁, d₂⟩ =>
             ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, (ih₁ hsub A₁ v₁).mp d₁, (ih₂ hsub A₂ v₂).mp d₂⟩,
           fun ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, d₁, d₂⟩ =>
             ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, (ih₁ hsub A₁ v₁).mpr d₁, (ih₂ hsub A₂ v₂).mpr d₂⟩⟩
  | linProd T₁ T₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.rename, Ty.denot]
    constructor
    · rintro ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA, d₁, d₂⟩
      exact ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA,
             (ih₁ (hsub.lift_cvar A₁) B₁ v₁).mp d₁,
             (ih₂ (hsub.lift_cvar A₂) B₂ v₂).mp d₂⟩
    · rintro ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA, d₁, d₂⟩
      exact ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA,
             (ih₁ (hsub.lift_cvar A₁) B₁ v₁).mpr d₁,
             (ih₂ (hsub.lift_cvar A₂) B₂ v₂).mpr d₂⟩
  | sum T₁ T₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.rename, Ty.denot]
    constructor
    · rintro (⟨v₁, A₁, hv, hA, d₁⟩ | ⟨v₂, A₂, hv, hA, d₂⟩)
      · exact .inl ⟨v₁, A₁, hv, hA, (ih₁ hsub A₁ v₁).mp d₁⟩
      · exact .inr ⟨v₂, A₂, hv, hA, (ih₂ hsub A₂ v₂).mp d₂⟩
    · rintro (⟨v₁, A₁, hv, hA, d₁⟩ | ⟨v₂, A₂, hv, hA, d₂⟩)
      · exact .inl ⟨v₁, A₁, hv, hA, (ih₁ hsub A₁ v₁).mpr d₁⟩
      · exact .inr ⟨v₂, A₂, hv, hA, (ih₂ hsub A₂ v₂).mpr d₂⟩
  | tagged κ S₀ ih =>
    intro A v; simp only [Ty.rename, Ty.denot]
    exact ⟨fun ⟨ht, hs⟩ => ⟨ht, (ih hsub A v).mp hs⟩,
           fun ⟨ht, hs⟩ => ⟨ht, (ih hsub A v).mpr hs⟩⟩
  | arrow T₁ E₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.rename, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_arg hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_arg ((ih₁ hsub A_arg v_arg).mpr hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hsub.lift_var v_arg A_arg) σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_arg hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_arg ((ih₁ hsub A_arg v_arg).mp hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hsub.lift_var v_arg A_arg) σ _ σ' vr).mpr hex⟩
  | consumer T₁ E₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.rename, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_c B_arg hf hd hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_c B_arg hf hd ((ih₁ (hsub.lift_cvar A_c) B_arg v_arg).mpr hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ hsub σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_c B_arg hf hd hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_c B_arg hf hd ((ih₁ (hsub.lift_cvar A_c) B_arg v_arg).mp hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ hsub σ _ σ' vr).mpr hex⟩
  | poly S₁ E₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.rename, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ P hP hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ P (fun A_p v_p hp => (ih₁ hsub A_p v_p).mpr (hP A_p v_p hp)) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hsub.lift_tvar P) σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ P hP hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ P (fun A_p v_p hp => (ih₁ hsub A_p v_p).mp (hP A_p v_p hp)) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hsub.lift_tvar P) σ _ σ' vr).mpr hex⟩
  | cpoly a B E₂ ih =>
    intro A v; simp only [Ty.rename, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ A_c hB hexcl hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ A_c ((CaptureBound.Allows_rename hsub B A_c).mpr hB) hexcl hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih (hsub.lift_cvar A_c) σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ A_c hB hexcl hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ A_c ((CaptureBound.Allows_rename hsub B A_c).mp hB) hexcl hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih (hsub.lift_cvar A_c) σ _ σ' vr).mpr hex⟩
  | capt C S₀ ih =>
    intro A v; simp only [Ty.rename, Ty.denot, CaptureSet.denot_rename hsub]
    exact ⟨fun ⟨hA, hs⟩ => ⟨hA, (ih hsub A v).mp hs⟩,
           fun ⟨hA, hs⟩ => ⟨hA, (ih hsub A v).mpr hs⟩⟩
  | typ T₀ ih =>
    intro σ₀ U σ₁ v; simp only [Ty.rename, Ty.denot]
    exact ⟨fun ⟨A, hT⟩ => ⟨A, (ih hsub A v).mp hT⟩,
           fun ⟨A, hT⟩ => ⟨A, (ih hsub A v).mpr hT⟩⟩
  | exi T₀ ih =>
    intro σ₀ U σ₁ v; simp only [Ty.rename, Ty.denot]
    exact ⟨fun ⟨A_c, A_v, hf, hl, hb, hT⟩ =>
             ⟨A_c, A_v, hf, hl, hb, (ih (hsub.lift_cvar A_c) A_v v).mp hT⟩,
           fun ⟨A_c, A_v, hf, hl, hb, hT⟩ =>
             ⟨A_c, A_v, hf, hl, hb, (ih (hsub.lift_cvar A_c) A_v v).mpr hT⟩⟩

/-! ### Unified Substitution Invariance (`Ty.denot_subst`) -/

/-- Semantic alignment between syntactic substitution `θ : Subst s₁ s₂` and environments `γ₁, γ₂`. -/
structure SemSubst (θ : Subst s₁ s₂) (γ₁ : SemEnv s₁) (γ₂ : SemEnv s₂) : Prop where
  var_eq  : ∀ x, (γ₂.lookupVar (θ.var x)).2 = (γ₁.lookupVar x).2
  tvar_eq : ∀ X A v, (θ.tvar X).denot γ₂ A v ↔ (γ₁.lookupTVar X).pred A v
  cvar_eq : ∀ c, γ₁.lookupCVar c = ((θ.cvar c).denot γ₂).toCapAuth ∧
                 (∀ l, ¬ ((θ.cvar c).denot γ₂).dropLocs l)

namespace SemSubst

theorem denot_subst {θ : Subst s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hθ : SemSubst θ γ₁ γ₂) (C : CaptureSet s₁) :
    (C.subst θ).denot γ₂ = C.denot γ₁ := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [CaptureSet.subst, CaptureSet.denot, ih₁, ih₂]
  | var a x => simp [CaptureSet.subst, CaptureSet.denot, hθ.var_eq x]
  | cvar a c =>
    simp only [CaptureSet.subst, CaptureSet.denot_applyAccess, CaptureSet.denot]
    obtain ⟨heq, hnd⟩ := hθ.cvar_eq c
    rw [heq, UseAuth.ofAccess_toCapAuth_eq a _ hnd]

theorem allows_subst {θ : Subst s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hθ : SemSubst θ γ₁ γ₂) (B : CaptureBound s₁) (A : CapAuth) :
    (B.subst θ).Allows γ₂ A ↔ B.Allows γ₁ A := by
  cases B with
  | unbound => exact Iff.rfl
  | bound C => simp [CaptureBound.subst, CaptureBound.Allows, hθ.denot_subst C]

theorem lift_var {θ : Subst s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hθ : SemSubst θ γ₁ γ₂) (v : Val) (A : CapAuth) :
    SemSubst (θ.lift (k := .var)) (γ₁.pushVar v A) (γ₂.pushVar v A) where
  var_eq  := fun | .here => rfl | .there x => hθ.var_eq x
  tvar_eq := fun
    | .there X, A', v' =>
      Iff.trans ((θ.tvar X).denot_rename (SemEnv.SubEnv.succ_var γ₂ v A) A' v')
                (hθ.tvar_eq X A' v')
  cvar_eq := fun
    | .there c => by
      simp only [SemEnv.lookupCVar, Subst.lift,
                 CaptureSet.denot_rename (SemEnv.SubEnv.succ_var γ₂ v A)]
      exact hθ.cvar_eq c

theorem lift_tvar {θ : Subst s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hθ : SemSubst θ γ₁ γ₂) (P : PreDenot) :
    SemSubst (θ.lift (k := .tvar)) (γ₁.pushTVar P) (γ₂.pushTVar P) where
  var_eq  := fun | .there x => hθ.var_eq x
  tvar_eq := fun
    | .here, _, _ => Iff.rfl
    | .there X, A', v' =>
      Iff.trans ((θ.tvar X).denot_rename (SemEnv.SubEnv.succ_tvar γ₂ P) A' v')
                (hθ.tvar_eq X A' v')
  cvar_eq := fun
    | .there c => by
      simp only [SemEnv.lookupCVar, Subst.lift,
                 CaptureSet.denot_rename (SemEnv.SubEnv.succ_tvar γ₂ P)]
      exact hθ.cvar_eq c

theorem lift_cvar {θ : Subst s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hθ : SemSubst θ γ₁ γ₂) (A : CapAuth) :
    SemSubst (θ.lift (k := .cvar)) (γ₁.pushCVar A) (γ₂.pushCVar A) where
  var_eq  := fun | .there x => hθ.var_eq x
  tvar_eq := fun
    | .there X, A', v' =>
      Iff.trans ((θ.tvar X).denot_rename (SemEnv.SubEnv.succ_cvar γ₂ A) A' v')
                (hθ.tvar_eq X A' v')
  cvar_eq := fun
    | .here => ⟨rfl, fun _ h => False.elim h⟩
    | .there c => by
      simp only [SemEnv.lookupCVar, Subst.lift,
                 CaptureSet.denot_rename (SemEnv.SubEnv.succ_cvar γ₂ A)]
      exact hθ.cvar_eq c

theorem openVar_val (γ : SemEnv s) (y : BVar s .var) (v : Val) :
    SemSubst (Subst.openVar y) (γ.pushVar v (γ.lookupVar y).2) γ where
  var_eq  := fun | .here => rfl | .there _ => rfl
  tvar_eq := fun | .there _, _, _ => Iff.rfl
  cvar_eq := fun | .there _ => ⟨rfl, fun _ h => False.elim h⟩

theorem openVar (γ : SemEnv s) (y : BVar s .var) :
    SemSubst (Subst.openVar y) (γ.pushVar (γ.lookupVar y).1 (γ.lookupVar y).2) γ :=
  openVar_val γ y (γ.lookupVar y).1

theorem openTVar (γ : SemEnv s) (S : Ty .shape s) :
    SemSubst (Subst.openTVar S) (γ.pushTVar (ShapeDenot.toPreDenot γ S)) γ where
  var_eq  := fun | .there _ => rfl
  tvar_eq := fun | .here, _, _ => Iff.rfl | .there _, _, _ => Iff.rfl
  cvar_eq := fun | .there _ => ⟨rfl, fun _ h => False.elim h⟩

theorem openCVar (γ : SemEnv s) {D : CaptureSet s} (hacc : D.isAccessOnly = true) :
    SemSubst (Subst.openCVar D) (γ.pushCVar (D.denot γ).toCapAuth) γ where
  var_eq  := fun | .there _ => rfl
  tvar_eq := fun | .there _, _, _ => Iff.rfl
  cvar_eq := fun
    | .here => ⟨rfl, CaptureSet.denot_isAccessOnly_no_drop γ hacc⟩
    | .there _ => ⟨rfl, fun _ h => False.elim h⟩

end SemSubst

theorem Ty.denot_subst {sort : TySort} {s₁ s₂ : Sig} (T : Ty sort s₁)
    {θ : Subst s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hθ : SemSubst θ γ₁ γ₂) :
    DenotEquiv ((T.subst θ).denot γ₂) (T.denot γ₁) := by
  induction T generalizing s₂ with
  | top | unit | bool | nat | cell | reader => intro _ _; exact Iff.rfl
  | tvar X => intro A v; exact hθ.tvar_eq X A v
  | box T₀ ih =>
    intro A v; simp only [Ty.subst, Ty.denot]
    exact ⟨fun ⟨u, B, hu, hT⟩ => ⟨u, B, hu, (ih hθ B u).mp hT⟩,
           fun ⟨u, B, hu, hT⟩ => ⟨u, B, hu, (ih hθ B u).mpr hT⟩⟩
  | prod T₁ T₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.subst, Ty.denot]
    exact ⟨fun ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, d₁, d₂⟩ =>
             ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, (ih₁ hθ A₁ v₁).mp d₁, (ih₂ hθ A₂ v₂).mp d₂⟩,
           fun ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, d₁, d₂⟩ =>
             ⟨v₁, v₂, A₁, A₂, hv, h₁, h₂, (ih₁ hθ A₁ v₁).mpr d₁, (ih₂ hθ A₂ v₂).mpr d₂⟩⟩
  | linProd T₁ T₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.subst, Ty.denot]
    constructor
    · rintro ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA, d₁, d₂⟩
      exact ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA,
             (ih₁ (hθ.lift_cvar A₁) B₁ v₁).mp d₁,
             (ih₂ (hθ.lift_cvar A₂) B₂ v₂).mp d₂⟩
    · rintro ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA, d₁, d₂⟩
      exact ⟨v₁, v₂, A₁, A₂, B₁, B₂, hv, hd, hf₁, hf₂, hA,
             (ih₁ (hθ.lift_cvar A₁) B₁ v₁).mpr d₁,
             (ih₂ (hθ.lift_cvar A₂) B₂ v₂).mpr d₂⟩
  | sum T₁ T₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.subst, Ty.denot]
    constructor
    · rintro (⟨v₁, A₁, hv, hA, d₁⟩ | ⟨v₂, A₂, hv, hA, d₂⟩)
      · exact .inl ⟨v₁, A₁, hv, hA, (ih₁ hθ A₁ v₁).mp d₁⟩
      · exact .inr ⟨v₂, A₂, hv, hA, (ih₂ hθ A₂ v₂).mp d₂⟩
    · rintro (⟨v₁, A₁, hv, hA, d₁⟩ | ⟨v₂, A₂, hv, hA, d₂⟩)
      · exact .inl ⟨v₁, A₁, hv, hA, (ih₁ hθ A₁ v₁).mpr d₁⟩
      · exact .inr ⟨v₂, A₂, hv, hA, (ih₂ hθ A₂ v₂).mpr d₂⟩
  | tagged κ S₀ ih =>
    intro A v; simp only [Ty.subst, Ty.denot]
    exact ⟨fun ⟨ht, hs⟩ => ⟨ht, (ih hθ A v).mp hs⟩,
           fun ⟨ht, hs⟩ => ⟨ht, (ih hθ A v).mpr hs⟩⟩
  | arrow T₁ E₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.subst, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_arg hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_arg ((ih₁ hθ A_arg v_arg).mpr hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hθ.lift_var v_arg A_arg) σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_arg hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_arg ((ih₁ hθ A_arg v_arg).mp hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hθ.lift_var v_arg A_arg) σ _ σ' vr).mpr hex⟩
  | consumer T₁ E₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.subst, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_c B_arg hf hd hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_c B_arg hf hd ((ih₁ (hθ.lift_cvar A_c) B_arg v_arg).mpr hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ hθ σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ v_arg A_c B_arg hf hd hT₁ hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ v_arg A_c B_arg hf hd ((ih₁ (hθ.lift_cvar A_c) B_arg v_arg).mp hT₁) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ hθ σ _ σ' vr).mpr hex⟩
  | poly S₁ E₂ ih₁ ih₂ =>
    intro A v; simp only [Ty.subst, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ P hP hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ P (fun A_p v_p hp => (ih₁ hθ A_p v_p).mpr (hP A_p v_p hp)) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hθ.lift_tvar P) σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ P hP hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ P (fun A_p v_p hp => (ih₁ hθ A_p v_p).mp (hP A_p v_p hp)) hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih₂ (hθ.lift_tvar P) σ _ σ' vr).mpr hex⟩
  | cpoly a B E₂ ih =>
    intro A v; simp only [Ty.subst, Ty.denot]
    constructor
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ A_c hB hexcl hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ A_c ((hθ.allows_subst B A_c).mpr hB) hexcl hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih (hθ.lift_cvar A_c) σ _ σ' vr).mp hex⟩
    · rintro ⟨s_f, ρ_f, body, A₀, hv, hA₀, hcall⟩
      refine ⟨s_f, ρ_f, body, A₀, hv, hA₀, fun σ A_c hB hexcl hlive => ?_⟩
      obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
        hcall σ A_c ((hθ.allows_subst B A_c).mp hB) hexcl hlive
      exact ⟨fuel, vr, σ', τ, hev, heff, (ih (hθ.lift_cvar A_c) σ _ σ' vr).mpr hex⟩
  | capt C S₀ ih =>
    intro A v; simp only [Ty.subst, Ty.denot, hθ.denot_subst]
    exact ⟨fun ⟨hA, hs⟩ => ⟨hA, (ih hθ A v).mp hs⟩,
           fun ⟨hA, hs⟩ => ⟨hA, (ih hθ A v).mpr hs⟩⟩
  | typ T₀ ih =>
    intro σ₀ U σ₁ v; simp only [Ty.subst, Ty.denot]
    exact ⟨fun ⟨A, hT⟩ => ⟨A, (ih hθ A v).mp hT⟩,
           fun ⟨A, hT⟩ => ⟨A, (ih hθ A v).mpr hT⟩⟩
  | exi T₀ ih =>
    intro σ₀ U σ₁ v; simp only [Ty.subst, Ty.denot]
    exact ⟨fun ⟨A_c, A_v, hf, hl, hb, hT⟩ =>
             ⟨A_c, A_v, hf, hl, hb, (ih (hθ.lift_cvar A_c) A_v v).mp hT⟩,
           fun ⟨A_c, A_v, hf, hl, hb, hT⟩ =>
             ⟨A_c, A_v, hf, hl, hb, (ih (hθ.lift_cvar A_c) A_v v).mpr hT⟩⟩

end Patterns
