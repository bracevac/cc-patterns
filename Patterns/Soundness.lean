import Patterns.Soundness.Judgments

/-!
# Fundamental Soundness Theorems (`ChecksPat.sound` and `HasType.fundamental`)

Proves semantic soundness of two-exit pattern checking (`ChecksPat.sound`) and
the fundamental theorem of the Kripke logical relation (`HasType.fundamental`):
- `ChecksPat.sound`: every well-typed pattern terminates without `.error`,
  respects `U_yes` on `.hit` (extending `SemEnv`, `EnvDenot`, and `SepRootsInDom`
  while bounding `loc₂` by `loc₁ ∪ U_yes`) and `U_no` on `.miss` (with `σ' = σ`
  and `τ = []` whenever `p.isStructural = true`), and preserves liveness of all
  pre-existing live heap cells.
- `HasType.fundamental`: `U # Γ ⊢ e : E → U # Γ ⊨ e : E`.
-/

namespace Patterns

/-! ### Store Liveness Preservation and `StepEffect` Helpers -/

/-- Monotonic store evolution that deallocates no pre-existing live cells.
    Satisfied by every well-typed pattern evaluation (`evalPat`). -/
structure PreserveLive (σ σ' : Store) : Prop where
  size_le   : σ.size ≤ σ'.size
  keep_live : ∀ l n, σ.lookup l = some (.live n) → ∃ n', σ'.lookup l = some (.live n')

namespace PreserveLive

theorem refl (σ : Store) : PreserveLive σ σ :=
  ⟨Nat.le_refl _, fun _ n h => ⟨n, h⟩⟩

theorem trans {σ₀ σ₁ σ₂ : Store} (h₁ : PreserveLive σ₀ σ₁) (h₂ : PreserveLive σ₁ σ₂) :
    PreserveLive σ₀ σ₂ where
  size_le := Nat.le_trans h₁.size_le h₂.size_le
  keep_live l n hl := by
    obtain ⟨n₁, hl₁⟩ := h₁.keep_live l n hl
    exact h₂.keep_live l n₁ hl₁

theorem of_stepEffect_noDrop {U : UseAuth} {σ σ' : Store} {τ : Trace}
    (heff : StepEffect U σ τ σ') (hnd : ∀ l, ¬ U.dropLocs l) :
    PreserveLive σ σ' where
  size_le := heff.size_le
  keep_live l n hl := heff.frame_live l n hl (hnd l)

theorem liveIn {U : UseAuth} {σ σ' : Store} (hpres : PreserveLive σ σ') (hlive : U.LiveIn σ) :
    U.LiveIn σ' := by
  intro l hr
  obtain ⟨n, hn⟩ := hlive l hr
  exact hpres.keep_live l n hn

theorem sepRootsInDom {Γ : Ctx s} {γ : SemEnv s} {σ σ' : Store}
    (hpres : PreserveLive σ σ') (hdom : SepRootsInDom Γ γ σ) :
    SepRootsInDom Γ γ σ' :=
  hdom.mono_store hpres.size_le

end PreserveLive

theorem StepEffect.seq_mono {U₁ U₂ U : UseAuth} {σ₀ σ₁ σ₂ : Store} {τ₁ τ₂ : Trace}
    (heff₁ : StepEffect U₁ σ₀ τ₁ σ₁)
    (heff₂ : StepEffect U₂ σ₁ τ₂ σ₂)
    (h₁ : U₁ ≤ U) (h₂ : U₂ ≤ U) :
    StepEffect U σ₀ (τ₁ ++ τ₂) σ₂ :=
  StepEffect.seq heff₁ heff₂ h₁
    (fun l _ hr => h₂.1 l hr)
    (fun l _ hw => h₂.2.1 l hw)
    (fun l _ hd => h₂.2.2 l hd)

theorem ExiDenot.seq_store {γ : SemEnv s} {E : Ty .exi s} {σ₀ σ₁ σ₂ : Store}
    {U₂ U : UseAuth} {v : Val}
    (hsize : σ₀.size ≤ σ₁.size)
    (hd : ∀ l, l < σ₀.size → U₂.dropLocs l → U.dropLocs l)
    (h : ExiDenot γ E σ₁ U₂ σ₂ v) :
    ExiDenot γ E σ₀ U σ₂ v := by
  cases E with
  | typ _ => exact h
  | exi T =>
    obtain ⟨A_c, A_v, hf, hl, hb, hT⟩ := h
    exact ⟨A_c, A_v, hf, hl,
      fun l hlt hr => hd l hlt (hb l (Nat.lt_of_lt_of_le hlt hsize) hr), hT⟩

/-! ### Primitive Heap Operation `StepEffect` Lemmas -/

theorem StepEffect.of_alloc (σ : Store) (n : Nat) :
    StepEffect {} σ [.alloc (σ.alloc n).1] (σ.alloc n).2 where
  size_le := by rw [Store.size_alloc]; exact Nat.le_succ _
  reads_ok := fun _ _ h => by simp at h
  writes_ok := fun _ _ h => by simp at h
  drops_ok := fun _ _ h => by simp at h
  frame_val := fun l m hl _ _ => by
    rw [Store.lookup_alloc_old (Store.lookup_lt_size hl) n]
    exact hl
  frame_live := fun l m hl _ => by
    refine ⟨m, ?_⟩
    rw [Store.lookup_alloc_old (Store.lookup_lt_size hl) n]
    exact hl

theorem StepEffect.of_read {U : UseAuth} {σ : Store} {l : Loc}
    (hr : U.readLocs l) :
    StepEffect U σ [.read l] σ where
  size_le := Nat.le_refl _
  reads_ok := fun l' _ h => by
    rcases h with h | h | h <;> simp at h <;> subst h <;> exact hr
  writes_ok := fun _ _ h => by simp at h
  drops_ok := fun _ _ h => by simp at h
  frame_val := fun _ _ hl _ _ => hl
  frame_live := fun _ m hl _ => ⟨m, hl⟩

theorem StepEffect.of_write {U : UseAuth} {σ σ' : Store} {l : Loc} {n : Nat}
    (hw_op : σ.write l n = some σ') (hw : U.writeLocs l) :
    StepEffect U σ [.write l] σ' where
  size_le := by rw [Store.size_of_write hw_op]; exact Nat.le_refl _
  reads_ok := fun l' _ h => by
    rcases h with h | h | h <;> simp at h
    subst h; exact U.w_sub_r _ hw
  writes_ok := fun l' _ h => by simp at h; subst h; exact hw
  drops_ok := fun _ _ h => by simp at h
  frame_val := fun l' m hl hnw _ => by
    have hne : l ≠ l' := fun heq => by subst heq; exact hnw hw
    rw [Store.lookup_of_write_ne hw_op hne]
    exact hl
  frame_live := fun l' m hl _ => by
    by_cases heq : l = l'
    · subst heq; exact ⟨n, Store.lookup_of_write_self hw_op⟩
    · rw [Store.lookup_of_write_ne hw_op heq]; exact ⟨m, hl⟩

theorem StepEffect.of_drop {U : UseAuth} {σ σ' : Store} {l : Loc}
    (hd_op : σ.drop l = some σ') (hd : U.dropLocs l) :
    StepEffect U σ [.drop l] σ' where
  size_le := by rw [Store.size_of_drop hd_op]; exact Nat.le_refl _
  reads_ok := fun l' _ h => by
    rcases h with h | h | h <;> simp at h
    subst h; exact U.w_sub_r _ (U.d_sub_w _ hd)
  writes_ok := fun _ _ h => by simp at h
  drops_ok := fun l' _ h => by simp at h; subst h; exact hd
  frame_val := fun l' m hl _ hnd => by
    have hne : l ≠ l' := fun heq => by subst heq; exact hnd hd
    rw [Store.lookup_of_drop_ne hd_op hne]
    exact hl
  frame_live := fun l' m hl hnd => by
    have hne : l ≠ l' := fun heq => by subst heq; exact hnd hd
    rw [Store.lookup_of_drop_ne hd_op hne]
    exact ⟨m, hl⟩

/-! ### Closure Boundary and Variable Inversion Helpers -/

theorem CapAuth.liveIn_lt_size {A : CapAuth} {σ : Store}
    (hlive : A.LiveIn σ) : ∀ l, A.readLocs l → l < σ.size := by
  intro l hr
  obtain ⟨_, hn⟩ := hlive l hr
  exact Store.lookup_lt_size hn

theorem UseAuth.liveIn_lt_size {U : UseAuth} {σ : Store}
    (hlive : U.LiveIn σ) : ∀ l, U.readLocs l → l < σ.size := by
  intro l hr
  obtain ⟨_, hn⟩ := hlive l hr
  exact Store.lookup_lt_size hn

theorem closure_keep_le {Γ : Ctx s} {γ : SemEnv s} {C : CaptureSet s}
    {keep : BVar s .cvar → Bool}
    (henv : EnvDenot Γ γ)
    (hkeep : ∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C)
    {c₀ : BVar s .cvar} {auth₀ : Authority} {B₀ : CaptureBound s}
    (hlk : (Γ.demoteMask (fun c => !keep c)).LookupCVar c₀ auth₀ B₀)
    (hsep : auth₀.isSeparateRoot = true) :
    γ.lookupCVar c₀ ≤ (C.denot γ).toCapAuth := by
  obtain ⟨hnot, _⟩ := Ctx.LookupCVar.demoteMask_separate_inv hlk hsep
  have hkt : keep c₀ = true := by
    cases hk : keep c₀ with
    | true => rfl
    | false => simp [hk] at hnot
  exact (Subcapt.sound (hkeep c₀ hkt) henv).toCapAuth

theorem closure_sepRootsInDom {Γ : Ctx s} {γ : SemEnv s} {C : CaptureSet s}
    {keep : BVar s .cvar → Bool} {σ : Store}
    (henv : EnvDenot Γ γ)
    (hkeep : ∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C)
    (hlive : (C.denot γ).LiveIn σ) :
    SepRootsInDom (Γ.demoteMask (fun c => !keep c)) γ σ := by
  intro c₀ auth₀ B₀ hlk hsep l hrc
  have hle := closure_keep_le henv hkeep hlk hsep
  exact UseAuth.liveIn_lt_size hlive l (hle.1 l hrc)

theorem closure_disjoint_keep {Γ : Ctx s} {γ : SemEnv s} {C : CaptureSet s}
    {keep : BVar s .cvar → Bool} {A_c : CapAuth}
    (henv : EnvDenot Γ γ)
    (hkeep : ∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C)
    (hdisj : CapAuth.Disjoint A_c (C.denot γ).toCapAuth) :
    ∀ c₀ auth₀, (Γ.demoteMask (fun c => !keep c)).LookupCVar c₀ auth₀ .unbound →
      auth₀.isSeparateRoot = true →
      CapAuth.Disjoint A_c (γ.lookupCVar c₀) := by
  intro c₀ auth₀ hlk hsep l hAc hrc
  have hle := closure_keep_le henv hkeep hlk hsep
  exact hdisj l hAc (hle.1 l hrc)

theorem ExpDenot.var_inv {Γ : Ctx s} {γ : SemEnv s} {x : BVar s .var} {T : Ty .capt s} {σ : Store}
    (h : ExpDenot Γ γ {} (.var x) (.typ T)) (hdom : SepRootsInDom Γ γ σ) :
    ∃ A, T.denot γ A (γ.toValEnv.lookupVar x) := by
  obtain ⟨fuel, v, _, _, hev, _, A, hT⟩ := h σ hdom (fun _ hr => False.elim hr)
  cases fuel with
  | zero => nomatch hev
  | succ _ =>
    injection hev with hv _ _
    subst hv
    exact ⟨A, hT⟩

theorem Ty.refineCaptureSet_self {γ : SemEnv s} {T : Ty .capt s} {x : BVar s .var}
    (h : T.denot γ (γ.lookupVar x).2 (γ.lookupVar x).1) :
    (T.refineCaptureSet (.var (.M .epsilon) x)).denot γ (γ.lookupVar x).2 (γ.lookupVar x).1 := by
  cases T with
  | capt _ S => exact ⟨CapAuth.Le.refl _, h.2⟩

/-! ### Two-Exit Pattern Soundness (`ChecksPat.sound`) -/

/-- Parameterized outcome contract of `ChecksPat.sound`: either `.hit` (producing a
    well-typed extended `SemEnv s₂` projecting to `ρ₂`) or `.miss`, never `.error`. -/
inductive PatSoundResult {s s₁ s₂ : Sig}
    (γ₀ : SemEnv s) (γ₁ : SemEnv s₁)
    (step : Rename s₁ s₂) (Δ₂ : Ctx s₂) (loc₁ : CaptureSet s₁) (loc₂ : CaptureSet s₂)
    (U_yes U_no : CaptureSet s) (σ : Store) (out : PatOutcome s₂) : Prop where
  | hit (γ₂ : SemEnv s₂) (σ' : Store) (τ : Trace) :
      out = .hit γ₂.toValEnv σ' τ →
      EnvDenot Δ₂ γ₂ →
      SepRootsInDom Δ₂ γ₂ σ' →
      SemEnv.SubEnv step γ₁ γ₂ →
      PreserveLive σ σ' →
      StepEffect ((U_yes.denot γ₀) ∪ (loc₁.denot γ₁)) σ τ σ' →
      loc₂.denot γ₂ ≤ (loc₁.denot γ₁) ∪ (U_yes.denot γ₀) →
      PatSoundResult γ₀ γ₁ step Δ₂ loc₁ loc₂ U_yes U_no σ out
  | miss (σ' : Store) (τ : Trace) :
      out = .miss σ' τ →
      PreserveLive σ σ' →
      StepEffect ((U_no.denot γ₀) ∪ (loc₁.denot γ₁)) σ τ σ' →
      PatSoundResult γ₀ γ₁ step Δ₂ loc₁ loc₂ U_yes U_no σ out

/-- Semantic pattern judgment matching `ChecksPat`'s exact parameters. -/
def SemChecksPat {s s₁ s₂ : Sig}
    (Γ₀ : Ctx s) (w₁ : Rename s s₁) (Δ₁ : Ctx s₁) (loc₁ : CaptureSet s₁)
    (T : Ty .capt s₁) (p : Pat s s₁ s₂)
    (step : Rename s₁ s₂) (Δ₂ : Ctx s₂) (loc₂ : CaptureSet s₂)
    (U_yes U_no : CaptureSet s) : Prop :=
  ∀ {γ₀ : SemEnv s} {γ₁ : SemEnv s₁} {σ : Store} {v : Val} {A_v : CapAuth},
    EnvDenot Γ₀ γ₀ →
    EnvDenot Δ₁ γ₁ →
    SemEnv.SubEnv w₁ γ₀ γ₁ →
    SepRootsInDom Γ₀ γ₀ σ →
    SepRootsInDom Δ₁ γ₁ σ →
    T.denot γ₁ A_v v →
    (loc₁.denot γ₁).LiveIn σ →
    (U_yes.denot γ₀).LiveIn σ →
    (p.isStructural = false → (U_no.denot γ₀).LiveIn σ) →
    ∃ fuel,
      PatSoundResult γ₀ γ₁ step Δ₂ loc₁ loc₂ U_yes U_no σ
        (evalPat fuel σ γ₀.toValEnv γ₁.toValEnv v p)

theorem UseAuth.le_union_swap_l (A B C : UseAuth) :
    (A ∪ C) ≤ ((B ∪ A) ∪ C) :=
  UseAuth.Le.union
    (UseAuth.Le.trans (UseAuth.Le.union_r B A) (UseAuth.Le.union_l _ C))
    (UseAuth.Le.union_r _ C)

theorem ChecksPat.sound_inl {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ C : CaptureSet s₁}
    {T T₁ T₂ : Ty .capt s₁} {q : Pat s s₁ s₂}
    {step : Rename s₁ s₂} {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂}
    {U_ro U_yes U_no : CaptureSet s}
    (hsub_sum : Subtyp Δ₁ T (.capt C (.sum T₁ T₂)))
    (ih : SemChecksPat Γ₀ w₁ Δ₁ loc₁ T₁ q step Δ₂ loc₂ U_yes U_no) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.inl q) step Δ₂ loc₂ (U_ro ∪ U_yes)
      (if q.isStructural then U_ro else (U_ro ∪ U_no)) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  obtain ⟨_, hsum⟩ := Subtyp.sound hsub_sum henv₁ A_v v hT
  rcases hsum with ⟨u, A_u, rfl, _, hT₁⟩ | ⟨u, _, rfl, _, _⟩
  · have hly : (U_yes.denot γ₀).LiveIn σ :=
      UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes
    have hln : q.isStructural = false → (U_no.denot γ₀).LiveIn σ := fun hns => by
      have hln₀ := hlive_no hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hln₀
      exact UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hln₀
    obtain ⟨fuel, hres⟩ := ih henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT₁ hlive_loc hly hln
    refine ⟨fuel + 1, ?_⟩
    simp only [evalPat]
    rcases hres with ⟨γ₂, σ', τ, hev, henv₂, hdom₂, hsub_step, hpres, heff, hloc₂⟩ |
                    ⟨σ', τ, hev, hpres, heff⟩
    · refine .hit γ₂ σ' τ hev henv₂ hdom₂ hsub_step hpres
        (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff) ?_
      exact UseAuth.Le.trans hloc₂
        (UseAuth.Le.union (UseAuth.Le.union_l _ _)
          (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_r _ _)))
    · cases hst : q.isStructural with
      | true =>
        obtain ⟨hσ, hτ⟩ := evalPat_structural_miss hst hev
        rw [hσ, hτ] at hev
        exact .miss σ [] hev (PreserveLive.refl σ) (StepEffect.refl _ σ)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact .miss σ' τ hev hpres (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff)
  · exact ⟨1, .miss σ [] rfl (PreserveLive.refl σ) (StepEffect.refl _ σ)⟩

theorem ChecksPat.sound_inr {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ C : CaptureSet s₁}
    {T T₁ T₂ : Ty .capt s₁} {q : Pat s s₁ s₂}
    {step : Rename s₁ s₂} {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂}
    {U_ro U_yes U_no : CaptureSet s}
    (hsub_sum : Subtyp Δ₁ T (.capt C (.sum T₁ T₂)))
    (ih : SemChecksPat Γ₀ w₁ Δ₁ loc₁ T₂ q step Δ₂ loc₂ U_yes U_no) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.inr q) step Δ₂ loc₂ (U_ro ∪ U_yes)
      (if q.isStructural then U_ro else (U_ro ∪ U_no)) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  obtain ⟨_, hsum⟩ := Subtyp.sound hsub_sum henv₁ A_v v hT
  rcases hsum with ⟨u, _, rfl, _, _⟩ | ⟨u, A_u, rfl, _, hT₂⟩
  · exact ⟨1, .miss σ [] rfl (PreserveLive.refl σ) (StepEffect.refl _ σ)⟩
  · have hly : (U_yes.denot γ₀).LiveIn σ :=
      UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes
    have hln : q.isStructural = false → (U_no.denot γ₀).LiveIn σ := fun hns => by
      have hln₀ := hlive_no hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hln₀
      exact UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hln₀
    obtain ⟨fuel, hres⟩ := ih henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT₂ hlive_loc hly hln
    refine ⟨fuel + 1, ?_⟩
    simp only [evalPat]
    rcases hres with ⟨γ₂, σ', τ, hev, henv₂, hdom₂, hsub_step, hpres, heff, hloc₂⟩ |
                    ⟨σ', τ, hev, hpres, heff⟩
    · refine .hit γ₂ σ' τ hev henv₂ hdom₂ hsub_step hpres
        (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff) ?_
      exact UseAuth.Le.trans hloc₂
        (UseAuth.Le.union (UseAuth.Le.union_l _ _)
          (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_r _ _)))
    · cases hst : q.isStructural with
      | true =>
        obtain ⟨hσ, hτ⟩ := evalPat_structural_miss hst hev
        rw [hσ, hτ] at hev
        exact .miss σ [] hev (PreserveLive.refl σ) (StepEffect.refl _ σ)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact .miss σ' τ hev hpres (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff)

theorem ChecksPat.sound_pair {s s₁ s₂ s₃ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ C : CaptureSet s₁}
    {T T₁ T₂ : Ty .capt s₁} {p₁ : Pat s s₁ s₂} {p₂ : Pat s s₂ s₃}
    {step₁ : Rename s₁ s₂} {step₂ : Rename s₂ s₃}
    {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂} {Δ₃ : Ctx s₃} {loc₃ : CaptureSet s₃}
    {U_ro U_yes₁ U_no₁ U_yes₂ U_no₂ : CaptureSet s} {mask₁ : BVar s .cvar → Bool}
    (hsub_prod : Subtyp Δ₁ T (.capt C (.prod T₁ T₂)))
    (ih₁ : SemChecksPat Γ₀ w₁ Δ₁ loc₁ T₁ p₁ step₁ Δ₂ loc₂ U_yes₁ U_no₁)
    (ih₂ : SemChecksPat (Γ₀.demoteMask mask₁) (w₁.comp step₁) Δ₂ loc₂ (T₂.rename step₁) p₂
      step₂ Δ₃ loc₃ U_yes₂ U_no₂) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.pair p₁ p₂) (step₁.comp step₂) Δ₃ loc₃
      (U_ro ∪ U_yes₁ ∪ U_yes₂)
      (if (p₁.pair p₂).isStructural then U_ro else (U_ro ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂)) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  obtain ⟨_, v₁, v₂, A₁, A₂, rfl, _, _, hT₁, hT₂⟩ := Subtyp.sound hsub_prod henv₁ A_v v hT
  have hly₁ : (U_yes₁.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)) hlive_yes
  have hly₂ : (U_yes₂.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes
  have hln₁ : p₁.isStructural = false → (U_no₁.denot γ₀).LiveIn σ := fun hns₁ => by
    have hns : (p₁.pair p₂).isStructural = false := by simp [Pat.isStructural, hns₁]
    have hln₀ := hlive_no hns
    simp only [hns, Bool.false_eq_true, ↓reduceIte] at hln₀
    exact UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_r _ _)
        (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))) hln₀
  obtain ⟨fuel₁, hres₁⟩ := ih₁ henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT₁ hlive_loc hly₁ hln₁
  rcases hres₁ with ⟨γ₂, σ₁, τ₁, hev₁, henv₂, hdom₂, hsub_step₁, hpres₁, heff₁, hloc₂⟩ |
                    ⟨σ₁, τ₁, hev₁, hpres₁, heff₁⟩
  · have hT₂_step := (Ty.capt_denot_rename T₂ hsub_step₁ A₂ v₂).mpr hT₂
    have hlive_loc₂ : (loc₂.denot γ₂).LiveIn σ₁ :=
      hpres₁.liveIn (UseAuth.LiveIn.anti hloc₂ (UseAuth.LiveIn.union hlive_loc hly₁))
    have hly₂' : (U_yes₂.denot γ₀).LiveIn σ₁ := hpres₁.liveIn hly₂
    have hln₂' : p₂.isStructural = false → (U_no₂.denot γ₀).LiveIn σ₁ := fun hns₂ => by
      have hns : (p₁.pair p₂).isStructural = false := by simp [Pat.isStructural, hns₂]
      have hln₀ := hlive_no hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hln₀
      exact hpres₁.liveIn (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hln₀)
    obtain ⟨fuel₂, hres₂⟩ := ih₂ (henv₀.demoteMask mask₁) henv₂ (hsub₁.comp hsub_step₁)
      (SepRootsInDom.demoteMask (hpres₁.sepRootsInDom hdom₀) mask₁) hdom₂ hT₂_step hlive_loc₂ hly₂' hln₂'
    have hev₁_m := evalPat_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev₁]; nofun)
    rw [hev₁] at hev₁_m
    refine ⟨max fuel₁ fuel₂ + 1, ?_⟩
    rcases hres₂ with ⟨γ₃, σ₂, τ₂, hev₂, henv₃, hdom₃, hsub_step₂, hpres₂, heff₂, hloc₃⟩ |
                      ⟨σ₂, τ₂, hev₂, hpres₂, heff₂⟩
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      have hyes₁_le : U_yes₁.denot γ₀ ≤ (U_ro ∪ U_yes₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)
      have hyes₂_le : U_yes₂.denot γ₀ ≤ (U_ro ∪ U_yes₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.union_r _ _
      have hloc₂_le : loc₂.denot γ₂ ≤ ((U_ro ∪ U_yes₁ ∪ U_yes₂).denot γ₀) ∪ (loc₁.denot γ₁) :=
        UseAuth.Le.trans hloc₂
          (UseAuth.Le.union (UseAuth.Le.union_r _ _)
            (UseAuth.Le.trans hyes₁_le (UseAuth.Le.union_l _ _)))
      refine .hit γ₃ σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hev₁_m, hev₂_m])
        henv₃ hdom₃ (hsub_step₁.comp hsub_step₂) (hpres₁.trans hpres₂)
        (StepEffect.seq_mono heff₁ heff₂
          (UseAuth.Le.union (UseAuth.Le.trans hyes₁_le (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _))
          (UseAuth.Le.union (UseAuth.Le.trans hyes₂_le (UseAuth.Le.union_l _ _)) hloc₂_le))
        ?_
      exact UseAuth.Le.trans hloc₃
        (UseAuth.Le.union
          (UseAuth.Le.trans hloc₂
            (UseAuth.Le.union (UseAuth.Le.union_l _ _)
              (UseAuth.Le.trans hyes₁_le (UseAuth.Le.union_r _ _))))
          (UseAuth.Le.trans hyes₂_le (UseAuth.Le.union_r _ _)))
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      cases hst : (p₁.pair p₂).isStructural with
      | true =>
        have hst' := hst
        simp only [Pat.isStructural, Bool.and_eq_true] at hst'
        obtain ⟨hσ₁, hτ₁⟩ := evalPat_structural_hit hst'.1 hev₁
        obtain ⟨hσ₂, hτ₂⟩ := evalPat_structural_miss hst'.2 hev₂
        rw [hσ₁, hτ₁] at hev₁_m
        rw [hσ₂, hσ₁, hτ₂] at hev₂_m
        exact .miss σ [] (by simp [evalPat, hev₁_m, hev₂_m])
          (PreserveLive.refl σ) (StepEffect.refl _ σ)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine .miss σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hev₁_m, hev₂_m])
          (hpres₁.trans hpres₂) (StepEffect.seq_mono heff₁ heff₂ ?_ ?_)
        · exact UseAuth.Le.union
            (UseAuth.Le.trans
              (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
              (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)
        · exact UseAuth.Le.union
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
            (UseAuth.Le.trans hloc₂
              (UseAuth.Le.union (UseAuth.Le.union_r _ _)
                (UseAuth.Le.trans
                  (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
                  (UseAuth.Le.union_l _ _))))
  · refine ⟨fuel₁ + 1, ?_⟩
    cases hst : (p₁.pair p₂).isStructural with
    | true =>
      have hs₁ : p₁.isStructural = true := by
        simp only [Pat.isStructural, Bool.and_eq_true] at hst; exact hst.1
      obtain ⟨hσ₁, hτ₁⟩ := evalPat_structural_miss hs₁ hev₁
      rw [hσ₁, hτ₁] at hev₁
      exact .miss σ [] (by simp [evalPat, hev₁]) (PreserveLive.refl σ) (StepEffect.refl _ σ)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine .miss σ₁ τ₁ (by simp [evalPat, hev₁]) hpres₁ (StepEffect.mono ?_ heff₁)
      exact UseAuth.Le.union
        (UseAuth.Le.trans
          (UseAuth.Le.trans (UseAuth.Le.union_r _ _)
            (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)))
          (UseAuth.Le.union_l _ _))
        (UseAuth.Le.union_r _ _)

theorem ChecksPat.sound_linPair {s s₁ s₂ s₃ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ C_lin : CaptureSet s₁}
    {T : Ty .capt s₁} {T₁ T₂ : Ty .capt (s₁,C)}
    {mask_loc : BVar s₁ .cvar → Bool} {mask₁ mask₂ : BVar s .cvar → Bool}
    {U_lin U_ro U_yes₁ U_no₁ U_yes₂ U_no₂ : CaptureSet s}
    {p₁ : Pat s ((s₁,C),C) s₂} {p₂ : Pat s s₂ s₃}
    {step₁ : Rename ((s₁,C),C) s₂} {step₂ : Rename s₂ s₃}
    {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂} {Δ₃ : Ctx s₃} {loc₃ : CaptureSet s₃}
    (hsub_lin : Subtyp Δ₁ T (.capt C_lin (.linProd T₁ T₂)))
    (hcov_loc : DropCover Δ₁ C_lin.applyDrop mask_loc)
    (hsc_lin : Subcapt Δ₁ (C_lin ∪ C_lin.applyDrop) ((U_lin.rename w₁) ∪ loc₁))
    (ih₁ : SemChecksPat (Γ₀.demoteMask mask₁)
      (w₁.comp ((@Rename.succ s₁ .cvar).comp (@Rename.succ (s₁,C) .cvar)))
      (((Δ₁.demoteMask mask_loc).pushCVar .consumable .unbound).pushCVar .consumable .unbound)
      (((loc₁.rename Rename.succ).rename Rename.succ) ∪
        .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
        .cvar (.M .epsilon) .here ∪ .cvar .drop .here)
      (T₁.rename Rename.succ) p₁ step₁ Δ₂ loc₂ U_yes₁ U_no₁)
    (ih₂ : SemChecksPat ((Γ₀.demoteMask mask₁).demoteMask mask₂)
      ((w₁.comp ((@Rename.succ s₁ .cvar).comp (@Rename.succ (s₁,C) .cvar))).comp step₁)
      Δ₂ loc₂ ((T₂.rename (Rename.succ.lift (k := .cvar))).rename step₁) p₂
      step₂ Δ₃ loc₃ U_yes₂ U_no₂) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.linPair p₁ p₂)
      (((@Rename.succ s₁ .cvar).comp (@Rename.succ (s₁,C) .cvar)).comp (step₁.comp step₂))
      Δ₃ loc₃ (U_lin ∪ U_yes₁ ∪ U_yes₂)
      (if (p₁.linPair p₂).isStructural then U_ro else (U_lin ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂)) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  obtain ⟨hAv_le, v₁, v₂, A₁, A₂, B₁, B₂, rfl, hdisj₁₂, hfull₁, hfull₂, hA₁₂, hT₁, hT₂⟩ :=
    Subtyp.sound hsub_lin henv₁ A_v v hT
  have hA₁_le : A₁ ≤ (C_lin.denot γ₁).toCapAuth :=
    CapAuth.Le.trans ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩ (CapAuth.Le.trans hA₁₂ hAv_le)
  have hA₂_le : A₂ ≤ (C_lin.denot γ₁).toCapAuth :=
    CapAuth.Le.trans ⟨fun _ h => Or.inr h, fun _ h => Or.inr h⟩ (CapAuth.Le.trans hA₁₂ hAv_le)
  have hClin_le : (C_lin ∪ C_lin.applyDrop).denot γ₁ ≤ (U_lin.denot γ₀) ∪ (loc₁.denot γ₁) := by
    have h := Subcapt.sound hsc_lin henv₁
    simpa only [CaptureSet.denot_union, CaptureSet.denot_rename hsub₁] using h
  have hly_lin : (U_lin.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)) hlive_yes
  have hly₁ : (U_yes₁.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)) hlive_yes
  have hly₂ : (U_yes₂.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes
  have hClin_live : ((U_lin.denot γ₀) ∪ (loc₁.denot γ₁)).LiveIn σ :=
    UseAuth.LiveIn.union hly_lin hlive_loc
  have hA₁_live : A₁.LiveIn σ := fun l hr =>
    hClin_live l (hClin_le.1 l (.inl (hA₁_le.1 l hr)))
  have hA₂_live : A₂.LiveIn σ := fun l hr =>
    hClin_live l (hClin_le.1 l (.inl (hA₂_le.1 l hr)))
  let γ₁' := γ₁.pushCVar A₁
  let γ₁'' := γ₁'.pushCVar A₂
  have hpack₁ : ∀ l, l < σ.size → A₁.readLocs l → (C_lin.applyDrop.denot γ₁).dropLocs l := by
    intro l _ hr
    simp only [CaptureSet.denot_applyAccess]; exact hA₁_le.2 l (hfull₁ l hr)
  have hpack₂ : ∀ l, l < σ.size → A₂.readLocs l → (C_lin.applyDrop.denot γ₁).dropLocs l := by
    intro l _ hr
    simp only [CaptureSet.denot_applyAccess]; exact hA₂_le.2 l (hfull₂ l hr)
  have henv₁' : EnvDenot ((Δ₁.demoteMask mask_loc).pushCVar .consumable .unbound) γ₁' :=
    (henv₁.demoteMask mask_loc).pushCVar trivial (fun _ => hfull₁)
      (fun _ _ => DropCover.fresh_disjoint hcov_loc henv₁ hdom₁ hpack₁)
  have henv₁'' : EnvDenot (((Δ₁.demoteMask mask_loc).pushCVar .consumable .unbound).pushCVar .consumable .unbound) γ₁'' :=
    henv₁'.pushCVar trivial (fun _ => hfull₂) (fun _ _ c₀ auth₀ hlk₀ hs₀ => by
      rcases Ctx.LookupCVar.peel_pushCVar_unbound hlk₀ with ⟨rfl, _, _⟩ | ⟨c₀', rfl, hlk₀'⟩
      · exact hdisj₁₂.symm
      · exact DropCover.fresh_disjoint hcov_loc henv₁ hdom₁ hpack₂ c₀' auth₀ hlk₀' hs₀)
  have hdom₁'' : SepRootsInDom
      (((Δ₁.demoteMask mask_loc).pushCVar .consumable .unbound).pushCVar .consumable .unbound) γ₁'' σ :=
    SepRootsInDom.pushCVar
      (SepRootsInDom.pushCVar (SepRootsInDom.demoteMask hdom₁ mask_loc)
        (fun _ => CapAuth.liveIn_lt_size hA₁_live))
      (fun _ => CapAuth.liveIn_lt_size hA₂_live)
  have hsub_ss : SemEnv.SubEnv ((@Rename.succ s₁ .cvar).comp (@Rename.succ (s₁,C) .cvar)) γ₁ γ₁'' :=
    (SemEnv.SubEnv.succ_cvar γ₁ A₁).comp (SemEnv.SubEnv.succ_cvar γ₁' A₂)
  let loc' : CaptureSet ((s₁,C),C) :=
    (((loc₁.rename Rename.succ).rename Rename.succ) ∪
      .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
      .cvar (.M .epsilon) .here ∪ .cvar .drop .here)
  have hdrop₁_le : UseAuth.ofAccess .drop A₁ ≤ (U_lin.denot γ₀) ∪ (loc₁.denot γ₁) := by
    refine ⟨fun l hr => hClin_le.1 l (.inl (hA₁_le.1 l hr)),
            fun l hw => hClin_le.2.1 l (.inl (hA₁_le.2 l hw)),
            fun l hd => hClin_le.2.2 l (.inr ?_)⟩
    simp only [CaptureSet.denot_applyAccess]; exact hA₁_le.2 l hd
  have hdrop₂_le : UseAuth.ofAccess .drop A₂ ≤ (U_lin.denot γ₀) ∪ (loc₁.denot γ₁) := by
    refine ⟨fun l hr => hClin_le.1 l (.inl (hA₂_le.1 l hr)),
            fun l hw => hClin_le.2.1 l (.inl (hA₂_le.2 l hw)),
            fun l hd => hClin_le.2.2 l (.inr ?_)⟩
    simp only [CaptureSet.denot_applyAccess]; exact hA₂_le.2 l hd
  have heps₁_le : UseAuth.ofAccess (.M .epsilon) A₁ ≤ (U_lin.denot γ₀) ∪ (loc₁.denot γ₁) :=
    UseAuth.Le.trans (UseAuth.ofAccess_mono Access.Le.drop A₁) hdrop₁_le
  have heps₂_le : UseAuth.ofAccess (.M .epsilon) A₂ ≤ (U_lin.denot γ₀) ∪ (loc₁.denot γ₁) :=
    UseAuth.Le.trans (UseAuth.ofAccess_mono Access.Le.drop A₂) hdrop₂_le
  have hloc'_le : loc'.denot γ₁'' ≤ (loc₁.denot γ₁) ∪ (U_lin.denot γ₀) := by
    have hcomm : (U_lin.denot γ₀) ∪ (loc₁.denot γ₁) ≤ (loc₁.denot γ₁) ∪ (U_lin.denot γ₀) :=
      UseAuth.Le.union (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)
    have hbase : ((loc₁.rename Rename.succ).rename Rename.succ).denot γ₁'' = loc₁.denot γ₁ := by
      rw [CaptureSet.denot_rename (SemEnv.SubEnv.succ_cvar γ₁' A₂),
          CaptureSet.denot_rename (SemEnv.SubEnv.succ_cvar γ₁ A₁)]
    refine UseAuth.Le.union
      (UseAuth.Le.union
        (UseAuth.Le.union
          (UseAuth.Le.union ?_ (UseAuth.Le.trans heps₁_le hcomm))
          (UseAuth.Le.trans hdrop₁_le hcomm))
        (UseAuth.Le.trans heps₂_le hcomm))
      (UseAuth.Le.trans hdrop₂_le hcomm)
    rw [hbase]; exact UseAuth.Le.union_l _ _
  have hlive_loc' : (loc'.denot γ₁'').LiveIn σ :=
    UseAuth.LiveIn.anti hloc'_le (UseAuth.LiveIn.union hlive_loc hly_lin)
  have hT₁_up : (T₁.rename Rename.succ).denot γ₁'' B₁ v₁ :=
    (Ty.capt_denot_rename T₁ (SemEnv.SubEnv.succ_cvar γ₁' A₂) B₁ v₁).mpr hT₁
  have hln₁ : p₁.isStructural = false → (U_no₁.denot γ₀).LiveIn σ := fun hns₁ => by
    have hns : (p₁.linPair p₂).isStructural = false := by simp [Pat.isStructural, hns₁]
    have hln₀ := hlive_no hns
    simp only [hns, Bool.false_eq_true, ↓reduceIte] at hln₀
    exact UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_r _ _)
        (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))) hln₀
  obtain ⟨fuel₁, hres₁⟩ := ih₁ (henv₀.demoteMask mask₁) henv₁'' (hsub₁.comp hsub_ss)
    (hdom₀.demoteMask mask₁) hdom₁'' hT₁_up hlive_loc' hly₁ hln₁
  rcases hres₁ with ⟨γ₂, σ₁, τ₁, hev₁, henv₂, hdom₂, hsub_step₁, hpres₁, heff₁, hloc₂⟩ |
                    ⟨σ₁, τ₁, hev₁, hpres₁, heff₁⟩
  · have hev₁' : evalPat fuel₁ σ γ₀.toValEnv ((γ₁.toValEnv.pushCVar).pushCVar) v₁ p₁ =
        .hit γ₂.toValEnv σ₁ τ₁ := hev₁
    have hT₂_lift : (T₂.rename (Rename.succ.lift (k := .cvar))).denot γ₁'' B₂ v₂ :=
      (Ty.capt_denot_rename T₂ ((SemEnv.SubEnv.succ_cvar γ₁ A₁).lift_cvar A₂) B₂ v₂).mpr hT₂
    have hT₂_step := (Ty.capt_denot_rename _ hsub_step₁ B₂ v₂).mpr hT₂_lift
    have hloc₂_bound : loc₂.denot γ₂ ≤ (loc₁.denot γ₁) ∪ ((U_lin ∪ U_yes₁).denot γ₀) :=
      UseAuth.Le.trans hloc₂
        (UseAuth.Le.union
          (UseAuth.Le.trans hloc'_le
            (UseAuth.Le.union (UseAuth.Le.union_l _ _)
              (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_r _ _))))
          (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_r _ _)))
    have hlive_loc₂ : (loc₂.denot γ₂).LiveIn σ₁ :=
      hpres₁.liveIn (UseAuth.LiveIn.anti hloc₂_bound
        (UseAuth.LiveIn.union hlive_loc (UseAuth.LiveIn.union hly_lin hly₁)))
    have hly₂' : (U_yes₂.denot γ₀).LiveIn σ₁ := hpres₁.liveIn hly₂
    have hln₂' : p₂.isStructural = false → (U_no₂.denot γ₀).LiveIn σ₁ := fun hns₂ => by
      have hns : (p₁.linPair p₂).isStructural = false := by simp [Pat.isStructural, hns₂]
      have hln₀ := hlive_no hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hln₀
      exact hpres₁.liveIn (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hln₀)
    obtain ⟨fuel₂, hres₂⟩ := ih₂ ((henv₀.demoteMask mask₁).demoteMask mask₂) henv₂
      ((hsub₁.comp hsub_ss).comp hsub_step₁)
      (SepRootsInDom.demoteMask (SepRootsInDom.demoteMask (hpres₁.sepRootsInDom hdom₀) mask₁) mask₂)
      hdom₂ hT₂_step hlive_loc₂ hly₂' hln₂'
    have hev₁_m := evalPat_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev₁']; nofun)
    rw [hev₁'] at hev₁_m
    refine ⟨max fuel₁ fuel₂ + 1, ?_⟩
    rcases hres₂ with ⟨γ₃, σ₂, τ₂, hev₂, henv₃, hdom₃, hsub_step₂, hpres₂, heff₂, hloc₃⟩ |
                      ⟨σ₂, τ₂, hev₂, hpres₂, heff₂⟩
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      have hlin_yes : U_lin.denot γ₀ ≤ (U_lin ∪ U_yes₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)
      have hyes₁_yes : U_yes₁.denot γ₀ ≤ (U_lin ∪ U_yes₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)
      have hyes₂_yes : U_yes₂.denot γ₀ ≤ (U_lin ∪ U_yes₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.union_r _ _
      refine .hit γ₃ σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hev₁_m, hev₂_m])
        henv₃ hdom₃ (hsub_ss.comp (hsub_step₁.comp hsub_step₂)) (hpres₁.trans hpres₂)
        (StepEffect.seq_mono heff₁ heff₂ ?_ ?_) ?_
      · exact UseAuth.Le.union
          (UseAuth.Le.trans hyes₁_yes (UseAuth.Le.union_l _ _))
          (UseAuth.Le.trans hloc'_le
            (UseAuth.Le.union (UseAuth.Le.union_r _ _)
              (UseAuth.Le.trans hlin_yes (UseAuth.Le.union_l _ _))))
      · exact UseAuth.Le.union
          (UseAuth.Le.trans hyes₂_yes (UseAuth.Le.union_l _ _))
          (UseAuth.Le.trans hloc₂_bound
            (UseAuth.Le.union (UseAuth.Le.union_r _ _)
              (UseAuth.Le.union
                (UseAuth.Le.trans hlin_yes (UseAuth.Le.union_l _ _))
                (UseAuth.Le.trans hyes₁_yes (UseAuth.Le.union_l _ _)))))
      · exact UseAuth.Le.trans hloc₃
          (UseAuth.Le.union
            (UseAuth.Le.trans hloc₂_bound
              (UseAuth.Le.union (UseAuth.Le.union_l _ _)
                (UseAuth.Le.union
                  (UseAuth.Le.trans hlin_yes (UseAuth.Le.union_r _ _))
                  (UseAuth.Le.trans hyes₁_yes (UseAuth.Le.union_r _ _)))))
            (UseAuth.Le.trans hyes₂_yes (UseAuth.Le.union_r _ _)))
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      cases hst : (p₁.linPair p₂).isStructural with
      | true =>
        have hst' := hst
        simp only [Pat.isStructural, Bool.and_eq_true] at hst'
        obtain ⟨hσ₁, hτ₁⟩ := evalPat_structural_hit hst'.1 hev₁'
        obtain ⟨hσ₂, hτ₂⟩ := evalPat_structural_miss hst'.2 hev₂
        rw [hσ₁, hτ₁] at hev₁_m
        rw [hσ₂, hσ₁, hτ₂] at hev₂_m
        exact .miss σ [] (by simp [evalPat, hev₁_m, hev₂_m])
          (PreserveLive.refl σ) (StepEffect.refl _ σ)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlin_no : U_lin.denot γ₀ ≤ (U_lin ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂).denot γ₀ :=
          UseAuth.Le.trans (UseAuth.Le.union_l _ _)
            (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
        have hyes₁_no : U_yes₁.denot γ₀ ≤ (U_lin ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂).denot γ₀ :=
          UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)
        have hno₂_no : U_no₂.denot γ₀ ≤ (U_lin ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂).denot γ₀ :=
          UseAuth.Le.union_r _ _
        refine .miss σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hev₁_m, hev₂_m])
          (hpres₁.trans hpres₂) (StepEffect.seq_mono heff₁ heff₂ ?_ ?_)
        · exact UseAuth.Le.union
            (UseAuth.Le.trans hyes₁_no (UseAuth.Le.union_l _ _))
            (UseAuth.Le.trans hloc'_le
              (UseAuth.Le.union (UseAuth.Le.union_r _ _)
                (UseAuth.Le.trans hlin_no (UseAuth.Le.union_l _ _))))
        · exact UseAuth.Le.union
            (UseAuth.Le.trans hno₂_no (UseAuth.Le.union_l _ _))
            (UseAuth.Le.trans hloc₂_bound
              (UseAuth.Le.union (UseAuth.Le.union_r _ _)
                (UseAuth.Le.union
                  (UseAuth.Le.trans hlin_no (UseAuth.Le.union_l _ _))
                  (UseAuth.Le.trans hyes₁_no (UseAuth.Le.union_l _ _)))))
  · have hev₁' : evalPat fuel₁ σ γ₀.toValEnv ((γ₁.toValEnv.pushCVar).pushCVar) v₁ p₁ =
        .miss σ₁ τ₁ := hev₁
    refine ⟨fuel₁ + 1, ?_⟩
    cases hst : (p₁.linPair p₂).isStructural with
    | true =>
      have hs₁ : p₁.isStructural = true := by
        simp only [Pat.isStructural, Bool.and_eq_true] at hst; exact hst.1
      obtain ⟨hσ₁, hτ₁⟩ := evalPat_structural_miss hs₁ hev₁'
      rw [hσ₁, hτ₁] at hev₁'
      exact .miss σ [] (by simp [evalPat, hev₁']) (PreserveLive.refl σ) (StepEffect.refl _ σ)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlin_in_no : U_lin.denot γ₀ ≤ (U_lin ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂).denot γ₀ :=
        UseAuth.Le.trans (UseAuth.Le.union_l _ _)
          (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
      have hno₁_in_no : U_no₁.denot γ₀ ≤ (U_lin ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂).denot γ₀ :=
        UseAuth.Le.trans (UseAuth.Le.union_r _ _)
          (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
      refine .miss σ₁ τ₁ (by simp [evalPat, hev₁']) hpres₁ (StepEffect.mono ?_ heff₁)
      exact UseAuth.Le.union
        (UseAuth.Le.trans hno₁_in_no (UseAuth.Le.union_l _ _))
        (UseAuth.Le.trans hloc'_le
          (UseAuth.Le.union (UseAuth.Le.union_r _ _)
            (UseAuth.Le.trans hlin_in_no (UseAuth.Le.union_l _ _))))

theorem ChecksPat.sound_alt_structural {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ : CaptureSet s₁}
    {T : Ty .capt s₁} {p₁ p₂ : Pat s s₁ s₂}
    {step : Rename s₁ s₂} {Δ₂_a Δ₂_b Δ₂ : Ctx s₂} {loc₂_a loc₂_b loc₂ : CaptureSet s₂}
    {U_yes₁ U_no₁ U_yes₂ U_no₂ : CaptureSet s}
    (hst₁ : p₁.isStructural = true)
    (hjoin_a : CtxJoinLe Δ₂_a Δ₂) (hjoin_b : CtxJoinLe Δ₂_b Δ₂)
    (hloc_a : Subcapt Δ₂_a loc₂ loc₂_a) (hloc_b : Subcapt Δ₂_b loc₂ loc₂_b)
    (ih₁ : SemChecksPat Γ₀ w₁ Δ₁ loc₁ T p₁ step Δ₂_a loc₂_a U_yes₁ U_no₁)
    (ih₂ : SemChecksPat Γ₀ w₁ Δ₁ loc₁ T p₂ step Δ₂_b loc₂_b U_yes₂ U_no₂) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.alt p₁ p₂) step Δ₂ loc₂
      (U_yes₁ ∪ U_no₁ ∪ U_yes₂) (U_no₁ ∪ U_no₂) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  have hly₁ : (U_yes₁.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)) hlive_yes
  have hly₂ : (U_yes₂.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes
  obtain ⟨fuel₁, hres₁⟩ := ih₁ henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hly₁
    (fun hns₁ => by rw [hst₁] at hns₁; cases hns₁)
  rcases hres₁ with ⟨γ₂, σ₁, τ₁, hev₁, henv₂_a, hdom₂_a, hsub_step, hpres₁, heff₁, hloc₂_a⟩ |
                    ⟨σ₁, τ₁, hev₁, _, _⟩
  · obtain ⟨henv₂, hdom₂⟩ := CtxJoinLe.sound hjoin_a henv₂_a hdom₂_a
    have hyes₁_le : U_yes₁.denot γ₀ ≤ (U_yes₁ ∪ U_no₁ ∪ U_yes₂).denot γ₀ :=
      UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)
    exact ⟨fuel₁ + 1, .hit γ₂ σ₁ τ₁ (by simp [evalPat, hev₁]) henv₂ hdom₂ hsub_step hpres₁
      (StepEffect.mono
        (UseAuth.Le.union (UseAuth.Le.trans hyes₁_le (UseAuth.Le.union_l _ _))
          (UseAuth.Le.union_r _ _)) heff₁)
      (UseAuth.Le.trans (Subcapt.sound hloc_a henv₂_a)
        (UseAuth.Le.trans hloc₂_a
          (UseAuth.Le.union (UseAuth.Le.union_l _ _)
            (UseAuth.Le.trans hyes₁_le (UseAuth.Le.union_r _ _)))))⟩
  · obtain ⟨hσ₁, hτ₁⟩ := evalPat_structural_miss hst₁ hev₁
    rw [hσ₁, hτ₁] at hev₁
    have hln₂ : p₂.isStructural = false → (U_no₂.denot γ₀).LiveIn σ := fun hns₂ => by
      have hns : (p₁.alt p₂).isStructural = false := by simp [Pat.isStructural, hst₁, hns₂]
      exact UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) (hlive_no hns)
    obtain ⟨fuel₂, hres₂⟩ := ih₂ henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hly₂ hln₂
    have hev₁_m := evalPat_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev₁]; nofun)
    rw [hev₁] at hev₁_m
    refine ⟨max fuel₁ fuel₂ + 1, ?_⟩
    rcases hres₂ with ⟨γ₂, σ₂, τ₂, hev₂, henv₂_b, hdom₂_b, hsub_step, hpres₂, heff₂, hloc₂_b⟩ |
                      ⟨σ₂, τ₂, hev₂, hpres₂, heff₂⟩
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      obtain ⟨henv₂, hdom₂⟩ := CtxJoinLe.sound hjoin_b henv₂_b hdom₂_b
      have hyes₂_le : U_yes₂.denot γ₀ ≤ (U_yes₁ ∪ U_no₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.union_r _ _
      exact .hit γ₂ σ₂ τ₂ (by simp [evalPat, hev₁_m, hev₂_m]) henv₂ hdom₂ hsub_step hpres₂
        (StepEffect.mono
          (UseAuth.Le.union (UseAuth.Le.trans hyes₂_le (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)) heff₂)
        (UseAuth.Le.trans (Subcapt.sound hloc_b henv₂_b)
          (UseAuth.Le.trans hloc₂_b
            (UseAuth.Le.union (UseAuth.Le.union_l _ _)
              (UseAuth.Le.trans hyes₂_le (UseAuth.Le.union_r _ _)))))
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      exact .miss σ₂ τ₂ (by simp [evalPat, hev₁_m, hev₂_m]) hpres₂
        (StepEffect.mono
          (UseAuth.Le.union
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)) heff₂)

theorem ChecksPat.sound_alt_general {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ : CaptureSet s₁}
    {T : Ty .capt s₁} {p₁ p₂ : Pat s s₁ s₂}
    {step : Rename s₁ s₂} {Δ₂_a Δ₂_b Δ₂ : Ctx s₂} {loc₂_a loc₂_b loc₂ : CaptureSet s₂}
    {U_yes₁ U_no₁ U_yes₂ U_no₂ : CaptureSet s} {mask₁ : BVar s .cvar → Bool}
    (hjoin_a : CtxJoinLe Δ₂_a Δ₂) (hjoin_b : CtxJoinLe Δ₂_b Δ₂)
    (hloc_a : Subcapt Δ₂_a loc₂ loc₂_a) (hloc_b : Subcapt Δ₂_b loc₂ loc₂_b)
    (ih₁ : SemChecksPat Γ₀ w₁ Δ₁ loc₁ T p₁ step Δ₂_a loc₂_a U_yes₁ U_no₁)
    (ih₂ : SemChecksPat (Γ₀.demoteMask mask₁) w₁ Δ₁ loc₁ T p₂ step Δ₂_b loc₂_b U_yes₂ U_no₂) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.alt p₁ p₂) step Δ₂ loc₂
      (U_yes₁ ∪ U_no₁ ∪ U_yes₂) (U_yes₁ ∪ U_no₁ ∪ U_no₂) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  have hly₁ : (U_yes₁.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)) hlive_yes
  have hly₂ : (U_yes₂.denot γ₀).LiveIn σ :=
    UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes
  have hln₁ : p₁.isStructural = false → (U_no₁.denot γ₀).LiveIn σ := fun _ =>
    UseAuth.LiveIn.anti
      (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)) hlive_yes
  obtain ⟨fuel₁, hres₁⟩ := ih₁ henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hly₁ hln₁
  rcases hres₁ with ⟨γ₂, σ₁, τ₁, hev₁, henv₂_a, hdom₂_a, hsub_step, hpres₁, heff₁, hloc₂_a⟩ |
                    ⟨σ₁, τ₁, hev₁, hpres₁, heff₁⟩
  · obtain ⟨henv₂, hdom₂⟩ := CtxJoinLe.sound hjoin_a henv₂_a hdom₂_a
    have hyes₁_le : U_yes₁.denot γ₀ ≤ (U_yes₁ ∪ U_no₁ ∪ U_yes₂).denot γ₀ :=
      UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)
    exact ⟨fuel₁ + 1, .hit γ₂ σ₁ τ₁ (by simp [evalPat, hev₁]) henv₂ hdom₂ hsub_step hpres₁
      (StepEffect.mono
        (UseAuth.Le.union (UseAuth.Le.trans hyes₁_le (UseAuth.Le.union_l _ _))
          (UseAuth.Le.union_r _ _)) heff₁)
      (UseAuth.Le.trans (Subcapt.sound hloc_a henv₂_a)
        (UseAuth.Le.trans hloc₂_a
          (UseAuth.Le.union (UseAuth.Le.union_l _ _)
            (UseAuth.Le.trans hyes₁_le (UseAuth.Le.union_r _ _)))))⟩
  · have hln₂' : p₂.isStructural = false → (U_no₂.denot γ₀).LiveIn σ₁ := fun hns₂ => by
      have hns : (p₁.alt p₂).isStructural = false := by simp [Pat.isStructural, hns₂]
      exact hpres₁.liveIn (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) (hlive_no hns))
    obtain ⟨fuel₂, hres₂⟩ := ih₂ (henv₀.demoteMask mask₁) henv₁ hsub₁
      (SepRootsInDom.demoteMask (hpres₁.sepRootsInDom hdom₀) mask₁)
      (hpres₁.sepRootsInDom hdom₁) hT
      (hpres₁.liveIn hlive_loc) (hpres₁.liveIn hly₂) hln₂'
    have hev₁_m := evalPat_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev₁]; nofun)
    rw [hev₁] at hev₁_m
    refine ⟨max fuel₁ fuel₂ + 1, ?_⟩
    rcases hres₂ with ⟨γ₂, σ₂, τ₂, hev₂, henv₂_b, hdom₂_b, hsub_step, hpres₂, heff₂, hloc₂_b⟩ |
                      ⟨σ₂, τ₂, hev₂, hpres₂, heff₂⟩
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      obtain ⟨henv₂, hdom₂⟩ := CtxJoinLe.sound hjoin_b henv₂_b hdom₂_b
      have hno₁_yes : U_no₁.denot γ₀ ≤ (U_yes₁ ∪ U_no₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)
      have hyes₂_yes : U_yes₂.denot γ₀ ≤ (U_yes₁ ∪ U_no₁ ∪ U_yes₂).denot γ₀ :=
        UseAuth.Le.union_r _ _
      exact .hit γ₂ σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hev₁_m, hev₂_m])
        henv₂ hdom₂ hsub_step (hpres₁.trans hpres₂)
        (StepEffect.seq_mono heff₁ heff₂
          (UseAuth.Le.union (UseAuth.Le.trans hno₁_yes (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _))
          (UseAuth.Le.union (UseAuth.Le.trans hyes₂_yes (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)))
        (UseAuth.Le.trans (Subcapt.sound hloc_b henv₂_b)
          (UseAuth.Le.trans hloc₂_b
            (UseAuth.Le.union (UseAuth.Le.union_l _ _)
              (UseAuth.Le.trans hyes₂_yes (UseAuth.Le.union_r _ _)))))
    · have hev₂_m := evalPat_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
      rw [hev₂] at hev₂_m
      have hno₁_le : U_no₁.denot γ₀ ≤ (U_yes₁ ∪ U_no₁ ∪ U_no₂).denot γ₀ :=
        UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)
      have hno₂_le : U_no₂.denot γ₀ ≤ (U_yes₁ ∪ U_no₁ ∪ U_no₂).denot γ₀ :=
        UseAuth.Le.union_r _ _
      exact .miss σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hev₁_m, hev₂_m])
        (hpres₁.trans hpres₂)
        (StepEffect.seq_mono heff₁ heff₂
          (UseAuth.Le.union (UseAuth.Le.trans hno₁_le (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _))
          (UseAuth.Le.union (UseAuth.Le.trans hno₂_le (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)))

theorem ChecksPat.sound_view_dep {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ : CaptureSet s₁}
    {T : Ty .capt s₁} {f z : BVar s .var}
    {C_f : CaptureSet s} {T_param T_z : Ty .capt s}
    {D_res : CaptureSet (s,x)} {T_fail T_ok : Ty .capt (s,x)}
    {q : Pat s s₁ s₂} {step : Rename s₁ s₂} {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂}
    {U_yes U_no : CaptureSet s}
    (hlk_f : Γ₀.LookupVar f (.capt C_f (.arrow T_param (.typ (.capt D_res (.sum T_fail T_ok))))))
    (hsub_T : Subtyp Δ₁ T ((T_z.refineCaptureSet (.var (.M .epsilon) z)).rename w₁))
    (hsub_param : Subtyp Γ₀ (T_z.refineCaptureSet (.var (.M .epsilon) z)) T_param)
    (ih : SemChecksPat Γ₀ w₁ Δ₁ loc₁ ((T_ok.subst (Subst.openVar z)).rename w₁) q
      step Δ₂ loc₂ U_yes U_no) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.view f q) step Δ₂ loc₂
      (.var (.M .epsilon) f ∪ .var (.M .epsilon) z ∪ U_yes)
      (.var (.M .epsilon) f ∪ .var (.M .epsilon) z ∪ U_no) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  obtain ⟨_, s_f, ρ_f, body, A₀, hvf, hA₀_le, hcall⟩ := henv₀.vars_ok hlk_f
  rw [SemEnv.lookupVar_fst] at hvf
  have hT_z₀ := (Ty.capt_denot_rename _ hsub₁ A_v v).mp (Subtyp.sound hsub_T henv₁ A_v v hT)
  have hT_z_exact : (T_z.refineCaptureSet (.var (.M .epsilon) z)).denot γ₀ (γ₀.lookupVar z).2 v := by
    cases T_z with
    | capt _ S_z => exact ⟨CapAuth.Le.refl _, ShapeDenot.mono hT_z₀.1 hT_z₀.2⟩
  have hT_param := Subtyp.sound hsub_param henv₀ (γ₀.lookupVar z).2 v hT_z_exact
  have hUcall_le : UseAuth.ofAccess (.M .epsilon) (A₀ ∪ (γ₀.lookupVar z).2) ≤
      ((.var (.M .epsilon) f ∪ .var (.M .epsilon) z : CaptureSet s).denot γ₀) :=
    ⟨fun l hr => hr.elim (fun h => .inl (hA₀_le.1 l h)) .inr,
     fun l hw => hw.elim (fun h => .inl (hA₀_le.2 l h)) .inr,
     fun _ hd => False.elim hd⟩
  have hlive_fz := UseAuth.LiveIn.anti (UseAuth.Le.union_l _ _) hlive_yes
  obtain ⟨fuel_f, vr, σ₁, τ₁, hev_f, heff_f, A_vr, _, hsum⟩ :=
    hcall σ v (γ₀.lookupVar z).2 hT_param (UseAuth.LiveIn.anti hUcall_le hlive_fz)
  have hpres_f : PreserveLive σ σ₁ :=
    PreserveLive.of_stepEffect_noDrop heff_f (fun _ hd => hd)
  rcases hsum with ⟨_, _, rfl, _, _⟩ | ⟨u, A_u, rfl, _, hT_ok⟩
  · exact ⟨fuel_f + 1, .miss σ₁ τ₁ (by simp [evalPat, hvf, hev_f]) hpres_f
      (StepEffect.mono
        (UseAuth.Le.trans hUcall_le
          (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))) heff_f)⟩
  · have hT_ok_sub := (Ty.denot_subst (sort := .capt) T_ok (SemSubst.openVar_val γ₀ z v) A_u u).mpr hT_ok
    have hT_ok_w := (Ty.capt_denot_rename _ hsub₁ A_u u).mpr hT_ok_sub
    have hly_sub := hpres_f.liveIn (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes)
    have hln_sub : q.isStructural = false → (U_no.denot γ₀).LiveIn σ₁ := fun _ =>
      hpres_f.liveIn (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) (hlive_no rfl))
    obtain ⟨fuel_q, hres_q⟩ := ih henv₀ henv₁ hsub₁
      (hpres_f.sepRootsInDom hdom₀) (hpres_f.sepRootsInDom hdom₁)
      hT_ok_w (hpres_f.liveIn hlive_loc) hly_sub hln_sub
    have hev_f_m := eval_mono (Nat.le_max_left fuel_f fuel_q) (by rw [hev_f]; nofun)
    rw [hev_f] at hev_f_m
    refine ⟨max fuel_f fuel_q + 1, ?_⟩
    rcases hres_q with ⟨γ₂, σ₂, τ₂, hev_q, henv₂, hdom₂, hsub_step, hpres_q, heff_q, hloc₂⟩ |
                       ⟨σ₂, τ₂, hev_q, hpres_q, heff_q⟩
    · have hev_q_m := evalPat_mono (Nat.le_max_right fuel_f fuel_q) (by rw [hev_q]; nofun)
      rw [hev_q] at hev_q_m
      exact .hit γ₂ σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hvf, hev_f_m, hev_q_m])
        henv₂ hdom₂ hsub_step (hpres_f.trans hpres_q)
        (StepEffect.seq_mono heff_f heff_q
          (UseAuth.Le.trans hUcall_le
            (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)))
          (UseAuth.Le.union
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)))
        (UseAuth.Le.trans hloc₂
          (UseAuth.Le.union (UseAuth.Le.union_l _ _)
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_r _ _))))
    · have hev_q_m := evalPat_mono (Nat.le_max_right fuel_f fuel_q) (by rw [hev_q]; nofun)
      rw [hev_q] at hev_q_m
      exact .miss σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hvf, hev_f_m, hev_q_m])
        (hpres_f.trans hpres_q)
        (StepEffect.seq_mono heff_f heff_q
          (UseAuth.Le.trans hUcall_le
            (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)))
          (UseAuth.Le.union
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)))

theorem ChecksPat.sound_view_val {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ : CaptureSet s₁}
    {T : Ty .capt s₁} {f : BVar s .var}
    {C_f U_arg : CaptureSet s} {T_param T_ok₀ : Ty .capt s}
    {D_res : CaptureSet (s,x)} {T_fail : Ty .capt (s,x)}
    {q : Pat s s₁ s₂} {step : Rename s₁ s₂} {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂}
    {U_yes U_no : CaptureSet s}
    (hlk_f : Γ₀.LookupVar f (.capt C_f (.arrow T_param (.typ (.capt D_res (.sum T_fail (T_ok₀.rename Rename.succ)))))))
    (hsub_T : Subtyp Δ₁ T (T_param.rename w₁))
    (hsc_arg : Subcapt Δ₁ T.captureSet ((U_arg.rename w₁) ∪ loc₁))
    (ih : SemChecksPat Γ₀ w₁ Δ₁ loc₁ (T_ok₀.rename w₁) q step Δ₂ loc₂ U_yes U_no) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T (.view f q) step Δ₂ loc₂
      (.var (.M .epsilon) f ∪ U_arg ∪ U_yes)
      (.var (.M .epsilon) f ∪ U_arg ∪ U_no) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  obtain ⟨_, s_f, ρ_f, body, A₀, hvf, hA₀_le, hcall⟩ := henv₀.vars_ok hlk_f
  rw [SemEnv.lookupVar_fst] at hvf
  have hT_param := (Ty.capt_denot_rename T_param hsub₁ A_v v).mp (Subtyp.sound hsub_T henv₁ A_v v hT)
  have hAv_le : A_v ≤ ((U_arg.denot γ₀) ∪ (loc₁.denot γ₁)).toCapAuth := by
    have h₁ := CaptDenot.le_captureSet hT
    have h₂ := (Subcapt.sound hsc_arg henv₁).toCapAuth
    simp only [CaptureSet.denot_union, CaptureSet.denot_rename hsub₁] at h₂
    exact CapAuth.Le.trans h₁ h₂
  have hUcall_le : UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_v) ≤
      (((.var (.M .epsilon) f ∪ U_arg : CaptureSet s).denot γ₀) ∪ (loc₁.denot γ₁)) :=
    ⟨fun l hr => hr.elim
       (fun h => .inl (.inl (hA₀_le.1 l h)))
       (fun h => (hAv_le.1 l h).elim (fun ha => .inl (.inr ha)) .inr),
     fun l hw => hw.elim
       (fun h => .inl (.inl (hA₀_le.2 l h)))
       (fun h => (hAv_le.2 l h).elim (fun ha => .inl (.inr ha)) .inr),
     fun _ hd => False.elim hd⟩
  have hlive_call : (UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_v)).LiveIn σ :=
    UseAuth.LiveIn.anti hUcall_le
      (UseAuth.LiveIn.union (UseAuth.LiveIn.anti (UseAuth.Le.union_l _ _) hlive_yes) hlive_loc)
  obtain ⟨fuel_f, vr, σ₁, τ₁, hev_f, heff_f, A_vr, _, hsum⟩ :=
    hcall σ v A_v hT_param hlive_call
  have hpres_f : PreserveLive σ σ₁ :=
    PreserveLive.of_stepEffect_noDrop heff_f (fun _ hd => hd)
  rcases hsum with ⟨_, _, rfl, _, _⟩ | ⟨u, A_u, rfl, _, hT_ok⟩
  · exact ⟨fuel_f + 1, .miss σ₁ τ₁ (by simp [evalPat, hvf, hev_f]) hpres_f
      (StepEffect.mono
        (UseAuth.Le.trans hUcall_le
          (UseAuth.Le.union
            (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _))) heff_f)⟩
  · have hT_ok₀ := (Ty.capt_denot_rename T_ok₀ (SemEnv.SubEnv.succ_var γ₀ v A_v) A_u u).mp hT_ok
    have hT_ok_w := (Ty.capt_denot_rename T_ok₀ hsub₁ A_u u).mpr hT_ok₀
    have hly_sub := hpres_f.liveIn (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes)
    have hln_sub : q.isStructural = false → (U_no.denot γ₀).LiveIn σ₁ := fun _ =>
      hpres_f.liveIn (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) (hlive_no rfl))
    obtain ⟨fuel_q, hres_q⟩ := ih henv₀ henv₁ hsub₁
      (hpres_f.sepRootsInDom hdom₀) (hpres_f.sepRootsInDom hdom₁)
      hT_ok_w (hpres_f.liveIn hlive_loc) hly_sub hln_sub
    have hev_f_m := eval_mono (Nat.le_max_left fuel_f fuel_q) (by rw [hev_f]; nofun)
    rw [hev_f] at hev_f_m
    refine ⟨max fuel_f fuel_q + 1, ?_⟩
    rcases hres_q with ⟨γ₂, σ₂, τ₂, hev_q, henv₂, hdom₂, hsub_step, hpres_q, heff_q, hloc₂⟩ |
                       ⟨σ₂, τ₂, hev_q, hpres_q, heff_q⟩
    · have hev_q_m := evalPat_mono (Nat.le_max_right fuel_f fuel_q) (by rw [hev_q]; nofun)
      rw [hev_q] at hev_q_m
      exact .hit γ₂ σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hvf, hev_f_m, hev_q_m])
        henv₂ hdom₂ hsub_step (hpres_f.trans hpres_q)
        (StepEffect.seq_mono heff_f heff_q
          (UseAuth.Le.trans hUcall_le
            (UseAuth.Le.union
              (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
              (UseAuth.Le.union_r _ _)))
          (UseAuth.Le.union
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)))
        (UseAuth.Le.trans hloc₂
          (UseAuth.Le.union (UseAuth.Le.union_l _ _)
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_r _ _))))
    · have hev_q_m := evalPat_mono (Nat.le_max_right fuel_f fuel_q) (by rw [hev_q]; nofun)
      rw [hev_q] at hev_q_m
      exact .miss σ₂ (τ₁ ++ τ₂) (by simp [evalPat, hvf, hev_f_m, hev_q_m])
        (hpres_f.trans hpres_q)
        (StepEffect.seq_mono heff_f heff_q
          (UseAuth.Le.trans hUcall_le
            (UseAuth.Le.union
              (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
              (UseAuth.Le.union_r _ _)))
          (UseAuth.Le.union
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _))
            (UseAuth.Le.union_r _ _)))

theorem ChecksPat.sound_typed {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ C : CaptureSet s₁}
    {S S' : Ty .shape s₁} {κ : DataTag} {q : Pat s s₁ s₂}
    {step : Rename s₁ s₂} {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂}
    {U_ro U_yes U_no : CaptureSet s}
    (href : TagRefine S κ S')
    (ih : SemChecksPat Γ₀ w₁ Δ₁ loc₁ (.capt C S') q step Δ₂ loc₂ U_yes U_no) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ (.capt C S) (.typed κ q) step Δ₂ loc₂
      (U_ro ∪ U_yes) (U_ro ∪ U_no) := by
  intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
  by_cases htag : v.hasTag κ = true
  · have hT' : (Ty.capt C S').denot γ₁ A_v v := ⟨hT.1, TagRefine.sound href htag hT.2⟩
    obtain ⟨fuel, hres⟩ := ih henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT' hlive_loc
      (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes)
      (fun hns => UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) (hlive_no hns))
    refine ⟨fuel + 1, ?_⟩
    rcases hres with ⟨γ₂, σ', τ, hev, henv₂, hdom₂, hsub_step, hpres, heff, hloc₂⟩ |
                    ⟨σ', τ, hev, hpres, heff⟩
    · exact .hit γ₂ σ' τ (by simp [evalPat, htag, hev]) henv₂ hdom₂ hsub_step hpres
        (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff)
        (UseAuth.Le.trans hloc₂
          (UseAuth.Le.union (UseAuth.Le.union_l _ _)
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_r _ _))))
    · exact .miss σ' τ (by simp [evalPat, htag, hev]) hpres
        (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff)
  · have htag_f : v.hasTag κ = false := Bool.eq_false_iff.mpr htag
    exact ⟨1, .miss σ [] (by simp [evalPat, htag_f])
      (PreserveLive.refl σ) (StepEffect.refl _ σ)⟩

/-- **Two-Exit Pattern Soundness Theorem:**
    Every `ChecksPat`-typed pattern evaluates in finite fuel to either a valid
    `.hit` or a valid `.miss`, never `.error`. -/
theorem ChecksPat.sound {s s₁ s₂ : Sig}
    {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ : CaptureSet s₁}
    {T : Ty .capt s₁} {p : Pat s s₁ s₂}
    {step : Rename s₁ s₂} {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂}
    {U_yes U_no : CaptureSet s} {mask : BVar s .cvar → Bool}
    (hpat : ChecksPat Γ₀ w₁ Δ₁ loc₁ T p step Δ₂ loc₂ U_yes U_no mask) :
    SemChecksPat Γ₀ w₁ Δ₁ loc₁ T p step Δ₂ loc₂ U_yes U_no := by
  induction hpat with
  | wild =>
    intro γ₀ γ₁ σ v _ _ henv₁ _ _ hdom₁ _ _ _ _
    exact ⟨1, .hit γ₁ σ [] rfl henv₁ hdom₁ (SemEnv.SubEnv.id γ₁)
      (PreserveLive.refl σ) (StepEffect.refl _ σ) (UseAuth.Le.union_l _ _)⟩
  | litBool _ _ _ =>
    intro γ₀ γ₁ σ v _ _ henv₁ _ _ hdom₁ _ _ _ _
    refine ⟨1, ?_⟩
    simp only [evalPat]
    split
    · exact .hit γ₁ σ [] rfl henv₁ hdom₁ (SemEnv.SubEnv.id γ₁)
        (PreserveLive.refl σ) (StepEffect.refl _ σ) (UseAuth.Le.union_l _ _)
    · exact .miss σ [] rfl (PreserveLive.refl σ) (StepEffect.refl _ σ)
  | litNat _ _ _ =>
    intro γ₀ γ₁ σ v _ _ henv₁ _ _ hdom₁ _ _ _ _
    refine ⟨1, ?_⟩
    simp only [evalPat]
    split
    · exact .hit γ₁ σ [] rfl henv₁ hdom₁ (SemEnv.SubEnv.id γ₁)
        (PreserveLive.refl σ) (StepEffect.refl _ σ) (UseAuth.Le.union_l _ _)
    · exact .miss σ [] rfl (PreserveLive.refl σ) (StepEffect.refl _ σ)
  | stable _ _ _ _ =>
    intro γ₀ γ₁ σ v _ _ henv₁ _ _ hdom₁ _ _ _ _
    refine ⟨1, ?_⟩
    simp only [evalPat]
    split
    · exact .hit γ₁ σ [] rfl henv₁ hdom₁ (SemEnv.SubEnv.id γ₁)
        (PreserveLive.refl σ) (StepEffect.refl _ σ) (UseAuth.Le.union_l _ _)
    · exact .miss σ [] rfl (PreserveLive.refl σ) (StepEffect.refl _ σ)
  | bind _ hsub_bind ih =>
    intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
    obtain ⟨fuel, hres⟩ := ih henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
    refine ⟨fuel + 1, ?_⟩
    rcases hres with ⟨γ₂, σ', τ, hev, henv₂, hdom₂, hsub_step, hpres, heff, hloc₂⟩ |
                    ⟨σ', τ, hev, hpres, heff⟩
    · have hT_step := (Ty.capt_denot_rename _ hsub_step A_v v).mpr hT
      have hT_bind := Subtyp.sound hsub_bind henv₂ A_v v hT_step
      exact .hit (γ₂.pushVar v A_v) σ' τ (by simp [evalPat, hev]; rfl)
        (henv₂.pushVar hT_bind) hdom₂.pushVar
        (hsub_step.comp (SemEnv.SubEnv.succ_var γ₂ v A_v))
        hpres heff (by rw [CaptureSet.denot_rename (SemEnv.SubEnv.succ_var γ₂ v A_v)]; exact hloc₂)
    · exact .miss σ' τ (by simp [evalPat, hev]) hpres heff
  | unbox hsub_box _ _ _ _ ih =>
    intro γ₀ γ₁ σ v A_v henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT hlive_loc hlive_yes hlive_no
    obtain ⟨_, u, A_u, rfl, hT_u⟩ := Subtyp.sound hsub_box henv₁ A_v v hT
    obtain ⟨fuel, hres⟩ := ih henv₀ henv₁ hsub₁ hdom₀ hdom₁ hT_u hlive_loc
      (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive_yes)
      (fun hns => UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) (hlive_no hns))
    refine ⟨fuel + 1, ?_⟩
    rcases hres with ⟨γ₂, σ', τ, hev, henv₂, hdom₂, hsub_step, hpres, heff, hloc₂⟩ |
                    ⟨σ', τ, hev, hpres, heff⟩
    · exact .hit γ₂ σ' τ (by simp [evalPat, hev]) henv₂ hdom₂ hsub_step hpres
        (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff)
        (UseAuth.Le.trans hloc₂
          (UseAuth.Le.union (UseAuth.Le.union_l _ _)
            (UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_r _ _))))
    · exact .miss σ' τ (by simp [evalPat, hev]) hpres
        (StepEffect.mono (UseAuth.le_union_swap_l _ _ _) heff)
  | typed href _ _ _ _ ih => exact sound_typed href ih
  | inl hsub_sum _ _ _ _ ih => exact sound_inl hsub_sum ih
  | inr hsub_sum _ _ _ _ ih => exact sound_inr hsub_sum ih
  | pair hsub_prod _ _ _ _ _ _ _ ih₁ ih₂ => exact sound_pair hsub_prod ih₁ ih₂
  | linPair hsub_lin _ hcov_loc _ hsc_lin _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact sound_linPair hsub_lin hcov_loc hsc_lin ih₁ ih₂
  | alt_structural hst₁ _ _ hja hjb hla hlb ih₁ ih₂ =>
    exact sound_alt_structural hst₁ hja hjb hla hlb ih₁ ih₂
  | alt_general _ _ _ _ _ hja hjb hla hlb ih₁ ih₂ =>
    exact sound_alt_general hja hjb hla hlb ih₁ ih₂
  | view_dep hlk_f _ hsub_T hsub_param _ _ ih =>
    exact sound_view_dep hlk_f hsub_T hsub_param ih
  | view_val hlk_f hsub_T hsc_arg _ _ _ ih =>
    exact sound_view_val hlk_f hsub_T hsc_arg ih

/-! ### Standalone Rule Soundness Lemmas for `HasType.fundamental` -/

theorem HasType.fundamental_mkLinPair {s : Sig} {Γ : Ctx s}
    {T₁ T₂ : Ty .capt (s,C)} {C₁ C₂ : CaptureSet s} {x y : BVar s .var}
    (hcons₁ : ConsumableCap Γ C₁) (hcons₂ : ConsumableCap Γ C₂)
    (hdisj : DisjointCap Γ C₁ C₂)
    (ih₁ : SemTyped {} Γ (.var x) (.typ (T₁.subst (Subst.openCVar C₁))))
    (ih₂ : SemTyped {} Γ (.var y) (.typ (T₂.subst (Subst.openCVar C₂)))) :
    SemTyped (C₁ ∪ C₂ ∪ C₁.applyDrop ∪ C₂.applyDrop) Γ (.mkLinPair x y)
      (.exi (.capt (.cvar (.M .epsilon) .here)
        (.linProd (T₁.rename (Rename.succ.lift (k := .cvar)))
                  (T₂.rename (Rename.succ.lift (k := .cvar)))))) := by
  intro γ henv σ hdom hlive
  obtain ⟨B₁, hT₁_sub⟩ := ExpDenot.var_inv (ih₁ γ henv) hdom
  obtain ⟨B₂, hT₂_sub⟩ := ExpDenot.var_inv (ih₂ γ henv) hdom
  let A₁ := (C₁.denot γ).toCapAuth
  let A₂ := (C₂.denot γ).toCapAuth
  let A_c := A₁ ∪ A₂
  have hT₁ := (Ty.denot_subst (sort := .capt) T₁ (SemSubst.openCVar γ hcons₁.isAccessOnly) B₁ _).mp hT₁_sub
  have hT₂ := (Ty.denot_subst (sort := .capt) T₂ (SemSubst.openCVar γ hcons₂.isAccessOnly) B₂ _).mp hT₂_sub
  have hT₁_up := (Ty.capt_denot_rename T₁ ((SemEnv.SubEnv.succ_cvar γ A_c).lift_cvar A₁) B₁ _).mpr hT₁
  have hT₂_up := (Ty.capt_denot_rename T₂ ((SemEnv.SubEnv.succ_cvar γ A_c).lift_cvar A₂) B₂ _).mpr hT₂
  have hf₁ := ConsumableCap.sound_full hcons₁ henv
  have hf₂ := ConsumableCap.sound_full hcons₂ henv
  exact ⟨1, .linPair _ _, σ, [], rfl, StepEffect.refl _ σ, A_c, A_c,
    CapAuth.IsFull.union hf₁ hf₂,
    fun l hr => hr.elim
      (fun h₁ => hlive l (.inl (.inl (.inl h₁))))
      (fun h₂ => hlive l (.inl (.inl (.inr h₂)))),
    fun l _ hr => hr.elim
      (fun h₁ => .inl (.inr (ConsumableCap.read_to_drop hcons₁ henv h₁)))
      (fun h₂ => .inr (ConsumableCap.read_to_drop hcons₂ henv h₂)),
    CapAuth.Le.refl _, _, _, A₁, A₂, B₁, B₂, rfl,
    DisjointCap.sound hdisj henv, hf₁, hf₂, CapAuth.Le.refl _, hT₁_up, hT₂_up⟩

theorem HasType.fundamental_drop {s : Sig} {Γ : Ctx s} {x : BVar s .var} {C : CaptureSet s}
    (hlk : Γ.LookupVar x (.capt C .cell)) (hcons : ConsumableCap Γ C) :
    SemTyped (.var (.M .epsilon) x ∪ C ∪ C.applyDrop) Γ (.drop x) (.typ (.pure .unit)) := by
  intro γ henv σ _ hlive
  obtain ⟨hA_le, l, hloc, hw_x⟩ := henv.vars_ok hlk
  rw [SemEnv.lookupVar_fst] at hloc
  have hr_C : (C.denot γ).readLocs l := (C.denot γ).w_sub_r l (hA_le.2 l hw_x)
  have hd : ((.var (.M .epsilon) x ∪ C ∪ C.applyDrop : CaptureSet s).denot γ).dropLocs l :=
    .inr (ConsumableCap.read_to_drop hcons henv hr_C)
  obtain ⟨m, hlk_σ⟩ := hlive l (.inl (.inr hr_C))
  have hd_op : σ.drop l = some ⟨σ.cells.set l .dead⟩ :=
    Store.drop_eq_some_iff.mpr ⟨⟨m, hlk_σ⟩, rfl⟩
  refine ⟨1, .unit, _, [.drop l], ?_, StepEffect.of_drop hd_op hd, {}, CapAuth.Le.refl _, rfl⟩
  simp [eval, hloc, hd_op]

theorem HasType.fundamental_abs {s : Sig} {Γ : Ctx s} {C : CaptureSet s}
    {keep : BVar s .cvar → Bool} {T₁ : Ty .capt s} {body : Exp (s,x)} {E₂ : Ty .exi (s,x)}
    (hacc : C.isAccessOnly = true)
    (hkeep : ∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C)
    (ih : SemTyped (C.rename Rename.succ ∪ .var (.M .epsilon) .here)
      ((Γ.demoteMask (fun c => !keep c)).pushVar T₁) body E₂) :
    SemTyped {} Γ (.abs body) (.typ (.capt C (.arrow T₁ E₂))) := by
  intro γ henv σ _ _
  let A₀ := (C.denot γ).toCapAuth
  have hA₀_eq : UseAuth.ofAccess (.M .epsilon) A₀ = C.denot γ :=
    UseAuth.ofAccess_toCapAuth_eq (.M .epsilon) (C.denot γ)
      (CaptureSet.denot_isAccessOnly_no_drop γ hacc)
  refine ⟨1, .clos γ.toValEnv body, σ, [], rfl, StepEffect.refl _ σ, A₀, CapAuth.Le.refl _,
    _, γ.toValEnv, body, A₀, rfl, CapAuth.Le.refl _, fun σ_c v_arg A_arg hT₁ hlive_call => ?_⟩
  have hC_live : (C.denot γ).LiveIn σ_c := fun l hr =>
    hlive_call l (.inl (by rw [← hA₀_eq] at hr; exact hr))
  have henv_body := (henv.demoteMask (fun c => !keep c)).pushVar hT₁
  have hdom_body : SepRootsInDom ((Γ.demoteMask (fun c => !keep c)).pushVar T₁)
      (γ.pushVar v_arg A_arg) σ_c :=
    SepRootsInDom.pushVar (closure_sepRootsInDom henv hkeep hC_live)
  have hU_eq : ((C.rename Rename.succ ∪ .var (.M .epsilon) .here).denot
      (γ.pushVar v_arg A_arg)) ≤ UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_arg) := by
    have hc_ren := CaptureSet.denot_rename (SemEnv.SubEnv.succ_var γ v_arg A_arg) C
    refine ⟨fun l hr => hr.elim (fun hc => .inl (by rw [hc_ren] at hc; exact hc)) .inr,
            fun l hw => hw.elim (fun hc => .inl (by rw [hc_ren] at hc; exact hc)) .inr,
            fun l hd => hd.elim
              (fun hc => by rw [hc_ren] at hc; exact False.elim (CaptureSet.denot_isAccessOnly_no_drop γ hacc l hc))
              False.elim⟩
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    ih (γ.pushVar v_arg A_arg) henv_body σ_c hdom_body (UseAuth.LiveIn.anti hU_eq hlive_call)
  exact ⟨fuel, vr, σ', τ, hev, StepEffect.mono hU_eq heff, ExiDenot.mono_use hU_eq hex⟩

theorem HasType.fundamental_consumer {s : Sig} {Γ : Ctx s} {C : CaptureSet s}
    {keep : BVar s .cvar → Bool} {T₁ : Ty .capt (s,C)}
    {body : Exp ((s,C),x)} {E₂ : Ty .exi s}
    (hacc : C.isAccessOnly = true)
    (hkeep : ∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C)
    (ih : SemTyped
      (((C.rename Rename.succ).rename Rename.succ) ∪
        .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
        .var (.M .epsilon) .here)
      (((Γ.demoteMask (fun c => !keep c)).pushCVar .consumable .unbound).pushVar T₁) body
      ((E₂.rename Rename.succ).rename Rename.succ)) :
    SemTyped {} Γ (.consumer body) (.typ (.capt C (.consumer T₁ E₂))) := by
  intro γ henv σ _ _
  let A₀ := (C.denot γ).toCapAuth
  have hA₀_eq : UseAuth.ofAccess (.M .epsilon) A₀ = C.denot γ :=
    UseAuth.ofAccess_toCapAuth_eq (.M .epsilon) (C.denot γ)
      (CaptureSet.denot_isAccessOnly_no_drop γ hacc)
  refine ⟨1, .consumer γ.toValEnv body, σ, [], rfl, StepEffect.refl _ σ, A₀, CapAuth.Le.refl _,
    _, γ.toValEnv, body, A₀, rfl, CapAuth.Le.refl _,
    fun σ_c v_arg A_c B_arg hfull_c hdisj_c hT₁ hlive_call => ?_⟩
  have hC_live : (C.denot γ).LiveIn σ_c := fun l hr =>
    hlive_call l (.inl (.inl (by rw [← hA₀_eq] at hr; exact hr)))
  have hAc_live : A_c.LiveIn σ_c := fun l hr => hlive_call l (.inr hr)
  have henv_c := (henv.demoteMask (fun c => !keep c)).pushCVar (auth := .consumable) (B := .unbound)
    trivial (fun _ => hfull_c) (fun _ _ => closure_disjoint_keep henv hkeep hdisj_c)
  have henv_body := henv_c.pushVar hT₁
  have hdom_body : SepRootsInDom
      (((Γ.demoteMask (fun c => !keep c)).pushCVar .consumable .unbound).pushVar T₁)
      ((γ.pushCVar A_c).pushVar v_arg B_arg) σ_c :=
    SepRootsInDom.pushVar
      (SepRootsInDom.pushCVar (closure_sepRootsInDom henv hkeep hC_live)
        (fun _ => CapAuth.liveIn_lt_size hAc_live))
  let γ_body := (γ.pushCVar A_c).pushVar v_arg B_arg
  have hU_le : ((((C.rename Rename.succ).rename Rename.succ) ∪
      .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
      .var (.M .epsilon) .here).denot γ_body) ≤
      ((UseAuth.ofAccess (.M .epsilon) (A₀ ∪ B_arg)) ∪ (UseAuth.ofAccess .drop A_c)) := by
    have hc_ren : ((C.rename Rename.succ).rename Rename.succ).denot γ_body = C.denot γ := by
      rw [CaptureSet.denot_rename (SemEnv.SubEnv.succ_var _ v_arg B_arg),
          CaptureSet.denot_rename (SemEnv.SubEnv.succ_cvar γ A_c)]
    refine UseAuth.Le.union
      (UseAuth.Le.union (UseAuth.Le.union ?_ ?_) (UseAuth.Le.union_r _ _))
      ⟨fun _ h => .inl (.inr h), fun _ h => .inl (.inr h), fun _ h => False.elim h⟩
    · rw [hc_ren, ← hA₀_eq]
      exact ⟨fun _ h => .inl (.inl h), fun _ h => .inl (.inl h), fun _ h => False.elim h⟩
    · exact UseAuth.Le.trans (UseAuth.ofAccess_mono Access.Le.drop A_c) (UseAuth.Le.union_r _ _)
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    ih γ_body henv_body σ_c hdom_body (UseAuth.LiveIn.anti hU_le hlive_call)
  have hex₁ := (Ty.exi_denot_rename (E₂.rename Rename.succ)
    (SemEnv.SubEnv.succ_var (γ.pushCVar A_c) v_arg B_arg) σ_c _ σ' vr).mp hex
  have hex₀ := (Ty.exi_denot_rename E₂ (SemEnv.SubEnv.succ_cvar γ A_c) σ_c _ σ' vr).mp hex₁
  exact ⟨fuel, vr, σ', τ, hev, StepEffect.mono hU_le heff, ExiDenot.mono_use hU_le hex₀⟩

theorem HasType.fundamental_tabs {s : Sig} {Γ : Ctx s} {C : CaptureSet s}
    {keep : BVar s .cvar → Bool} {S₁ : Ty .shape s} {body : Exp (s,X)} {E₂ : Ty .exi (s,X)}
    (hacc : C.isAccessOnly = true)
    (hkeep : ∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C)
    (ih : SemTyped (C.rename Rename.succ)
      ((Γ.demoteMask (fun c => !keep c)).pushTVar S₁) body E₂) :
    SemTyped {} Γ (.tabs body) (.typ (.capt C (.poly S₁ E₂))) := by
  intro γ henv σ _ _
  let A₀ := (C.denot γ).toCapAuth
  have hA₀_eq : UseAuth.ofAccess (.M .epsilon) A₀ = C.denot γ :=
    UseAuth.ofAccess_toCapAuth_eq (.M .epsilon) (C.denot γ)
      (CaptureSet.denot_isAccessOnly_no_drop γ hacc)
  refine ⟨1, .tclos γ.toValEnv body, σ, [], rfl, StepEffect.refl _ σ, A₀, CapAuth.Le.refl _,
    _, γ.toValEnv, body, A₀, rfl, CapAuth.Le.refl _, fun σ_c P hP hlive_call => ?_⟩
  have hC_live : (C.denot γ).LiveIn σ_c := by rwa [← hA₀_eq]
  have henv_body := (henv.demoteMask (fun c => !keep c)).pushTVar hP
  have hdom_body : SepRootsInDom ((Γ.demoteMask (fun c => !keep c)).pushTVar S₁)
      (γ.pushTVar P) σ_c :=
    SepRootsInDom.pushTVar (closure_sepRootsInDom henv hkeep hC_live)
  have hU_eq : (C.rename Rename.succ).denot (γ.pushTVar P) = UseAuth.ofAccess (.M .epsilon) A₀ := by
    rw [CaptureSet.denot_rename (SemEnv.SubEnv.succ_tvar γ P), hA₀_eq]
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    ih (γ.pushTVar P) henv_body σ_c hdom_body (by rw [hU_eq]; exact hlive_call)
  rw [hU_eq] at heff hex
  exact ⟨fuel, vr, σ', τ, hev, heff, hex⟩

theorem HasType.fundamental_cabs {s : Sig} {Γ : Ctx s} {C : CaptureSet s}
    {keep : BVar s .cvar → Bool} {a : ParamAuth} {B : CaptureBound s}
    {body : Exp (s,C)} {E₂ : Ty .exi (s,C)}
    (hacc : C.isAccessOnly = true)
    (hkeep : ∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C)
    (ih : SemTyped (C.rename Rename.succ ∪ .cvar (.M .epsilon) .here)
      ((Γ.demoteMask (fun c => !keep c)).pushCVar (Authority.ofParam a) B) body E₂) :
    SemTyped {} Γ (.cabs body) (.typ (.capt C (.cpoly a B E₂))) := by
  intro γ henv σ _ _
  let A₀ := (C.denot γ).toCapAuth
  have hA₀_eq : UseAuth.ofAccess (.M .epsilon) A₀ = C.denot γ :=
    UseAuth.ofAccess_toCapAuth_eq (.M .epsilon) (C.denot γ)
      (CaptureSet.denot_isAccessOnly_no_drop γ hacc)
  refine ⟨1, .cclos γ.toValEnv body, σ, [], rfl, StepEffect.refl _ σ, A₀, CapAuth.Le.refl _,
    _, γ.toValEnv, body, A₀, rfl, CapAuth.Le.refl _,
    fun σ_c A_c hB hexcl hlive_call => ?_⟩
  have hC_live : (C.denot γ).LiveIn σ_c := fun l hr =>
    hlive_call l (.inl (by rw [← hA₀_eq] at hr; exact hr))
  have hAc_live : A_c.LiveIn σ_c := fun l hr => hlive_call l (.inr hr)
  have henv_body := (henv.demoteMask (fun c => !keep c)).pushCVar (auth := Authority.ofParam a)
    hB (fun hc => by cases a <;> cases hc)
    (fun hsep _ => by
      cases a with
      | shared => cases hsep
      | exclusive => exact closure_disjoint_keep henv hkeep (hexcl rfl))
  have hdom_body : SepRootsInDom
      ((Γ.demoteMask (fun c => !keep c)).pushCVar (Authority.ofParam a) B)
      (γ.pushCVar A_c) σ_c :=
    SepRootsInDom.pushCVar (closure_sepRootsInDom henv hkeep hC_live)
      (fun _ => CapAuth.liveIn_lt_size hAc_live)
  have hU_le : ((C.rename Rename.succ ∪ .cvar (.M .epsilon) .here).denot (γ.pushCVar A_c)) ≤
      UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_c) := by
    have hc_ren := CaptureSet.denot_rename (SemEnv.SubEnv.succ_cvar γ A_c) C
    refine ⟨fun l hr => hr.elim (fun hc => .inl (by rw [hc_ren] at hc; exact hc)) .inr,
            fun l hw => hw.elim (fun hc => .inl (by rw [hc_ren] at hc; exact hc)) .inr,
            fun l hd => hd.elim
              (fun hc => by rw [hc_ren] at hc; exact False.elim (CaptureSet.denot_isAccessOnly_no_drop γ hacc l hc))
              False.elim⟩
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    ih (γ.pushCVar A_c) henv_body σ_c hdom_body (UseAuth.LiveIn.anti hU_le hlive_call)
  exact ⟨fuel, vr, σ', τ, hev, StepEffect.mono hU_le heff, ExiDenot.mono_use hU_le hex⟩

theorem HasType.fundamental_app {s : Sig} {Γ : Ctx s} {f x : BVar s .var}
    {T₁ T_x : Ty .capt s} {E₂ : Ty .exi (s,x)}
    (hlk_x : Γ.LookupVar x T_x)
    (hsub_x : Subtyp Γ (T_x.refineCaptureSet (.var (.M .epsilon) x)) T₁)
    (ih_f : SemTyped {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.arrow T₁ E₂)))) :
    SemTyped (.var (.M .epsilon) f ∪ .var (.M .epsilon) x) Γ (.app f x)
      (E₂.subst (Subst.openVar x)) := by
  intro γ henv σ hdom hlive
  obtain ⟨A_f, hAf_le, s_f, ρ_f, body, A₀, hvf, hA₀_le, hcall⟩ :=
    ExpDenot.var_inv (ih_f γ henv) hdom
  have hA₀_f : A₀ ≤ (γ.lookupVar f).2 := CapAuth.Le.trans hA₀_le hAf_le
  have hTx_ref := Ty.refineCaptureSet_self (henv.vars_ok hlk_x)
  have hT₁ := Subtyp.sound hsub_x henv (γ.lookupVar x).2 (γ.lookupVar x).1 hTx_ref
  have hUcall_le : UseAuth.ofAccess (.M .epsilon) (A₀ ∪ (γ.lookupVar x).2) ≤
      ((.var (.M .epsilon) f ∪ .var (.M .epsilon) x : CaptureSet s).denot γ) :=
    ⟨fun l hr => hr.elim (fun h => .inl (hA₀_f.1 l h)) .inr,
     fun l hw => hw.elim (fun h => .inl (hA₀_f.2 l h)) .inr,
     fun _ hd => False.elim hd⟩
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    hcall σ (γ.lookupVar x).1 (γ.lookupVar x).2 hT₁ (UseAuth.LiveIn.anti hUcall_le hlive)
  have hex_sub := (Ty.denot_subst (sort := .exi) E₂ (SemSubst.openVar γ x) σ _ σ' vr).mpr hex
  refine ⟨fuel + 1, vr, σ', τ, ?_, StepEffect.mono hUcall_le heff,
    ExiDenot.mono_use hUcall_le hex_sub⟩
  simp [eval, hvf, SemEnv.lookupVar_fst] at hev ⊢
  exact hev

theorem HasType.fundamental_consumerApp {s : Sig} {Γ : Ctx s} {f x : BVar s .var}
    {C_arg : CaptureSet s} {T₁ : Ty .capt (s,C)} {T_x : Ty .capt s} {E₂ : Ty .exi s}
    (hcons : ConsumableCap Γ C_arg)
    (hdisj : DisjointCap Γ C_arg (.var (.M .epsilon) f))
    (hlk_x : Γ.LookupVar x T_x)
    (hsub_x : Subtyp Γ (T_x.refineCaptureSet (.var (.M .epsilon) x)) (T₁.subst (Subst.openCVar C_arg)))
    (ih_f : SemTyped {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.consumer T₁ E₂)))) :
    SemTyped (.var (.M .epsilon) f ∪ .var (.M .epsilon) x ∪ C_arg ∪ C_arg.applyDrop)
      Γ (.consumerApp f x) E₂ := by
  intro γ henv σ hdom hlive
  obtain ⟨A_f, hAf_le, s_f, ρ_f, body, A₀, hvf, hA₀_le, hcall⟩ :=
    ExpDenot.var_inv (ih_f γ henv) hdom
  have hA₀_f : A₀ ≤ (γ.lookupVar f).2 := CapAuth.Le.trans hA₀_le hAf_le
  let A_c := (C_arg.denot γ).toCapAuth
  have hTx_ref := Ty.refineCaptureSet_self (henv.vars_ok hlk_x)
  have hT₁_sub := Subtyp.sound hsub_x henv (γ.lookupVar x).2 (γ.lookupVar x).1 hTx_ref
  have hT₁ := (Ty.denot_subst (sort := .capt) T₁
    (SemSubst.openCVar γ hcons.isAccessOnly) (γ.lookupVar x).2 (γ.lookupVar x).1).mp hT₁_sub
  have hdisj_c : CapAuth.Disjoint A_c A₀ := by
    have hd := DisjointCap.sound hdisj henv
    exact fun l hAc hA₀ => hd l hAc (hA₀_f.1 l hA₀)
  have hfull_c : A_c.IsFull := ConsumableCap.sound_full hcons henv
  have hUcall_le : ((UseAuth.ofAccess (.M .epsilon) (A₀ ∪ (γ.lookupVar x).2)) ∪
      (UseAuth.ofAccess .drop A_c)) ≤
      ((.var (.M .epsilon) f ∪ .var (.M .epsilon) x ∪ C_arg ∪ C_arg.applyDrop : CaptureSet s).denot γ) :=
    UseAuth.Le.union
      ⟨fun l hr => hr.elim (fun h => .inl (.inl (.inl (hA₀_f.1 l h)))) (fun h => .inl (.inl (.inr h))),
       fun l hw => hw.elim (fun h => .inl (.inl (.inl (hA₀_f.2 l h)))) (fun h => .inl (.inl (.inr h))),
       fun _ hd => False.elim hd⟩
      ⟨fun l hr => .inl (.inr hr),
       fun l hw => .inl (.inr hw),
       fun l hd => .inr (by simp only [CaptureSet.denot_applyAccess]; exact hd)⟩
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    hcall σ (γ.lookupVar x).1 A_c (γ.lookupVar x).2 hfull_c hdisj_c hT₁
      (UseAuth.LiveIn.anti hUcall_le hlive)
  refine ⟨fuel + 1, vr, σ', τ, ?_, StepEffect.mono hUcall_le heff,
    ExiDenot.mono_use hUcall_le hex⟩
  simp [eval, hvf, SemEnv.lookupVar_fst] at hev ⊢
  exact hev

theorem HasType.fundamental_tapp {s : Sig} {Γ : Ctx s} {f : BVar s .var}
    {S S₁ : Ty .shape s} {E₂ : Ty .exi (s,X)}
    (hsub_S : Subtyp Γ S S₁)
    (ih_f : SemTyped {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.poly S₁ E₂)))) :
    SemTyped (.var (.M .epsilon) f) Γ (.tapp f S) (E₂.subst (Subst.openTVar S)) := by
  intro γ henv σ hdom hlive
  obtain ⟨A_f, hAf_le, s_f, ρ_f, body, A₀, hvf, hA₀_le, hcall⟩ :=
    ExpDenot.var_inv (ih_f γ henv) hdom
  have hA₀_f : A₀ ≤ (γ.lookupVar f).2 := CapAuth.Le.trans hA₀_le hAf_le
  have hUcall_le : UseAuth.ofAccess (.M .epsilon) A₀ ≤ ((.var (.M .epsilon) f : CaptureSet s).denot γ) :=
    ⟨hA₀_f.1, hA₀_f.2, fun _ hd => False.elim hd⟩
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    hcall σ (ShapeDenot.toPreDenot γ S)
      (fun A_p v_p hp => Subtyp.sound hsub_S henv A_p v_p hp)
      (UseAuth.LiveIn.anti hUcall_le hlive)
  have hex_sub := (Ty.denot_subst (sort := .exi) E₂ (SemSubst.openTVar γ S) σ _ σ' vr).mpr hex
  refine ⟨fuel + 1, vr, σ', τ, ?_, StepEffect.mono hUcall_le heff,
    ExiDenot.mono_use hUcall_le hex_sub⟩
  simp [eval, hvf] at hev ⊢
  exact hev

theorem HasType.fundamental_capp_shared {s : Sig} {Γ : Ctx s} {f : BVar s .var}
    {B : CaptureBound s} {D : CaptureSet s} {E₂ : Ty .exi (s,C)}
    (hacc : D.isAccessOnly = true)
    (hsub_B : Subbound Γ (.bound D) B)
    (ih_f : SemTyped {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.cpoly .shared B E₂)))) :
    SemTyped (.var (.M .epsilon) f ∪ D) Γ (.capp f D) (E₂.subst (Subst.openCVar D)) := by
  intro γ henv σ hdom hlive
  obtain ⟨A_f, hAf_le, s_f, ρ_f, body, A₀, hvf, hA₀_le, hcall⟩ :=
    ExpDenot.var_inv (ih_f γ henv) hdom
  have hA₀_f : A₀ ≤ (γ.lookupVar f).2 := CapAuth.Le.trans hA₀_le hAf_le
  let A_c := (D.denot γ).toCapAuth
  have hB : B.Allows γ A_c := Subbound.sound hsub_B henv (CapAuth.Le.refl _)
  have hUcall_le : UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_c) ≤
      ((.var (.M .epsilon) f ∪ D : CaptureSet s).denot γ) :=
    ⟨fun l hr => hr.elim (fun h => .inl (hA₀_f.1 l h)) .inr,
     fun l hw => hw.elim (fun h => .inl (hA₀_f.2 l h)) .inr,
     fun _ hd => False.elim hd⟩
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    hcall σ A_c hB (by nofun) (UseAuth.LiveIn.anti hUcall_le hlive)
  have hex_sub := (Ty.denot_subst (sort := .exi) E₂ (SemSubst.openCVar γ hacc) σ _ σ' vr).mpr hex
  refine ⟨fuel + 1, vr, σ', τ, ?_, StepEffect.mono hUcall_le heff,
    ExiDenot.mono_use hUcall_le hex_sub⟩
  simp [eval, hvf] at hev ⊢
  exact hev

theorem HasType.fundamental_capp_exclusive {s : Sig} {Γ : Ctx s} {f : BVar s .var}
    {B : CaptureBound s} {D : CaptureSet s} {E₂ : Ty .exi (s,C)}
    (hexcl_D : ExclusiveCap Γ D)
    (hdisj : DisjointCap Γ D (.var (.M .epsilon) f))
    (hsub_B : Subbound Γ (.bound D) B)
    (ih_f : SemTyped {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.cpoly .exclusive B E₂)))) :
    SemTyped (.var (.M .epsilon) f ∪ D) Γ (.capp f D) (E₂.subst (Subst.openCVar D)) := by
  intro γ henv σ hdom hlive
  obtain ⟨A_f, hAf_le, s_f, ρ_f, body, A₀, hvf, hA₀_le, hcall⟩ :=
    ExpDenot.var_inv (ih_f γ henv) hdom
  have hA₀_f : A₀ ≤ (γ.lookupVar f).2 := CapAuth.Le.trans hA₀_le hAf_le
  let A_c := (D.denot γ).toCapAuth
  have hB : B.Allows γ A_c := Subbound.sound hsub_B henv (CapAuth.Le.refl _)
  have hdisj_c : CapAuth.Disjoint A_c A₀ := by
    have hd := DisjointCap.sound hdisj henv
    exact fun l hAc hA₀ => hd l hAc (hA₀_f.1 l hA₀)
  have hUcall_le : UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_c) ≤
      ((.var (.M .epsilon) f ∪ D : CaptureSet s).denot γ) :=
    ⟨fun l hr => hr.elim (fun h => .inl (hA₀_f.1 l h)) .inr,
     fun l hw => hw.elim (fun h => .inl (hA₀_f.2 l h)) .inr,
     fun _ hd => False.elim hd⟩
  obtain ⟨fuel, vr, σ', τ, hev, heff, hex⟩ :=
    hcall σ A_c hB (fun _ => hdisj_c) (UseAuth.LiveIn.anti hUcall_le hlive)
  have hex_sub := (Ty.denot_subst (sort := .exi) E₂
    (SemSubst.openCVar γ hexcl_D.isAccessOnly) σ _ σ' vr).mpr hex
  refine ⟨fuel + 1, vr, σ', τ, ?_, StepEffect.mono hUcall_le heff,
    ExiDenot.mono_use hUcall_le hex_sub⟩
  simp [eval, hvf] at hev ⊢
  exact hev

theorem HasType.fundamental_pack {s : Sig} {Γ : Ctx s} {C : CaptureSet s}
    {x : BVar s .var} {T : Ty .capt (s,C)}
    (hcons : ConsumableCap Γ C)
    (ih_x : SemTyped {} Γ (.var x) (.typ (T.subst (Subst.openCVar C)))) :
    SemTyped (C ∪ C.applyDrop) Γ (.pack C x) (.exi T) := by
  intro γ henv σ hdom hlive
  obtain ⟨A_v, hT_sub⟩ := ExpDenot.var_inv (ih_x γ henv) hdom
  let A_c := (C.denot γ).toCapAuth
  have hT := (Ty.denot_subst (sort := .capt) T
    (SemSubst.openCVar γ hcons.isAccessOnly) A_v _).mp hT_sub
  exact ⟨1, γ.toValEnv.lookupVar x, σ, [], rfl, StepEffect.refl _ σ,
    A_c, A_v, ConsumableCap.sound_full hcons henv,
    fun l hr => hlive l (.inl hr),
    fun l _ hr => .inr (ConsumableCap.read_to_drop hcons henv hr), hT⟩

theorem HasType.fundamental_letin {s : Sig} {Γ : Ctx s}
    {U₁ U₂ : CaptureSet s} {mask : BVar s .cvar → Bool}
    {e₁ : Exp s} {T : Ty .capt s} {e₂ : Exp (s,x)} {E : Ty .exi s}
    (hseq : SeqComp Γ U₁ mask U₂)
    (ih₁ : SemTyped U₁ Γ e₁ (.typ T))
    (ih₂ : SemTyped (U₂.rename Rename.succ) ((Γ.demoteMask mask).pushVar T) e₂ (E.rename Rename.succ)) :
    SemTyped (U₁ ∪ U₂) Γ (.letin e₁ e₂) E := by
  intro γ henv σ₀ hdom₀ hlive
  have hlive₁ := UseAuth.LiveIn.anti (UseAuth.Le.union_l _ _) hlive
  have hlive₂ := UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive
  obtain ⟨fuel₁, v₁, σ₁, τ₁, hev₁, heff₁, A₁, hT₁⟩ := ih₁ γ henv σ₀ hdom₀ hlive₁
  have hlive₂' := SeqComp.live_after hseq henv hlive₂ heff₁
  have henv' := (henv.demoteMask mask).pushVar hT₁
  have hdom₁ : SepRootsInDom ((Γ.demoteMask mask).pushVar T) (γ.pushVar v₁ A₁) σ₁ :=
    SepRootsInDom.pushVar (SepRootsInDom.demoteMask (hdom₀.mono_store heff₁.size_le) mask)
  have hU₂_ren : (U₂.rename Rename.succ).denot (γ.pushVar v₁ A₁) = U₂.denot γ :=
    CaptureSet.denot_rename (SemEnv.SubEnv.succ_var γ v₁ A₁) U₂
  obtain ⟨fuel₂, v₂, σ₂, τ₂, hev₂, heff₂, hex₂⟩ :=
    ih₂ (γ.pushVar v₁ A₁) henv' σ₁ hdom₁ (by rw [hU₂_ren]; exact hlive₂')
  rw [hU₂_ren] at heff₂ hex₂
  have hex₂_base := (Ty.exi_denot_rename E (SemEnv.SubEnv.succ_var γ v₁ A₁) σ₁ _ σ₂ v₂).mp hex₂
  have hev₁_m := eval_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev₁]; nofun)
  have hev₂_m := eval_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
  rw [hev₁] at hev₁_m; rw [hev₂] at hev₂_m
  refine ⟨max fuel₁ fuel₂ + 1, v₂, σ₂, τ₁ ++ τ₂, ?_,
    StepEffect.seq_mono heff₁ heff₂ (UseAuth.Le.union_l _ _) (UseAuth.Le.union_r _ _),
    ExiDenot.seq_store heff₁.size_le (fun _ _ hd => .inr hd) hex₂_base⟩
  dsimp only [SemEnv.toValEnv] at hev₂_m
  simp [eval, hev₁_m, hev₂_m]

theorem HasType.fundamental_unpack {s : Sig} {Γ : Ctx s}
    {U₁ U₂ : CaptureSet s} {mask : BVar s .cvar → Bool}
    {e₁ : Exp s} {T : Ty .capt (s,C)} {e₂ : Exp ((s,C),x)} {E : Ty .exi s}
    (hseq : SeqComp Γ U₁ mask U₂)
    (ih₁ : SemTyped U₁ Γ e₁ (.exi T))
    (ih₂ : SemTyped
      (((U₂.rename Rename.succ).rename Rename.succ) ∪
        .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here))
      (((Γ.demoteMask mask).pushCVar .consumable .unbound).pushVar T) e₂
      ((E.rename Rename.succ).rename Rename.succ)) :
    SemTyped (U₁ ∪ U₂) Γ (.unpack e₁ e₂) E := by
  intro γ henv σ₀ hdom₀ hlive
  have hlive₁ := UseAuth.LiveIn.anti (UseAuth.Le.union_l _ _) hlive
  have hlive₂ := UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive
  obtain ⟨fuel₁, v₁, σ₁, τ₁, hev₁, heff₁, A_c, A_v, hfull_c, hlive_c, hpack, hT₁⟩ :=
    ih₁ γ henv σ₀ hdom₀ hlive₁
  have hlive₂' := SeqComp.live_after hseq henv hlive₂ heff₁
  have henv_c := (henv.demoteMask mask).pushCVar (auth := .consumable) (B := .unbound)
    trivial (fun _ => hfull_c) (fun _ _ => DropCover.fresh_disjoint hseq.cover henv hdom₀ hpack)
  have henv_body := henv_c.pushVar hT₁
  have hdom₁ : SepRootsInDom (((Γ.demoteMask mask).pushCVar .consumable .unbound).pushVar T)
      ((γ.pushCVar A_c).pushVar v₁ A_v) σ₁ :=
    SepRootsInDom.pushVar
      (SepRootsInDom.pushCVar
        (SepRootsInDom.demoteMask (hdom₀.mono_store heff₁.size_le) mask)
        (fun _ => CapAuth.liveIn_lt_size hlive_c))
  let γ_body := (γ.pushCVar A_c).pushVar v₁ A_v
  have hU₂_ren : ((U₂.rename Rename.succ).rename Rename.succ).denot γ_body = U₂.denot γ := by
    rw [CaptureSet.denot_rename (SemEnv.SubEnv.succ_var _ v₁ A_v),
        CaptureSet.denot_rename (SemEnv.SubEnv.succ_cvar γ A_c)]
  let U_e₂ : CaptureSet ((s,C),x) := ((U₂.rename Rename.succ).rename Rename.succ) ∪
    .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here)
  have hlive_e₂ : (U_e₂.denot γ_body).LiveIn σ₁ := by
    intro l hr
    rcases hr with (hu₂ | hce) | hcd
    · rw [hU₂_ren] at hu₂; exact hlive₂' l hu₂
    · exact hlive_c l hce
    · exact hlive_c l hcd
  obtain ⟨fuel₂, v₂, σ₂, τ₂, hev₂, heff₂, hex₂⟩ :=
    ih₂ γ_body henv_body σ₁ hdom₁ hlive_e₂
  have hex₂_one := (Ty.exi_denot_rename (E.rename Rename.succ)
    (SemEnv.SubEnv.succ_var _ v₁ A_v) σ₁ _ σ₂ v₂).mp hex₂
  have hex₂_base := (Ty.exi_denot_rename E
    (SemEnv.SubEnv.succ_cvar γ A_c) σ₁ _ σ₂ v₂).mp hex₂_one
  have hev₁_m := eval_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev₁]; nofun)
  have hev₂_m := eval_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
  rw [hev₁] at hev₁_m; rw [hev₂] at hev₂_m
  refine ⟨max fuel₁ fuel₂ + 1, v₂, σ₂, τ₁ ++ τ₂, ?_,
    StepEffect.seq heff₁ heff₂ (UseAuth.Le.union_l _ _)
      (fun l hlt hr => ?_) (fun l hlt hw => ?_) (fun l hlt hd => ?_),
    ExiDenot.seq_store heff₁.size_le (fun l hlt hd => ?_) hex₂_base⟩
  · dsimp only [γ_body, SemEnv.toValEnv] at hev₂_m
    simp [eval, hev₁_m, hev₂_m]
  · rcases hr with (hu₂ | hce) | hcd
    · rw [hU₂_ren] at hu₂; exact .inr hu₂
    · exact .inl ((U₁.denot γ).w_sub_r l ((U₁.denot γ).d_sub_w l (hpack l hlt hce)))
    · exact .inl ((U₁.denot γ).w_sub_r l ((U₁.denot γ).d_sub_w l (hpack l hlt hcd)))
  · rcases hw with (hu₂ | hce) | hcd
    · rw [hU₂_ren] at hu₂; exact .inr hu₂
    · exact .inl ((U₁.denot γ).d_sub_w l (hpack l hlt (A_c.sub l hce)))
    · exact .inl ((U₁.denot γ).d_sub_w l (hpack l hlt (A_c.sub l hcd)))
  · rcases hd with (hu₂ | hce) | hcd
    · rw [hU₂_ren] at hu₂; exact .inr hu₂
    · exact False.elim hce
    · exact .inl (hpack l hlt (A_c.sub l hcd))
  · rcases hd with (hu₂ | hce) | hcd
    · rw [hU₂_ren] at hu₂; exact .inr hu₂
    · exact False.elim hce
    · exact .inl (hpack l hlt (A_c.sub l hcd))

theorem HasType.fundamental_caseStructural {s s_out : Sig} {Γ : Ctx s}
    {z : BVar s .var} {T_z : Ty .capt s} {p : Pat s s s_out}
    {step : Rename s s_out} {Δ_out : Ctx s_out} {loc_out : CaptureSet s_out}
    {U_yes U_no U_body U_fall : CaptureSet s} {mask : BVar s .cvar → Bool}
    {body : Exp s_out} {fallback : Exp s} {E : Ty .exi s}
    (hst : p.isStructural = true)
    (hpat : ChecksPat Γ Rename.id Γ {} T_z p step Δ_out loc_out U_yes U_no mask)
    (ih_z : SemTyped {} Γ (.var z) (.typ T_z))
    (ih_body : SemTyped ((U_body.rename step) ∪ loc_out) Δ_out body (E.rename step))
    (ih_fall : SemTyped U_fall Γ fallback E) :
    SemTyped (U_yes ∪ U_body ∪ U_no ∪ U_fall) Γ (.caseStructural z p body fallback) E := by
  intro γ henv σ₀ hdom₀ hlive
  obtain ⟨A_z, hT_z⟩ := ExpDenot.var_inv (ih_z γ henv) hdom₀
  have hyes_in : U_yes.denot γ ≤ (U_yes ∪ U_body ∪ U_no ∪ U_fall).denot γ :=
    UseAuth.Le.trans (UseAuth.Le.union_l _ _)
      (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
  have hbody_in : U_body.denot γ ≤ (U_yes ∪ U_body ∪ U_no ∪ U_fall).denot γ :=
    UseAuth.Le.trans (UseAuth.Le.union_r _ _)
      (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
  have hfall_in : U_fall.denot γ ≤ (U_yes ∪ U_body ∪ U_no ∪ U_fall).denot γ :=
    UseAuth.Le.union_r _ _
  obtain ⟨fuel₁, hres_p⟩ := ChecksPat.sound hpat henv henv (SemEnv.SubEnv.id γ)
    hdom₀ hdom₀ hT_z (fun _ hr => False.elim hr)
    (UseAuth.LiveIn.anti hyes_in hlive)
    (fun hns => by rw [hst] at hns; cases hns)
  rcases hres_p with ⟨γ_out, σ₁, τ₁, hev_p, henv_out, hdom_out, hsub_step, _, _, hloc_out⟩ |
                     ⟨σ₁, τ₁, hev_p, _, _⟩
  · obtain ⟨hσ₁, hτ₁⟩ := evalPat_structural_hit hst hev_p
    rw [hσ₁] at hdom_out
    rw [hσ₁, hτ₁] at hev_p
    have hUb_le : ((U_body.rename step ∪ loc_out).denot γ_out) ≤
        ((U_yes ∪ U_body ∪ U_no ∪ U_fall).denot γ) := by
      refine UseAuth.Le.union ?_ ?_
      · rw [CaptureSet.denot_rename hsub_step]; exact hbody_in
      · exact UseAuth.Le.trans hloc_out (UseAuth.Le.union (UseAuth.Le.empty _) hyes_in)
    obtain ⟨fuel₂, v₂, σ₂, τ₂, hev₂, heff₂, hex₂⟩ :=
      ih_body γ_out henv_out σ₀ hdom_out (UseAuth.LiveIn.anti hUb_le hlive)
    have hex₂_base := (Ty.exi_denot_rename E hsub_step σ₀ _ σ₂ v₂).mp hex₂
    have hev₁_m := evalPat_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev_p]; nofun)
    have hev₂_m := eval_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
    rw [hev_p] at hev₁_m; rw [hev₂] at hev₂_m
    refine ⟨max fuel₁ fuel₂ + 1, v₂, σ₂, τ₂, ?_, StepEffect.mono hUb_le heff₂,
      ExiDenot.mono_use hUb_le hex₂_base⟩
    simp [eval, hev₁_m, hev₂_m]
  · obtain ⟨hσ₁, hτ₁⟩ := evalPat_structural_miss hst hev_p
    rw [hσ₁, hτ₁] at hev_p
    obtain ⟨fuel₂, v₂, σ₂, τ₂, hev₂, heff₂, hex₂⟩ :=
      ih_fall γ henv σ₀ hdom₀ (UseAuth.LiveIn.anti hfall_in hlive)
    have hev₁_m := evalPat_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev_p]; nofun)
    have hev₂_m := eval_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
    rw [hev_p] at hev₁_m; rw [hev₂] at hev₂_m
    refine ⟨max fuel₁ fuel₂ + 1, v₂, σ₂, τ₂, ?_, StepEffect.mono hfall_in heff₂,
      ExiDenot.mono_use hfall_in hex₂⟩
    simp [eval, hev₁_m, hev₂_m]

theorem HasType.fundamental_caseGeneral {s s_out : Sig} {Γ : Ctx s}
    {z : BVar s .var} {T_z : Ty .capt s} {p : Pat s s s_out}
    {step : Rename s s_out} {Δ_out : Ctx s_out} {loc_out loc_body : CaptureSet s_out}
    {mask_guard_loc : BVar s_out .cvar → Bool}
    {U_yes U_no U_guard U_body U_fall : CaptureSet s}
    {mask_pat mask_guard : BVar s .cvar → Bool}
    {guard body : Exp s_out} {fallback : Exp s} {E : Ty .exi s}
    (hpat : ChecksPat Γ Rename.id Γ {} T_z p step Δ_out loc_out U_yes U_no mask_pat)
    (hseq_gb : SeqComp Δ_out ((U_guard.rename step) ∪ loc_out) mask_guard_loc ((U_body.rename step) ∪ loc_body))
    (hsc_locb : Subcapt Δ_out loc_body loc_out)
    (hseq_fall : SeqComp Γ (U_yes ∪ U_no ∪ U_guard) (fun c => mask_pat c || mask_guard c) U_fall)
    (ih_z : SemTyped {} Γ (.var z) (.typ T_z))
    (ih_guard : SemTyped ((U_guard.rename step) ∪ loc_out) Δ_out guard (.typ (.pure .bool)))
    (ih_body : SemTyped ((U_body.rename step) ∪ loc_body) (Δ_out.demoteMask mask_guard_loc) body (E.rename step))
    (ih_fall : SemTyped U_fall (Γ.demoteMask (fun c => mask_pat c || mask_guard c)) fallback E) :
    SemTyped (U_yes ∪ U_no ∪ U_guard ∪ U_body ∪ U_fall) Γ
      (.caseGeneral z p guard body fallback) E := by
  intro γ henv σ₀ hdom₀ hlive
  obtain ⟨A_z, hT_z⟩ := ExpDenot.var_inv (ih_z γ henv) hdom₀
  let U_tot := (U_yes ∪ U_no ∪ U_guard ∪ U_body ∪ U_fall).denot γ
  have hyes_in : U_yes.denot γ ≤ U_tot :=
    UseAuth.Le.trans (UseAuth.Le.union_l _ _)
      (UseAuth.Le.trans (UseAuth.Le.union_l _ _)
        (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)))
  have hno_in : U_no.denot γ ≤ U_tot :=
    UseAuth.Le.trans (UseAuth.Le.union_r _ _)
      (UseAuth.Le.trans (UseAuth.Le.union_l _ _)
        (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _)))
  have hbody_in : U_body.denot γ ≤ U_tot :=
    UseAuth.Le.trans (UseAuth.Le.union_r _ _) (UseAuth.Le.union_l _ _)
  have hfall_in : U_fall.denot γ ≤ U_tot :=
    UseAuth.Le.union_r _ _
  obtain ⟨fuel₁, hres_p⟩ := ChecksPat.sound hpat henv henv (SemEnv.SubEnv.id γ)
    hdom₀ hdom₀ hT_z (fun _ hr => False.elim hr)
    (UseAuth.LiveIn.anti hyes_in hlive)
    (fun _ => UseAuth.LiveIn.anti hno_in hlive)
  rcases hres_p with ⟨γ_out, σ₁, τ₁, hev_p, henv_out, hdom_out, hsub_step, hpres₁, heff₁, hloc_out⟩ |
                     ⟨σ₁, τ₁, hev_p, hpres₁, heff₁⟩
  · have hloc_yes : loc_out.denot γ_out ≤ U_yes.denot γ :=
      UseAuth.Le.trans hloc_out (UseAuth.Le.union (UseAuth.Le.empty _) (UseAuth.Le.refl _))
    have heff₁_tot : StepEffect U_tot σ₀ τ₁ σ₁ :=
      StepEffect.mono (UseAuth.Le.union hyes_in (UseAuth.Le.empty _)) heff₁
    have hUg_yng : ((U_guard.rename step ∪ loc_out).denot γ_out) ≤
        ((U_yes ∪ U_no ∪ U_guard).denot γ) := by
      refine UseAuth.Le.union ?_ ?_
      · rw [CaptureSet.denot_rename hsub_step]; exact UseAuth.Le.union_r _ _
      · exact UseAuth.Le.trans hloc_yes
          (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
    have hUg_tot : ((U_guard.rename step ∪ loc_out).denot γ_out) ≤ U_tot :=
      UseAuth.Le.trans hUg_yng (UseAuth.Le.trans (UseAuth.Le.union_l _ _) (UseAuth.Le.union_l _ _))
    have hlive_g : (((U_guard.rename step ∪ loc_out).denot γ_out)).LiveIn σ₁ :=
      hpres₁.liveIn (UseAuth.LiveIn.anti hUg_tot hlive)
    obtain ⟨fuel₂, _, σ₂, τ₂, hev_g, heff_g, _, _, bg, rfl⟩ :=
      ih_guard γ_out henv_out σ₁ hdom_out hlive_g
    cases bg with
    | true =>
      have hUb_le : ((U_body.rename step ∪ loc_body).denot γ_out) ≤ U_tot := by
        refine UseAuth.Le.union ?_ ?_
        · rw [CaptureSet.denot_rename hsub_step]; exact hbody_in
        · exact UseAuth.Le.trans (Subcapt.sound hsc_locb henv_out)
            (UseAuth.Le.trans hloc_yes hyes_in)
      have hlive_b₁ : (((U_body.rename step ∪ loc_body).denot γ_out)).LiveIn σ₁ :=
        hpres₁.liveIn (UseAuth.LiveIn.anti hUb_le hlive)
      have hlive_b₂ := SeqComp.live_after hseq_gb henv_out hlive_b₁ heff_g
      obtain ⟨fuel₃, v₃, σ₃, τ₃, hev_b, heff_b, hex₃⟩ :=
        ih_body γ_out (henv_out.demoteMask mask_guard_loc) σ₂
          (SepRootsInDom.demoteMask (hdom_out.mono_store heff_g.size_le) mask_guard_loc) hlive_b₂
      have hex₃_base := (Ty.exi_denot_rename E hsub_step σ₂ _ σ₃ v₃).mp hex₃
      have hle₁ : fuel₁ ≤ max (max fuel₁ fuel₂) fuel₃ :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hle₂ : fuel₂ ≤ max (max fuel₁ fuel₂) fuel₃ :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hle₃ : fuel₃ ≤ max (max fuel₁ fuel₂) fuel₃ := Nat.le_max_right _ _
      have hev₁_m := evalPat_mono hle₁ (by rw [hev_p]; nofun)
      have hev₂_m := eval_mono hle₂ (by rw [hev_g]; nofun)
      have hev₃_m := eval_mono hle₃ (by rw [hev_b]; nofun)
      rw [hev_p] at hev₁_m; rw [hev_g] at hev₂_m; rw [hev_b] at hev₃_m
      have heff₁₂ := StepEffect.seq_mono heff₁_tot heff_g (UseAuth.Le.refl _) hUg_tot
      have heff₁₂₃ := StepEffect.seq_mono heff₁₂ heff_b (UseAuth.Le.refl _) hUb_le
      refine ⟨max (max fuel₁ fuel₂) fuel₃ + 1, v₃, σ₃, τ₁ ++ τ₂ ++ τ₃, ?_, heff₁₂₃,
        ExiDenot.seq_store (Nat.le_trans heff₁.size_le heff_g.size_le)
          (fun l _ hd => hUb_le.2.2 l hd) hex₃_base⟩
      simp only [eval, hev₁_m, hev₂_m, hev₃_m]
    | false =>
      have hlive_f₁ : (U_fall.denot γ).LiveIn σ₁ :=
        hpres₁.liveIn (UseAuth.LiveIn.anti hfall_in hlive)
      have hlive_f₂ : (U_fall.denot γ).LiveIn σ₂ :=
        SeqComp.live_after hseq_fall henv hlive_f₁ (StepEffect.mono hUg_yng heff_g)
      obtain ⟨fuel₃, v₃, σ₃, τ₃, hev_f, heff_f, hex₃⟩ :=
        ih_fall γ (henv.demoteMask _) σ₂
          (SepRootsInDom.demoteMask (hdom₀.mono_store (Nat.le_trans heff₁.size_le heff_g.size_le)) _)
          hlive_f₂
      have hle₁ : fuel₁ ≤ max (max fuel₁ fuel₂) fuel₃ :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hle₂ : fuel₂ ≤ max (max fuel₁ fuel₂) fuel₃ :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hle₃ : fuel₃ ≤ max (max fuel₁ fuel₂) fuel₃ := Nat.le_max_right _ _
      have hev₁_m := evalPat_mono hle₁ (by rw [hev_p]; nofun)
      have hev₂_m := eval_mono hle₂ (by rw [hev_g]; nofun)
      have hev₃_m := eval_mono hle₃ (by rw [hev_f]; nofun)
      rw [hev_p] at hev₁_m; rw [hev_g] at hev₂_m; rw [hev_f] at hev₃_m
      have heff₁₂ := StepEffect.seq_mono heff₁_tot heff_g (UseAuth.Le.refl _) hUg_tot
      have heff₁₂₃ := StepEffect.seq_mono heff₁₂ heff_f (UseAuth.Le.refl _) hfall_in
      refine ⟨max (max fuel₁ fuel₂) fuel₃ + 1, v₃, σ₃, τ₁ ++ τ₂ ++ τ₃, ?_, heff₁₂₃,
        ExiDenot.seq_store (Nat.le_trans heff₁.size_le heff_g.size_le)
          (fun l _ hd => hfall_in.2.2 l hd) hex₃⟩
      simp only [eval, hev₁_m, hev₂_m, hev₃_m]
  · have heff₁_tot : StepEffect U_tot σ₀ τ₁ σ₁ :=
      StepEffect.mono (UseAuth.Le.union hno_in (UseAuth.Le.empty _)) heff₁
    obtain ⟨fuel₂, v₂, σ₂, τ₂, hev₂, heff₂, hex₂⟩ :=
      ih_fall γ (henv.demoteMask _) σ₁
        (SepRootsInDom.demoteMask (hpres₁.sepRootsInDom hdom₀) _)
        (hpres₁.liveIn (UseAuth.LiveIn.anti hfall_in hlive))
    have hev₁_m := evalPat_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [hev_p]; nofun)
    have hev₂_m := eval_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [hev₂]; nofun)
    rw [hev_p] at hev₁_m; rw [hev₂] at hev₂_m
    refine ⟨max fuel₁ fuel₂ + 1, v₂, σ₂, τ₁ ++ τ₂, ?_,
      StepEffect.seq_mono heff₁_tot heff₂ (UseAuth.Le.refl _) hfall_in,
      ExiDenot.seq_store heff₁.size_le (fun l _ hd => hfall_in.2.2 l hd) hex₂⟩
    simp [eval, hev₁_m, hev₂_m]

/-! ### Fundamental Soundness Theorem (`HasType.fundamental`) -/

/-- **Fundamental Theorem of `Capybara^pat`:**
    Every syntactically well-typed and separated expression `U # Γ ⊢ e : E`
    satisfies the semantic logical relation `U # Γ ⊨ e : E`. -/
theorem HasType.fundamental {s : Sig} {U : CaptureSet s} {Γ : Ctx s} {e : Exp s} {E : Ty .exi s}
    (ht : HasType U Γ e E) : SemTyped U Γ e E := by
  induction ht with
  | var hlk _ =>
    intro γ henv σ _ _
    have hv := Ty.refineCaptureSet_self (henv.vars_ok hlk)
    rw [SemEnv.lookupVar_fst] at hv
    exact ⟨1, _, σ, [], rfl, StepEffect.refl _ σ, _, hv⟩
  | var_pure hlk hpure _ =>
    intro γ henv σ _ _
    have hv := ShapeDenot.of_isPureShape (A' := {}) hpure (henv.vars_ok hlk).2
    rw [SemEnv.lookupVar_fst] at hv
    exact ⟨1, _, σ, [], rfl, StepEffect.refl _ σ, {}, CapAuth.Le.refl _, hv⟩
  | unit =>
    intro γ _ σ _ _
    exact ⟨1, .unit, σ, [], rfl, StepEffect.refl _ σ, {}, CapAuth.Le.refl _, rfl⟩
  | litBool =>
    intro γ _ σ _ _
    exact ⟨1, .bool _, σ, [], rfl, StepEffect.refl _ σ, {}, CapAuth.Le.refl _, _, rfl⟩
  | litNat =>
    intro γ _ σ _ _
    exact ⟨1, .nat _, σ, [], rfl, StepEffect.refl _ σ, {}, CapAuth.Le.refl _, _, rfl⟩
  | box _ ih =>
    intro γ henv σ hdom _
    obtain ⟨A_x, hT_x⟩ := ExpDenot.var_inv (ih γ henv) hdom
    exact ⟨1, .box _, σ, [], rfl, StepEffect.refl _ σ, {},
      CapAuth.Le.refl _, _, A_x, rfl, hT_x⟩
  | unbox _ _ ih =>
    intro γ henv σ hdom _
    obtain ⟨_, _, _, A_u, hbox, hT_u⟩ := ExpDenot.var_inv (ih γ henv) hdom
    refine ⟨1, _, σ, [], ?_, StepEffect.refl _ σ, A_u, hT_u⟩
    simp [eval, hbox]
  | pair _ _ ih₁ ih₂ =>
    intro γ henv σ hdom _
    obtain ⟨A₁, hT₁⟩ := ExpDenot.var_inv (ih₁ γ henv) hdom
    obtain ⟨A₂, hT₂⟩ := ExpDenot.var_inv (ih₂ γ henv) hdom
    have h₁ := CaptDenot.le_captureSet hT₁
    have h₂ := CaptDenot.le_captureSet hT₂
    refine ⟨1, .pair _ _, σ, [], rfl, StepEffect.refl _ σ, A₁ ∪ A₂, ?_, _, _, A₁, A₂, rfl,
      ⟨fun _ h => .inl h, fun _ h => .inl h⟩,
      ⟨fun _ h => .inr h, fun _ h => .inr h⟩, hT₁, hT₂⟩
    exact ⟨fun l hr => hr.elim (fun h => .inl (h₁.1 l h)) (fun h => .inr (h₂.1 l h)),
           fun l hw => hw.elim (fun h => .inl (h₁.2 l h)) (fun h => .inr (h₂.2 l h))⟩
  | mkLinPair hcons₁ hcons₂ hdisj _ _ _ ih₁ ih₂ =>
    exact fundamental_mkLinPair hcons₁ hcons₂ hdisj ih₁ ih₂
  | inl _ ih =>
    intro γ henv σ hdom _
    obtain ⟨A₁, hT₁⟩ := ExpDenot.var_inv (ih γ henv) hdom
    exact ⟨1, .inl _, σ, [], rfl, StepEffect.refl _ σ, A₁,
      CaptDenot.le_captureSet hT₁, .inl ⟨_, A₁, rfl, CapAuth.Le.refl _, hT₁⟩⟩
  | inr _ ih =>
    intro γ henv σ hdom _
    obtain ⟨A₂, hT₂⟩ := ExpDenot.var_inv (ih γ henv) hdom
    exact ⟨1, .inr _, σ, [], rfl, StepEffect.refl _ σ, A₂,
      CaptDenot.le_captureSet hT₂, .inr ⟨_, A₂, rfl, CapAuth.Le.refl _, hT₂⟩⟩
  | alloc _ ih =>
    intro γ henv σ hdom _
    obtain ⟨_, _, n, hnat⟩ := ExpDenot.var_inv (ih γ henv) hdom
    refine ⟨1, .loc (σ.alloc n).1, (σ.alloc n).2, [.alloc (σ.alloc n).1], ?_,
      StepEffect.of_alloc σ n,
      CapAuth.singleton (σ.alloc n).1, CapAuth.singleton (σ.alloc n).1,
      CapAuth.IsFull.singleton (σ.alloc n).1,
      fun l' hr => by subst hr; exact ⟨n, Store.lookup_alloc_self σ n⟩,
      fun l' hlt hr => by subst hr; exact absurd hlt (Nat.lt_irrefl _),
      CapAuth.Le.refl _, (σ.alloc n).1, rfl, rfl⟩
    simp [eval, hnat]
  | mkReader hlk _ =>
    intro γ henv σ _ _
    obtain ⟨_, l, hloc, hw⟩ := henv.vars_ok hlk
    rw [SemEnv.lookupVar_fst] at hloc
    refine ⟨1, .loc l, σ, [], ?_, StepEffect.refl _ σ, ((γ.lookupVar _).2).applyRO,
      CapAuth.Le.refl _, l, rfl, (γ.lookupVar _).2.sub l hw⟩
    simp [eval, hloc]
  | read _ _ ih =>
    intro γ henv σ hdom hlive
    obtain ⟨A_x, hA_le, l, hloc, hr_A⟩ := ExpDenot.var_inv (ih γ henv) hdom
    have hr : ((.var (.M .ro) _ : CaptureSet _).denot γ).readLocs l := hA_le.1 l hr_A
    obtain ⟨n, hlk_σ⟩ := hlive l hr
    refine ⟨1, .nat n, σ, [.read l], ?_, StepEffect.of_read hr, {}, CapAuth.Le.refl _, n, rfl⟩
    simp [eval, hloc, Store.read, hlk_σ]
  | write _ _ _ ih_x ih_y =>
    intro γ henv σ hdom hlive
    obtain ⟨A_x, hA_le, l, hloc, hw_A⟩ := ExpDenot.var_inv (ih_x γ henv) hdom
    obtain ⟨_, _, n, hnat⟩ := ExpDenot.var_inv (ih_y γ henv) hdom
    have hw : ((.var (.M .epsilon) _ : CaptureSet _).denot γ).writeLocs l := hA_le.2 l hw_A
    obtain ⟨m, hlk_σ⟩ := hlive l (hA_le.1 l (A_x.sub l hw_A))
    have hw_op : σ.write l n = some ⟨σ.cells.set l (.live n)⟩ :=
      Store.write_eq_some_iff.mpr ⟨⟨m, hlk_σ⟩, rfl⟩
    refine ⟨1, .unit, _, [.write l], ?_, StepEffect.of_write hw_op hw, {}, CapAuth.Le.refl _, rfl⟩
    simp [eval, hloc, hnat, hw_op]
  | drop hlk hcons _ => exact fundamental_drop hlk hcons
  | abs hacc _ hkeep _ ih => exact fundamental_abs hacc hkeep ih
  | consumer hacc _ hkeep _ ih => exact fundamental_consumer hacc hkeep ih
  | tabs hacc _ hkeep _ ih => exact fundamental_tabs hacc hkeep ih
  | cabs hacc _ hkeep _ ih => exact fundamental_cabs hacc hkeep ih
  | app _ hlk_x hsub_x _ ih_f => exact fundamental_app hlk_x hsub_x ih_f
  | consumerApp hcons hdisj _ hlk_x hsub_x _ ih_f =>
    exact fundamental_consumerApp hcons hdisj hlk_x hsub_x ih_f
  | tapp _ hsub_S _ ih_f => exact fundamental_tapp hsub_S ih_f
  | capp_shared _ hacc hsub_B _ ih_f => exact fundamental_capp_shared hacc hsub_B ih_f
  | capp_exclusive _ hexcl_D hdisj hsub_B _ ih_f =>
    exact fundamental_capp_exclusive hexcl_D hdisj hsub_B ih_f
  | pack hcons _ _ ih_x => exact fundamental_pack hcons ih_x
  | letin _ hseq _ _ ih₁ ih₂ => exact fundamental_letin hseq ih₁ ih₂
  | unpack _ hseq _ _ ih₁ ih₂ => exact fundamental_unpack hseq ih₁ ih₂
  | cond _ _ _ ih_b ih₁ ih₂ =>
    intro γ henv σ hdom hlive
    obtain ⟨_, _, b, hb⟩ := ExpDenot.var_inv (ih_b γ henv) hdom
    cases b with
    | true =>
      obtain ⟨fuel, v, σ', τ, hev, heff, hex⟩ :=
        ih₁ γ henv σ hdom (UseAuth.LiveIn.anti (UseAuth.Le.union_l _ _) hlive)
      refine ⟨fuel + 1, v, σ', τ, ?_, StepEffect.mono (UseAuth.Le.union_l _ _) heff,
        ExiDenot.mono_use (UseAuth.Le.union_l _ _) hex⟩
      simp [eval, hb, hev]
    | false =>
      obtain ⟨fuel, v, σ', τ, hev, heff, hex⟩ :=
        ih₂ γ henv σ hdom (UseAuth.LiveIn.anti (UseAuth.Le.union_r _ _) hlive)
      refine ⟨fuel + 1, v, σ', τ, ?_, StepEffect.mono (UseAuth.Le.union_r _ _) heff,
        ExiDenot.mono_use (UseAuth.Le.union_r _ _) hex⟩
      simp [eval, hb, hev]
  | caseStructural hst _ hpat _ _ _ _ _ _ ih_z ih_body ih_fall =>
    exact fundamental_caseStructural hst hpat ih_z ih_body ih_fall
  | caseGeneral _ hpat _ _ _ hseq_gb hsc_locb _ _ _ hseq_fall _ _ ih_z ih_guard ih_body ih_fall =>
    exact fundamental_caseGeneral hpat hseq_gb hsc_locb hseq_fall ih_z ih_guard ih_body ih_fall
  | sub _ hsc hsub _ ih =>
    intro γ henv σ hdom hlive₂
    have hU_le := Subcapt.sound hsc henv
    obtain ⟨fuel, v, σ', τ, hev, heff, hex⟩ :=
      ih γ henv σ hdom (UseAuth.LiveIn.anti hU_le hlive₂)
    exact ⟨fuel, v, σ', τ, hev, StepEffect.mono hU_le heff,
      ExiDenot.mono_use hU_le (Subtyp.sound hsub henv σ _ σ' v hex)⟩

end Patterns
