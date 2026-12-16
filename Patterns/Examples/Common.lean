import Patterns.Safety

/-!
# Shared Typing Combinators and Platform Helpers for Examples

Admissible derived typing lemmas (100% proved from `HasType`, `ChecksPat`,
`Subcapt`, and `Subtyp`) used across the Scala 3 compiler case studies in
`Patterns/Examples/*`.
-/

namespace Patterns.Examples

/-! ### Two-Cell and One-Cell Standard Platforms -/

abbrev Sig1 : Sig := ([],C),x
abbrev Sig2 : Sig := ((([],C),x),C),x
abbrev Sig3 : Sig := ((((([],C),x),C),x),C),x

def plat1 (n₁ : Nat := 10) : PlatformSpec Sig1 :=
  PlatformSpec.empty.addCell .consumable n₁

def plat2 (n₁ : Nat := 10) (n₂ : Nat := 20) : PlatformSpec Sig2 :=
  (PlatformSpec.empty.addCell .consumable n₁).addCell .consumable n₂

def plat3 (n₁ : Nat := 10) (n₂ : Nat := 20) (n₃ : Nat := 30) : PlatformSpec Sig3 :=
  ((PlatformSpec.empty.addCell .consumable n₁).addCell .consumable n₂).addCell .consumable n₃

end Patterns.Examples

namespace Patterns

/-! ### Admissible Derived Typing & Subcapturing Lemmas -/

theorem Subcapt.union_empty_r {Γ : Ctx s} {C : CaptureSet s} :
    Subcapt Γ (C ∪ {}) C :=
  .union .refl .empty

theorem Subcapt.union_empty_l {Γ : Ctx s} {C : CaptureSet s} :
    Subcapt Γ ({} ∪ C) C :=
  .union .empty .refl

theorem Subcapt.idem {Γ : Ctx s} {C : CaptureSet s} :
    Subcapt Γ (C ∪ C) C :=
  .union .refl .refl

/-- Look up variable `x : T` at its declared type `T` with `{}` immediate use budget. -/
theorem HasType.var_exact {Γ : Ctx s} {x : BVar s .var} {T : Ty .capt s}
    (hlk : Γ.LookupVar x T) (huse : Usable Γ (.var (.M .epsilon) x)) :
    HasType {} Γ (.var x) (.typ T) := by
  cases T with
  | capt C S =>
    exact .sub (.var hlk huse) .refl (.typ (.capt (.var hlk) .refl)) .empty

/-- Read a `Cell` variable `x : Cell^C` with `.ro` use budget `(.var (.M .ro) x)` or `C.applyRO`. -/
theorem HasType.read_cell {Γ : Ctx s} {x : BVar s .var} {C : CaptureSet s}
    (hlk : Γ.LookupVar x (.capt C .cell))
    (huse_eps : Usable Γ (.var (.M .epsilon) x))
    (huse_ro : Usable Γ (.var (.M .ro) x)) :
    HasType (.var (.M .ro) x) Γ (.read x) (.typ (.pure .nat)) :=
  .read (.sub (.var hlk huse_eps) .refl (.typ (.capt .refl .cell_reader)) .empty) huse_ro

/-- Write a `Nat` variable `y` into a `Cell` variable `x : Cell^C`. -/
theorem HasType.write_cell {Γ : Ctx s} {x y : BVar s .var} {C : CaptureSet s}
    (hlk_x : Γ.LookupVar x (.capt C .cell))
    (huse_x : Usable Γ (.var (.M .epsilon) x))
    (hy : HasType {} Γ (.var y) (.typ (.pure .nat))) :
    HasType (.var (.M .epsilon) x) Γ (.write x y) (.typ (.pure .unit)) :=
  .write (.var hlk_x huse_x) hy huse_x

/-- Access-only `letin` without context demotion (`U₁.isAccessOnly = true`). -/
theorem HasType.letin_keep {Γ : Ctx s} {U₁ U₂ : CaptureSet s}
    {e₁ : Exp s} {T : Ty .capt s} {e₂ : Exp (s,x)} {E : Ty .exi s}
    (hacc₁ : U₁.isAccessOnly = true)
    (he₁ : HasType U₁ Γ e₁ (.typ T))
    (huse₂ : Usable Γ U₂)
    (he₂ : HasType (U₂.rename Rename.succ) (Γ.pushVar T) e₂ (E.rename Rename.succ)) :
    HasType (U₁ ∪ U₂) Γ (.letin e₁ e₂) E := by
  apply HasType.letin he₁ (SeqComp.of_accessOnly hacc₁)
  · rw [Ctx.demoteMask_false]; exact huse₂
  · rw [Ctx.demoteMask_false]; exact he₂

/-- Pure `letin` (`U₁ = {}`) without context demotion or extra union budget. -/
theorem HasType.letin_pure {Γ : Ctx s} {U₂ : CaptureSet s}
    {e₁ : Exp s} {T : Ty .capt s} {e₂ : Exp (s,x)} {E : Ty .exi s}
    (he₁ : HasType {} Γ e₁ (.typ T))
    (huse₂ : Usable Γ U₂)
    (he₂ : HasType (U₂.rename Rename.succ) (Γ.pushVar T) e₂ (E.rename Rename.succ)) :
    HasType U₂ Γ (.letin e₁ e₂) E :=
  .sub (.letin_keep rfl he₁ huse₂ he₂) Subcapt.union_empty_l .refl huse₂

theorem Usable.cvar_live {Γ : Ctx s} {c : BVar s .cvar} {auth : Authority} {m : Mutability}
    (hlk : Γ.LookupCVar c auth .unbound) (hne : auth ≠ .consumed) :
    Usable Γ (.cvar (.M m) c) :=
  .cvar_unbound hlk hne (by nofun)

theorem Usable.cell_var {Γ : Ctx s} {x : BVar s .var} {c : BVar s .cvar}
    {auth : Authority} (m : Mutability)
    (hlk_x : Γ.LookupVar x (.capt (.cvar (.M .epsilon) c) .cell))
    (hlk_c : Γ.LookupCVar c auth .unbound) (hne : auth ≠ .consumed) :
    Usable Γ (.var (.M m) x) := by
  refine .var_access hlk_x ?_
  cases m <;> exact .cvar_live hlk_c hne

theorem ChecksPat.bind_wild {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁}
    {loc₁ : CaptureSet s₁} {T : Ty .capt s₁} :
    ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.bind .wild)
      Rename.succ (Δ₁.pushVar T) (loc₁.rename Rename.succ) {} {} (fun _ => false) := by
  have hb : ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.bind .wild)
      (Rename.id.comp Rename.succ) (Δ₁.pushVar (T.rename Rename.id))
      (loc₁.rename Rename.succ) {} {} (fun _ => false) :=
    .bind .wild .refl
  rw [Rename.id_comp, Ty.rename_id] at hb
  exact hb

theorem ChecksPat.unbox_bind_wild {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁}
    {T_inner : Ty .capt s₁} {U_open : CaptureSet s}
    (hacc : U_open.isAccessOnly = true)
    (huse : Usable Γ₀ U_open)
    (hsc : Subcapt Δ₁ T_inner.captureSet (U_open.rename w₁)) :
    ChecksPat Γ₀ w₁ Δ₁ {} (.pure (.box T_inner)) (.unbox (.bind .wild))
      Rename.succ (Δ₁.pushVar T_inner) {} (U_open ∪ {}) (U_open ∪ {}) (fun _ => false) := by
  have hu : ChecksPat Γ₀ w₁ Δ₁ {} (.pure (.box T_inner)) (.unbox (.bind .wild))
      Rename.succ (Δ₁.pushVar T_inner) (({} : CaptureSet s₁).rename Rename.succ)
      (U_open ∪ {}) (U_open ∪ {}) (fun _ => false) :=
    .unbox (C_box := {}) .refl
      (.union .empty (.trans hsc .union_l)) hacc huse .bind_wild
  exact hu

theorem ChecksPat.pair_structural {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁}
    (C : CaptureSet s₁) {T₁ T₂ : Ty .capt s₁}
    (U_ro : CaptureSet s) {U_yes₁ U_no₁ U_yes₂ U_no₂ : CaptureSet s}
    {p₁ : Pat s s₁ s₂} {p₂ : Pat s s₂ s₃}
    {step₁ : Rename s₁ s₂} {step₂ : Rename s₂ s₃}
    {Δ₂ : Ctx s₂} {Δ₃ : Ctx s₃}
    (hp₁ : ChecksPat Γ₀ w₁ Δ₁ {} T₁ p₁ step₁ Δ₂ {} U_yes₁ U_no₁ (fun _ => false))
    (hp₂ : ChecksPat Γ₀ (w₁.comp step₁) Δ₂ {} (T₂.rename step₁) p₂ step₂ Δ₃ {} U_yes₂ U_no₂ (fun _ => false))
    (hst₁ : p₁.isStructural = true) (hst₂ : p₂.isStructural = true)
    (hro : Subcapt Δ₁ C.applyRO (U_ro.rename w₁ ∪ {}))
    (hacc_ro : U_ro.isAccessOnly = true) (huse_ro : Usable Γ₀ U_ro)
    (hacc₁ : U_yes₁.isAccessOnly = true) :
    ChecksPat Γ₀ w₁ Δ₁ {} (.capt C (.prod T₁ T₂)) (.pair p₁ p₂)
      (step₁.comp step₂) Δ₃ {} (U_ro ∪ U_yes₁ ∪ U_yes₂) U_ro (fun _ => false) := by
  have hp₂' : ChecksPat (Γ₀.demoteMask (fun _ => false)) (w₁.comp step₁) Δ₂ {}
      (T₂.rename step₁) p₂ step₂ Δ₃ {} U_yes₂ U_no₂ (fun _ => false) := by
    rw [Ctx.demoteMask_false]; exact hp₂
  have hp := ChecksPat.pair (T := .capt C (.prod T₁ T₂)) .refl hro hacc_ro huse_ro hp₁
    (SeqComp.of_accessOnly hacc₁) (SeqComp.of_accessOnly hacc₁) hp₂'
  have hst : (p₁.pair p₂).isStructural = true := by simp [Pat.isStructural, hst₁, hst₂]
  have hm : (fun c : BVar s .cvar => false || false) = (fun _ => false) := rfl
  rw [hst, hm] at hp
  simpa only [↓reduceIte] using hp

theorem ChecksPat.pair_pure {Γ₀ : Ctx s} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁}
    {T₁ T₂ : Ty .capt s₁} {U_yes₁ U_no₁ U_yes₂ U_no₂ : CaptureSet s}
    {p₁ : Pat s s₁ s₂} {p₂ : Pat s s₂ s₃}
    {step₁ : Rename s₁ s₂} {step₂ : Rename s₂ s₃}
    {Δ₂ : Ctx s₂} {Δ₃ : Ctx s₃}
    (hp₁ : ChecksPat Γ₀ w₁ Δ₁ {} T₁ p₁ step₁ Δ₂ {} U_yes₁ U_no₁ (fun _ => false))
    (hp₂ : ChecksPat Γ₀ (w₁.comp step₁) Δ₂ {} (T₂.rename step₁) p₂ step₂ Δ₃ {} U_yes₂ U_no₂ (fun _ => false))
    (hst₁ : p₁.isStructural = true) (hst₂ : p₂.isStructural = true)
    (hacc₁ : U_yes₁.isAccessOnly = true) :
    ChecksPat Γ₀ w₁ Δ₁ {} (.pure (.prod T₁ T₂)) (.pair p₁ p₂)
      (step₁.comp step₂) Δ₃ {} ({} ∪ U_yes₁ ∪ U_yes₂) {} (fun _ => false) :=
  ChecksPat.pair_structural {} {} hp₁ hp₂ hst₁ hst₂ .empty rfl .empty hacc₁

theorem HasType.read_here_cell {Γ : Ctx s} {c : BVar s .cvar} {auth : Authority}
    (hlk_c : Γ.LookupCVar c auth .unbound) (hne : auth ≠ .consumed) :
    HasType ((CaptureSet.cvar (.M .epsilon) c).rename Rename.succ ∪ {})
      (Γ.pushVar (.capt (.cvar (.M .epsilon) c) .cell))
      (.read .here) (.typ (.pure .nat)) := by
  have hlk_c' : (Γ.pushVar (.capt (.cvar (.M .epsilon) c) .cell)).LookupCVar (.there c) auth .unbound :=
    .there_var hlk_c
  have hr := HasType.read_cell (Γ := Γ.pushVar (.capt (.cvar (.M .epsilon) c) .cell))
    (x := .here) .here
    (Usable.cell_var .epsilon .here hlk_c' hne)
    (Usable.cell_var .ro .here hlk_c' hne)
  refine .sub hr (.trans ?_ .union_l) .refl
    (.union (.cvar_live hlk_c' hne) .empty)
  exact .trans (.access_mono (a := .M .ro) (.var .here))
    (.access (C := .cvar (.M .epsilon) (.there c)) (.M .ro_eps))

end Patterns
