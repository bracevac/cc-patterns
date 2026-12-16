import Patterns.Syntax.Exp
import Patterns.TypeSystem.Capture

/-!
# Type System and Two-Exit Pattern Checking of Capybara-pat

Unified capture and flow-sensitive separation type system (`U # Γ ⊢ e : E`) and
two-exit pattern typing (`ChecksPat`), modeling Scala 3's post-`PostTyper`
rules (`#27643`, `#27644`, `#27610`, `#27611`, and stable-identifier `==`).
-/

namespace Patterns

/-- Safe runtime tag refinement `TagRefine S κ S'`: narrows shape `S` by runtime
    constructor tag `κ` while preserving all nested capture sets and `□T` arguments. -/
inductive TagRefine : Ty .shape s → DataTag → Ty .shape s → Prop where
  | top_unit  : TagRefine .top .unitTag .unit
  | top_bool  : TagRefine .top .boolTag .bool
  | top_nat   : TagRefine .top .natTag .nat
  | unit      : TagRefine .unit .unitTag .unit
  | bool      : TagRefine .bool .boolTag .bool
  | nat       : TagRefine .nat .natTag .nat
  | box       : TagRefine (.box T) .boxTag (.box T)
  | prod      : TagRefine (.prod T₁ T₂) .pairTag (.prod T₁ T₂)
  | linProd   : TagRefine (.linProd T₁ T₂) .linPairTag (.linProd T₁ T₂)
  | sum_inl   : TagRefine (.sum T₁ T₂) .inlTag (.tagged .inlTag (.sum T₁ T₂))
  | sum_inr   : TagRefine (.sum T₁ T₂) .inrTag (.tagged .inrTag (.sum T₁ T₂))

/-- Subtyping judgment `Γ ⊢ T₁ <: T₂` across shapes, capturing types, and existentials. -/
inductive Subtyp : Ctx s → Ty sort s → Ty sort s → Prop where
  | refl          : Subtyp Γ T T
  | trans         : Subtyp Γ T₁ T₂ → Subtyp Γ T₂ T₃ → Subtyp Γ T₁ T₃
  -- Shapes
  | top           : Subtyp Γ S .top
  | tvar          : Γ.LookupTVar X S → Subtyp Γ (.tvar X) S
  | cell_reader   : Subtyp Γ .cell .reader
  | box           : Subtyp Γ T₁ T₂ → Subtyp Γ (.box T₁) (.box T₂)
  | prod          : Subtyp Γ T₁ T₁' → Subtyp Γ T₂ T₂' →
                    Subtyp Γ (.prod T₁ T₂) (.prod T₁' T₂')
  | linProd       : Subtyp (Γ.pushCVar .shared .unbound) T₁ T₁' →
                    Subtyp (Γ.pushCVar .shared .unbound) T₂ T₂' →
                    Subtyp Γ (.linProd T₁ T₂) (.linProd T₁' T₂')
  | sum           : Subtyp Γ T₁ T₁' → Subtyp Γ T₂ T₂' →
                    Subtyp Γ (.sum T₁ T₂) (.sum T₁' T₂')
  | tagged_forget : Subtyp Γ (.tagged κ S) S
  | tagged_mono   : Subtyp Γ S₁ S₂ → Subtyp Γ (.tagged κ S₁) (.tagged κ S₂)
  | arrow         : Subtyp Γ T₂ T₁ →
                    Subtyp (Γ.pushVar T₂) E₁ E₂ →
                    Subtyp Γ (.arrow T₁ E₁) (.arrow T₂ E₂)
  | consumer      : Subtyp (Γ.pushCVar .shared .unbound) T₂ T₁ →
                    Subtyp Γ E₁ E₂ →
                    Subtyp Γ (.consumer T₁ E₁) (.consumer T₂ E₂)
  | poly          : Subtyp Γ S₂ S₁ →
                    Subtyp (Γ.pushTVar S₂) E₁ E₂ →
                    Subtyp Γ (.poly S₁ E₁) (.poly S₂ E₂)
  | cpoly         : Subbound Γ B₂ B₁ →
                    Subtyp (Γ.pushCVar .shared B₂) E₁ E₂ →
                    Subtyp Γ (.cpoly a B₁ E₁) (.cpoly a B₂ E₂)
  -- Capturing types
  | capt          : Subcapt Γ C₁ C₂ → Subtyp Γ S₁ S₂ →
                    Subtyp Γ (.capt C₁ S₁) (.capt C₂ S₂)
  -- Existential result types
  | typ           : Subtyp Γ T₁ T₂ → Subtyp Γ (.typ T₁) (.typ T₂)
  | exi           : Subtyp (Γ.pushCVar .shared .unbound) T₁ T₂ →
                    Subtyp Γ (.exi T₁) (.exi T₂)

/-- Context weakening/widening across alternative pattern arms (`Δ_arm ≤ Δ_join`):
    allows covariant widening of pattern-bound variable types and demotion of
    consumable authorities so only rights valid in *both* arms survive. -/
inductive CtxJoinLe : Ctx s → Ctx s → Prop where
  | empty    : CtxJoinLe .empty .empty
  | pushVar  : CtxJoinLe Γ₁ Γ₂ → Subtyp Γ₁ T₁ T₂ →
               CtxJoinLe (.pushVar Γ₁ T₁) (.pushVar Γ₂ T₂)
  | pushTVar : CtxJoinLe Γ₁ Γ₂ →
               CtxJoinLe (.pushTVar Γ₁ S) (.pushTVar Γ₂ S)
  | pushCVar : CtxJoinLe Γ₁ Γ₂ →
               (a₂ ≠ .consumed → a₁ = a₂) →
               CtxJoinLe (.pushCVar Γ₁ a₁ B) (.pushCVar Γ₂ a₂ B)

theorem CtxJoinLe.refl (Γ : Ctx s) : CtxJoinLe Γ Γ := by
  induction Γ with
  | empty => exact .empty
  | pushVar _ _ ih => exact .pushVar ih .refl
  | pushTVar _ _ ih => exact .pushTVar ih
  | pushCVar _ _ _ ih => exact .pushCVar ih (fun _ => rfl)

/-- Two-exit pattern typing and separation judgment:
    `ChecksPat Γ₀ w₁ Δ₁ loc₁ T p step Δ₂ loc₂ U_yes U_no mask`
    checks pattern `p : Pat s s₁ s₂` against scrutinee type `T : Ty .capt s₁`:
    - `Γ₀ : Ctx s` is the incoming outer context; `mask` marks outer roots consumed on match.
    - `w₁ : Rename s s₁` embeds outer scope `s` into `s₁`; `step : Rename s₁ s₂` weakens `s₁` to `s₂`.
    - `loc₁ : CaptureSet s₁` and `loc₂ : CaptureSet s₂` track pattern-local capabilities already
      paid for by enclosing `linPair` unpacks.
    - `U_yes, U_no : CaptureSet s` are the outer use budgets on match (`yes`) and mismatch (`no`). -/
inductive ChecksPat {s : Sig} :
    {s₁ s₂ : Sig} →
    Ctx s → Rename s s₁ → Ctx s₁ → CaptureSet s₁ →
    Ty .capt s₁ → Pat s s₁ s₂ →
    Rename s₁ s₂ → Ctx s₂ → CaptureSet s₂ →
    CaptureSet s → CaptureSet s → (BVar s .cvar → Bool) → Prop where
  | wild :
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T .wild
        Rename.id Δ₁ loc₁ {} {} (fun _ => false)
  | litBool :
      Subcapt Δ₁ T.captureSet.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ U_ro →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.litBool b)
        Rename.id Δ₁ loc₁ U_ro U_ro (fun _ => false)
  | litNat :
      Subcapt Δ₁ T.captureSet.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ U_ro →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.litNat n)
        Rename.id Δ₁ loc₁ U_ro U_ro (fun _ => false)
  | stable :
      Γ₀.LookupVar y T_y →
      Subcapt Δ₁ T.captureSet.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ (U_ro ∪ .var (.M .ro) y) →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.stable y)
        Rename.id Δ₁ loc₁ (U_ro ∪ .var (.M .ro) y) (U_ro ∪ .var (.M .ro) y) (fun _ => false)
  | bind :
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T p step Δ₂ loc₂ U_yes U_no mask →
      Subtyp Δ₂ (T.rename step) T_bind →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.bind p)
        (step.comp Rename.succ) (Δ₂.pushVar T_bind) (loc₂.rename Rename.succ)
        U_yes U_no mask
  | unbox :
      Subtyp Δ₁ T (.capt C_box (.box T_inner)) →
      Subcapt Δ₁ (C_box.applyRO ∪ T_inner.captureSet) ((U_open.rename w₁) ∪ loc₁) →
      U_open.isAccessOnly = true →
      Usable Γ₀ U_open →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T_inner p step Δ₂ loc₂ U_yes U_no mask →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.unbox p)
        step Δ₂ loc₂ (U_open ∪ U_yes) (U_open ∪ U_no) mask
  | typed :
      TagRefine S κ S' →
      Subcapt Δ₁ C.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ U_ro →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ (.capt C S') p step Δ₂ loc₂ U_yes U_no mask →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ (.capt C S) (.typed κ p)
        step Δ₂ loc₂ (U_ro ∪ U_yes) (U_ro ∪ U_no) mask
  | inl :
      Subtyp Δ₁ T (.capt C (.sum T₁ T₂)) →
      Subcapt Δ₁ C.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ U_ro →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T₁ p step Δ₂ loc₂ U_yes U_no mask →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.inl p)
        step Δ₂ loc₂ (U_ro ∪ U_yes)
        (if p.isStructural then U_ro else (U_ro ∪ U_no)) mask
  | inr :
      Subtyp Δ₁ T (.capt C (.sum T₁ T₂)) →
      Subcapt Δ₁ C.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ U_ro →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T₂ p step Δ₂ loc₂ U_yes U_no mask →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.inr p)
        step Δ₂ loc₂ (U_ro ∪ U_yes)
        (if p.isStructural then U_ro else (U_ro ∪ U_no)) mask
  | pair :
      Subtyp Δ₁ T (.capt C (.prod T₁ T₂)) →
      Subcapt Δ₁ C.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ U_ro →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T₁ p₁ step₁ Δ₂ loc₂ U_yes₁ U_no₁ mask₁ →
      SeqComp Γ₀ U_yes₁ mask₁ U_yes₂ →
      SeqComp Γ₀ U_yes₁ mask₁ U_no₂ →
      ChecksPat (Γ₀.demoteMask mask₁) (w₁.comp step₁) Δ₂ loc₂ (T₂.rename step₁) p₂
        step₂ Δ₃ loc₃ U_yes₂ U_no₂ mask₂ →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.pair p₁ p₂)
        (step₁.comp step₂) Δ₃ loc₃
        (U_ro ∪ U_yes₁ ∪ U_yes₂)
        (if (p₁.pair p₂).isStructural then U_ro else (U_ro ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂))
        (fun c => mask₁ c || mask₂ c)
  | linPair {s₁ s₂ s₃ : Sig} {w₁ : Rename s s₁} {Δ₁ : Ctx s₁} {loc₁ C_lin : CaptureSet s₁}
      {T : Ty .capt s₁} {T₁ T₂ : Ty .capt (s₁,C)}
      {mask_loc : BVar s₁ .cvar → Bool}
      {mask₁ mask₂ mask₃ : BVar s .cvar → Bool}
      {U_lin U_ro U_yes₁ U_no₁ U_yes₂ U_no₂ : CaptureSet s}
      {p₁ : Pat s ((s₁,C),C) s₂} {p₂ : Pat s s₂ s₃}
      {step₁ : Rename ((s₁,C),C) s₂} {step₂ : Rename s₂ s₃}
      {Δ₂ : Ctx s₂} {loc₂ : CaptureSet s₂}
      {Δ₃ : Ctx s₃} {loc₃ : CaptureSet s₃} {Γ₀ : Ctx s} :
      Subtyp Δ₁ T (.capt C_lin (.linProd T₁ T₂)) →
      ConsumableCap Δ₁ C_lin →
      DropCover Δ₁ C_lin.applyDrop mask_loc →
      (∀ c, mask₁ c = mask_loc (w₁.var c)) →
      Subcapt Δ₁ (C_lin ∪ C_lin.applyDrop) ((U_lin.rename w₁) ∪ loc₁) →
      Subcapt Δ₁ C_lin.applyRO ((U_ro.rename w₁) ∪ loc₁) →
      U_ro.isAccessOnly = true →
      Usable Γ₀ U_lin →
      Usable Γ₀ U_ro →
      DropCover Γ₀ U_lin mask₁ →
      ChecksPat (Γ₀.demoteMask mask₁)
        (w₁.comp ((@Rename.succ s₁ .cvar).comp (@Rename.succ (s₁,C) .cvar)))
        (((Δ₁.demoteMask mask_loc).pushCVar .consumable .unbound).pushCVar .consumable .unbound)
        (((loc₁.rename Rename.succ).rename Rename.succ) ∪
          .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
          .cvar (.M .epsilon) .here ∪ .cvar .drop .here)
        (T₁.rename Rename.succ) p₁
        step₁ Δ₂ loc₂ U_yes₁ U_no₁ mask₂ →
      SeqComp Γ₀ U_lin mask₁ U_yes₁ →
      SeqComp Γ₀ U_lin mask₁ U_no₁ →
      SeqComp (Γ₀.demoteMask mask₁) U_yes₁ mask₂ U_yes₂ →
      SeqComp (Γ₀.demoteMask mask₁) U_yes₁ mask₂ U_no₂ →
      ChecksPat ((Γ₀.demoteMask mask₁).demoteMask mask₂)
        ((w₁.comp ((@Rename.succ s₁ .cvar).comp (@Rename.succ (s₁,C) .cvar))).comp step₁)
        Δ₂ loc₂
        ((T₂.rename (Rename.succ.lift (k := .cvar))).rename step₁) p₂
        step₂ Δ₃ loc₃ U_yes₂ U_no₂ mask₃ →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.linPair p₁ p₂)
        (((@Rename.succ s₁ .cvar).comp (@Rename.succ (s₁,C) .cvar)).comp (step₁.comp step₂)) Δ₃ loc₃
        (U_lin ∪ U_yes₁ ∪ U_yes₂)
        (if (p₁.linPair p₂).isStructural then U_ro else (U_lin ∪ U_no₁ ∪ U_yes₁ ∪ U_no₂))
        (fun c => mask₁ c || mask₂ c || mask₃ c)
  | alt_structural :
      p₁.isStructural = true →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T p₁ step Δ₂_a loc₂_a U_yes₁ U_no₁ mask₁ →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T p₂ step Δ₂_b loc₂_b U_yes₂ U_no₂ mask₂ →
      CtxJoinLe Δ₂_a Δ₂ →
      CtxJoinLe Δ₂_b Δ₂ →
      Subcapt Δ₂_a loc₂ loc₂_a →
      Subcapt Δ₂_b loc₂ loc₂_b →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.alt p₁ p₂)
        step Δ₂ loc₂
        (U_yes₁ ∪ U_no₁ ∪ U_yes₂)
        (U_no₁ ∪ U_no₂)
        (fun c => mask₁ c || mask₂ c)
  | alt_general :
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T p₁ step Δ₂_a loc₂_a U_yes₁ U_no₁ mask₁ →
      DropCover Γ₀ (U_yes₁ ∪ U_no₁) mask₁ →
      SeqComp Γ₀ (U_yes₁ ∪ U_no₁) mask₁ U_yes₂ →
      SeqComp Γ₀ (U_yes₁ ∪ U_no₁) mask₁ U_no₂ →
      ChecksPat (Γ₀.demoteMask mask₁) w₁ Δ₁ loc₁ T p₂ step Δ₂_b loc₂_b U_yes₂ U_no₂ mask₂ →
      CtxJoinLe Δ₂_a Δ₂ →
      CtxJoinLe Δ₂_b Δ₂ →
      Subcapt Δ₂_a loc₂ loc₂_a →
      Subcapt Δ₂_b loc₂ loc₂_b →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.alt p₁ p₂)
        step Δ₂ loc₂
        (U_yes₁ ∪ U_no₁ ∪ U_yes₂)
        (U_yes₁ ∪ U_no₁ ∪ U_no₂)
        (fun c => mask₁ c || mask₂ c)
  | view_dep :
      -- Path-dependent custom extractor `f(z)` on outer path `z`
      Γ₀.LookupVar f (.capt C_f (.arrow T_param (.typ (.capt D_res (.sum T_fail T_ok))))) →
      Γ₀.LookupVar z T_z →
      Subtyp Δ₁ T ((T_z.refineCaptureSet (.var (.M .epsilon) z)).rename w₁) →
      Subtyp Γ₀ (T_z.refineCaptureSet (.var (.M .epsilon) z)) T_param →
      Usable Γ₀ (.var (.M .epsilon) f ∪ .var (.M .epsilon) z) →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ ((T_ok.subst (Subst.openVar z)).rename w₁) p
        step Δ₂ loc₂ U_yes U_no mask →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.view f p)
        step Δ₂ loc₂
        (.var (.M .epsilon) f ∪ .var (.M .epsilon) z ∪ U_yes)
        (.var (.M .epsilon) f ∪ .var (.M .epsilon) z ∪ U_no)
        mask
  | view_val {T_ok₀ : Ty .capt s} :
      -- Value/nested custom extractor `f(v)` with non-dependent result payload `T_ok₀`
      Γ₀.LookupVar f (.capt C_f (.arrow T_param (.typ (.capt D_res (.sum T_fail (T_ok₀.rename Rename.succ)))))) →
      Subtyp Δ₁ T (T_param.rename w₁) →
      Subcapt Δ₁ T.captureSet ((U_arg.rename w₁) ∪ loc₁) →
      U_arg.isAccessOnly = true →
      Usable Γ₀ (.var (.M .epsilon) f ∪ U_arg) →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ (T_ok₀.rename w₁) p
        step Δ₂ loc₂ U_yes U_no mask →
      ChecksPat Γ₀ w₁ Δ₁ loc₁ T (.view f p)
        step Δ₂ loc₂
        (.var (.M .epsilon) f ∪ U_arg ∪ U_yes)
        (.var (.M .epsilon) f ∪ U_arg ∪ U_no)
        mask

/-- Expression typing and separation judgment `U # Γ ⊢ e : E`. -/
inductive HasType : CaptureSet s → Ctx s → Exp s → Ty .exi s → Prop where
  | var :
      Γ.LookupVar x T →
      Usable Γ (.var (.M .epsilon) x) →
      HasType {} Γ (.var x) (.typ (T.refineCaptureSet (.var (.M .epsilon) x)))
  | var_pure :
      Γ.LookupVar x (.capt C S) →
      S.isPureShape = true →
      Usable Γ (.var (.M .ro) x) →
      HasType {} Γ (.var x) (.typ (.pure S))
  | unit :
      HasType {} Γ .unit (.typ (.pure .unit))
  | litBool :
      HasType {} Γ (.litBool b) (.typ (.pure .bool))
  | litNat :
      HasType {} Γ (.litNat n) (.typ (.pure .nat))
  | box :
      HasType {} Γ (.var x) (.typ T) →
      HasType {} Γ (.box x) (.typ (.pure (.box T)))
  | unbox :
      HasType {} Γ (.var x) (.typ (.capt C_box (.box T))) →
      Usable Γ (C_box.applyRO ∪ T.captureSet) →
      HasType (C_box.applyRO ∪ T.captureSet) Γ (.unbox x) (.typ T)
  | pair :
      HasType {} Γ (.var x) (.typ T₁) →
      HasType {} Γ (.var y) (.typ T₂) →
      HasType {} Γ (.pair x y) (.typ (.capt (T₁.captureSet ∪ T₂.captureSet) (.prod T₁ T₂)))
  | mkLinPair {T₁ T₂ : Ty .capt (s,C)} {C₁ C₂ : CaptureSet s} :
      ConsumableCap Γ C₁ →
      ConsumableCap Γ C₂ →
      DisjointCap Γ C₁ C₂ →
      HasType {} Γ (.var x) (.typ (T₁.subst (Subst.openCVar C₁))) →
      HasType {} Γ (.var y) (.typ (T₂.subst (Subst.openCVar C₂))) →
      Usable Γ (C₁ ∪ C₂ ∪ C₁.applyDrop ∪ C₂.applyDrop) →
      HasType (C₁ ∪ C₂ ∪ C₁.applyDrop ∪ C₂.applyDrop) Γ (.mkLinPair x y)
        (.exi (.capt (.cvar (.M .epsilon) .here)
          (.linProd (T₁.rename (Rename.succ.lift (k := .cvar)))
                    (T₂.rename (Rename.succ.lift (k := .cvar))))))
  | inl :
      HasType {} Γ (.var x) (.typ T₁) →
      HasType {} Γ (.inl x) (.typ (.capt T₁.captureSet (.sum T₁ T₂)))
  | inr :
      HasType {} Γ (.var x) (.typ T₂) →
      HasType {} Γ (.inr x) (.typ (.capt T₂.captureSet (.sum T₁ T₂)))
  | alloc :
      HasType {} Γ (.var x) (.typ (.pure .nat)) →
      HasType {} Γ (.alloc x) (.exi (.capt (.cvar (.M .epsilon) .here) .cell))
  | mkReader :
      Γ.LookupVar x (.capt C .cell) →
      Usable Γ (.var (.M .ro) x) →
      HasType {} Γ (.mkReader x) (.typ (.capt (.var (.M .ro) x) .reader))
  | read :
      HasType {} Γ (.var x) (.typ (.capt (.var (.M .epsilon) x) .reader)) →
      Usable Γ (.var (.M .ro) x) →
      HasType (.var (.M .ro) x) Γ (.read x) (.typ (.pure .nat))
  | write :
      HasType {} Γ (.var x) (.typ (.capt (.var (.M .epsilon) x) .cell)) →
      HasType {} Γ (.var y) (.typ (.pure .nat)) →
      Usable Γ (.var (.M .epsilon) x) →
      HasType (.var (.M .epsilon) x) Γ (.write x y) (.typ (.pure .unit))
  | drop :
      Γ.LookupVar x (.capt C .cell) →
      ConsumableCap Γ C →
      Usable Γ (.var (.M .epsilon) x ∪ C ∪ C.applyDrop) →
      HasType (.var (.M .epsilon) x ∪ C ∪ C.applyDrop) Γ (.drop x) (.typ (.pure .unit))
  | abs {keep : BVar s .cvar → Bool} :
      C.isAccessOnly = true →
      Usable Γ C →
      (∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C) →
      HasType (C.rename Rename.succ ∪ .var (.M .epsilon) .here)
        ((Γ.demoteMask (fun c => !keep c)).pushVar T₁) e E₂ →
      HasType {} Γ (.abs e) (.typ (.capt C (.arrow T₁ E₂)))
  | consumer {keep : BVar s .cvar → Bool} :
      C.isAccessOnly = true →
      Usable Γ C →
      (∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C) →
      HasType
        (((C.rename Rename.succ).rename Rename.succ) ∪
          .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here) ∪
          .var (.M .epsilon) .here)
        (((Γ.demoteMask (fun c => !keep c)).pushCVar .consumable .unbound).pushVar T₁) e
        ((E₂.rename Rename.succ).rename Rename.succ) →
      HasType {} Γ (.consumer e) (.typ (.capt C (.consumer T₁ E₂)))
  | tabs {keep : BVar s .cvar → Bool} :
      C.isAccessOnly = true →
      Usable Γ C →
      (∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C) →
      HasType (C.rename Rename.succ)
        ((Γ.demoteMask (fun c => !keep c)).pushTVar S₁) e E₂ →
      HasType {} Γ (.tabs e) (.typ (.capt C (.poly S₁ E₂)))
  | cabs {keep : BVar s .cvar → Bool} :
      C.isAccessOnly = true →
      Usable Γ C →
      (∀ c, keep c = true → Subcapt Γ (.cvar (.M .epsilon) c) C) →
      HasType (C.rename Rename.succ ∪ .cvar (.M .epsilon) .here)
        ((Γ.demoteMask (fun c => !keep c)).pushCVar (Authority.ofParam a) B) e E₂ →
      HasType {} Γ (.cabs e) (.typ (.capt C (.cpoly a B E₂)))
  | app :
      HasType {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.arrow T₁ E₂))) →
      Γ.LookupVar x T_x →
      Subtyp Γ (T_x.refineCaptureSet (.var (.M .epsilon) x)) T₁ →
      Usable Γ (.var (.M .epsilon) f ∪ .var (.M .epsilon) x) →
      HasType (.var (.M .epsilon) f ∪ .var (.M .epsilon) x) Γ (.app f x)
        (E₂.subst (Subst.openVar x))
  | consumerApp {C_arg : CaptureSet s} :
      ConsumableCap Γ C_arg →
      DisjointCap Γ C_arg (.var (.M .epsilon) f) →
      HasType {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.consumer T₁ E₂))) →
      Γ.LookupVar x T_x →
      Subtyp Γ (T_x.refineCaptureSet (.var (.M .epsilon) x)) (T₁.subst (Subst.openCVar C_arg)) →
      Usable Γ (.var (.M .epsilon) f ∪ .var (.M .epsilon) x ∪ C_arg ∪ C_arg.applyDrop) →
      HasType (.var (.M .epsilon) f ∪ .var (.M .epsilon) x ∪ C_arg ∪ C_arg.applyDrop) Γ (.consumerApp f x) E₂
  | tapp :
      HasType {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.poly S₁ E₂))) →
      Subtyp Γ S S₁ →
      Usable Γ (.var (.M .epsilon) f) →
      HasType (.var (.M .epsilon) f) Γ (.tapp f S) (E₂.subst (Subst.openTVar S))
  | capp_shared :
      HasType {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.cpoly .shared B E₂))) →
      D.isAccessOnly = true →
      Subbound Γ (.bound D) B →
      Usable Γ (.var (.M .epsilon) f ∪ D) →
      HasType (.var (.M .epsilon) f ∪ D) Γ (.capp f D) (E₂.subst (Subst.openCVar D))
  | capp_exclusive :
      HasType {} Γ (.var f) (.typ (.capt (.var (.M .epsilon) f) (.cpoly .exclusive B E₂))) →
      ExclusiveCap Γ D →
      DisjointCap Γ D (.var (.M .epsilon) f) →
      Subbound Γ (.bound D) B →
      Usable Γ (.var (.M .epsilon) f ∪ D) →
      HasType (.var (.M .epsilon) f ∪ D) Γ (.capp f D) (E₂.subst (Subst.openCVar D))
  | pack :
      ConsumableCap Γ C →
      HasType {} Γ (.var x) (.typ (T.subst (Subst.openCVar C))) →
      Usable Γ (C ∪ C.applyDrop) →
      HasType (C ∪ C.applyDrop) Γ (.pack C x) (.exi T)
  | letin :
      HasType U₁ Γ e₁ (.typ T) →
      SeqComp Γ U₁ mask U₂ →
      Usable (Γ.demoteMask mask) U₂ →
      HasType (U₂.rename Rename.succ) ((Γ.demoteMask mask).pushVar T) e₂ (E.rename Rename.succ) →
      HasType (U₁ ∪ U₂) Γ (.letin e₁ e₂) E
  | unpack :
      HasType U₁ Γ e₁ (.exi T) →
      SeqComp Γ U₁ mask U₂ →
      Usable (Γ.demoteMask mask) U₂ →
      HasType
        (((U₂.rename Rename.succ).rename Rename.succ) ∪
          .cvar (.M .epsilon) (.there .here) ∪ .cvar .drop (.there .here))
        (((Γ.demoteMask mask).pushCVar .consumable .unbound).pushVar T) e₂
        ((E.rename Rename.succ).rename Rename.succ) →
      HasType (U₁ ∪ U₂) Γ (.unpack e₁ e₂) E
  | cond :
      HasType {} Γ (.var x) (.typ (.pure .bool)) →
      HasType U₁ Γ e₁ E →
      HasType U₂ Γ e₂ E →
      HasType (U₁ ∪ U₂) Γ (.cond x e₁ e₂) E
  | caseStructural {s_out : Sig} {p : Pat s s s_out} {body : Exp s_out}
      {step : Rename s s_out} {Δ_out : Ctx s_out} {loc_out : CaptureSet s_out} :
      -- [#27644] Guardless structural row: failure exit `U_no` is drop-free,
      -- so consumption in `U_yes` rolls back on fallthrough to `u`!
      p.isStructural = true →
      HasType {} Γ (.var z) (.typ T_z) →
      ChecksPat Γ Rename.id Γ {} T_z p step Δ_out loc_out U_yes U_no mask →
      SeqComp Γ U_yes mask U_body →
      Usable (Γ.demoteMask mask) U_body →
      HasType ((U_body.rename step) ∪ loc_out) Δ_out body (E.rename step) →
      U_no.isAccessOnly = true →
      Usable Γ U_fall →
      HasType U_fall Γ fallback E →
      HasType (U_yes ∪ U_body ∪ U_no ∪ U_fall) Γ (.caseStructural z p body fallback) E
  | caseGeneral {s_out : Sig} {p : Pat s s s_out} {guard body : Exp s_out}
      {step : Rename s s_out} {Δ_out : Ctx s_out} {loc_out loc_body : CaptureSet s_out}
      {mask_guard_loc : BVar s_out .cvar → Bool} :
      -- General row (guarded or non-structural): pattern & guard consumption
      -- persists across fallthrough into `fallback`.
      HasType {} Γ (.var z) (.typ T_z) →
      ChecksPat Γ Rename.id Γ {} T_z p step Δ_out loc_out U_yes U_no mask_pat →
      SeqComp Γ U_yes mask_pat U_guard →
      Usable (Γ.demoteMask mask_pat) U_guard →
      HasType ((U_guard.rename step) ∪ loc_out) Δ_out guard (.typ (.pure .bool)) →
      SeqComp Δ_out ((U_guard.rename step) ∪ loc_out) mask_guard_loc ((U_body.rename step) ∪ loc_body) →
      Subcapt Δ_out loc_body loc_out →
      (∀ c, mask_guard c = mask_guard_loc (step.var c)) →
      Usable ((Γ.demoteMask mask_pat).demoteMask mask_guard) U_body →
      HasType ((U_body.rename step) ∪ loc_body) (Δ_out.demoteMask mask_guard_loc) body (E.rename step) →
      SeqComp Γ (U_yes ∪ U_no ∪ U_guard) (fun c => mask_pat c || mask_guard c) U_fall →
      Usable (Γ.demoteMask (fun c => mask_pat c || mask_guard c)) U_fall →
      HasType U_fall (Γ.demoteMask (fun c => mask_pat c || mask_guard c)) fallback E →
      HasType (U_yes ∪ U_no ∪ U_guard ∪ U_body ∪ U_fall) Γ (.caseGeneral z p guard body fallback) E
  | sub :
      HasType U₁ Γ e E₁ →
      Subcapt Γ U₁ U₂ →
      Subtyp Γ E₁ E₂ →
      Usable Γ U₂ →
      HasType U₂ Γ e E₂

notation:65 U " # " Γ " ⊢ " e " : " E => HasType U Γ e E

end Patterns
