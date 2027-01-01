/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The Christoffel transformation law for an isometry of bilinear forms

Let `A` and `H` be maps into bilinear forms on a finite-dimensional real normed space `E`, and
let `f` satisfy `H z' = f^* A` near `z`, i.e. `H z' v w = A (f z') (Df z' v) (Df z' w)`. If `A`
is symmetric and nondegenerate at `f z` and `H z` is invertible, then the second derivative of
`f` at `z` is a fixed polynomial expression (`christoffelMap`) in `(H z)⁻¹`, `DH z`, `DA (f z)`
and `Df z`. This is the Koszul formula: with
`T(u, v, w) = DH(u)(v, w) - DA(Df u)(Df v, Df w) = S(u, v, w) + S(u, w, v)`,
`S(u, v, w) = A(D²f(u, v), Df w)`, one has `S(u,v,w) = ½ (T(u,v,w) + T(v,u,w) - T(w,u,v))`.

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4.
-/

set_option autoImplicit false
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Precomposition of a linear functional by `g`, as a continuous linear map in `g`. -/
def isoPreDual : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (compL ℝ E E ℝ).flip

/-- The pullback `Y ↦ Y(g ·, g ·)` of bilinear forms by `g`. -/
def isoPullForm (g : E →L[ℝ] E) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ) (isoPreDual g)).comp
    ((compL ℝ E E (E →L[ℝ] ℝ)).flip g)

/-- The pullback evaluates as `Y (g v) (g w)`. -/
@[simp] theorem isoPullForm_apply (g : E →L[ℝ] E) (Y : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    isoPullForm g Y v w = Y (g v) (g w) := rfl

/-- The pullback `R ↦ R(g ·, g ·, g ·)` of trilinear forms by `g`. -/
def isoPull3 (g : E →L[ℝ] E) (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (isoPullForm g).comp (R.comp g)

/-- The trilinear pullback evaluates as `R (g u) (g v) (g w)`. -/
@[simp] theorem isoPull3_apply (g : E →L[ℝ] E) (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    isoPull3 g R u v w = R (g u) (g v) (g w) := rfl

/-- Flip of the two arguments of a bilinear form, as a continuous linear map. -/
def isoFlipForm : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap

/-- Flip of the first two arguments of a trilinear form, as a continuous linear map. -/
def isoFlip3 : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

/-- The Koszul symmetrization `T ↦ ½ (T(u,v,w) + T(v,u,w) - T(w,u,v))`. -/
def isoKoszul : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + isoFlip3 -
    (compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) isoFlipForm).comp isoFlip3)

/-- The Koszul symmetrization evaluates as `½ (T u v w + T v u w - T w u v)`. -/
theorem isoKoszul_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    isoKoszul T u v w = (1 / 2 : ℝ) * (T u v w + T v u w - T w u v) := by
  simp [isoKoszul, isoFlip3, isoFlipForm]

/-- **The Christoffel expression** `(u, v) ↦ g (P (K (Q - g^* R)) u v)`, where `K` is the Koszul
symmetrization; with `P = (H z)⁻¹`, `Q = DH z`, `R = DA (f z)`, `g = Df z` it is `D²f z`. -/
def christoffelMap (P : (E →L[ℝ] ℝ) →L[ℝ] E) (Q R : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (g : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  (compL ℝ E (E →L[ℝ] ℝ) E (g.comp P)).comp (isoKoszul (Q - isoPull3 g R))

/-- The Christoffel expression evaluates as `g (P (K (Q - g^* R) u v))`. -/
theorem christoffelMap_apply (P : (E →L[ℝ] ℝ) →L[ℝ] E) (Q R : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (g : E →L[ℝ] E) (u v : E) :
    christoffelMap P Q R g u v = g (P (isoKoszul (Q - isoPull3 g R) u v)) := rfl

/-- The Christoffel expression is a smooth function of its four arguments. -/
theorem contDiff_christoffelMap :
    ContDiff ℝ ∞ (fun x : ((E →L[ℝ] ℝ) →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) ×
        (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
      christoffelMap x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hg : ContDiff ℝ ∞ (fun x : ((E →L[ℝ] ℝ) →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) ×
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => x.2.2.2) := by fun_prop
  have hpf : ContDiff ℝ ∞ (fun x : ((E →L[ℝ] ℝ) →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) ×
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => isoPullForm x.2.2.2) := by
    unfold isoPullForm
    exact ((compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)).contDiff.comp
      ((isoPreDual (E := E)).contDiff.comp hg)).clm_comp
      ((compL ℝ E E (E →L[ℝ] ℝ)).flip.contDiff.comp hg)
  have hp3 : ContDiff ℝ ∞ (fun x : ((E →L[ℝ] ℝ) →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) ×
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => isoPull3 x.2.2.2 x.2.2.1) := by
    unfold isoPull3
    have hR : ContDiff ℝ ∞ (fun x : ((E →L[ℝ] ℝ) →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) ×
        (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => x.2.2.1) := by fun_prop
    exact hpf.clm_comp (hR.clm_comp hg)
  unfold christoffelMap
  refine ((compL ℝ E (E →L[ℝ] ℝ) E).contDiff.comp (hg.clm_comp contDiff_fst)).clm_comp ?_
  exact isoKoszul.contDiff.comp ((contDiff_fst.comp contDiff_snd).sub hp3)

/-- **Christoffel transformation law.** If `H z' = (Df z')^* A (f z')` for `z'` near `z`, `f` is
smooth at `z`, `A` and `H` are differentiable at `f z` and `z`, `A (f z)` is symmetric and
injective, and `H z` is invertible, then `D²f z = christoffelMap (H z)⁻¹ (DH z) (DA (f z)) (Df z)`.
-/
theorem fderiv_fderiv_eq_christoffelMap [FiniteDimensional ℝ E] {f : E → E}
    {A H : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} {s : Set E} (hs : s ∈ 𝓝 z)
    (heq : ∀ z' ∈ s, H z' = isoPullForm (fderiv ℝ f z') (A (f z')))
    (hf : ContDiffAt ℝ ∞ f z) (hA : DifferentiableAt ℝ A (f z)) (hH : DifferentiableAt ℝ H z)
    (hAsymm : ∀ p q, A (f z) p q = A (f z) q p) (hAinj : ∀ p, A (f z) p = 0 → p = 0)
    {e : E ≃L[ℝ] (E →L[ℝ] ℝ)} (he : (e : E →L[ℝ] E →L[ℝ] ℝ) = H z) :
    fderiv ℝ (fderiv ℝ f) z = christoffelMap (ContinuousLinearMap.inverse (H z))
      (fderiv ℝ H z) (fderiv ℝ A (f z)) (fderiv ℝ f z) := by
  set g := fderiv ℝ f z
  set F2 := fderiv ℝ (fderiv ℝ f) z
  have hfd : HasFDerivAt f g z := (hf.differentiableAt (by simp)).hasFDerivAt
  have hDf : HasFDerivAt (fderiv ℝ f) F2 z :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsymm : ∀ u v, F2 u v = F2 v u :=
    hf.isSymmSndFDerivAt (by simp)
  have hAf : HasFDerivAt (fun z' => A (f z')) ((fderiv ℝ A (f z)).comp g) z :=
    hA.hasFDerivAt.comp z hfd
  -- the differentiated isometry equation
  have hE1 : ∀ u v w, fderiv ℝ H z u v w =
      fderiv ℝ A (f z) (g u) (g v) (g w) + A (f z) (F2 u v) (g w) + A (f z) (g v) (F2 u w) := by
    intro u v w
    have hφ := (hH.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
      (hasFDerivAt_const w z)
    have hψ := (hAf.clm_apply (hDf.clm_apply (hasFDerivAt_const v z))).clm_apply
      (hDf.clm_apply (hasFDerivAt_const w z))
    have hloc : (fun z' => A (f z') (fderiv ℝ f z' v) (fderiv ℝ f z' w)) =ᶠ[𝓝 z]
        (fun z' => H z' v w) := by
      filter_upwards [hs] with z' hz'
      rw [heq z' hz', isoPullForm_apply]
    have huniq := congrArg (fun L : E →L[ℝ] ℝ => L u)
      ((hψ.congr_of_eventuallyEq hloc.symm).unique hφ)
    simp at huniq
    linarith
  set T := fderiv ℝ H z - isoPull3 g (fderiv ℝ A (f z)) with hTdef
  have hT : ∀ u v w, T u v w = A (f z) (F2 u v) (g w) + A (f z) (F2 u w) (g v) := by
    intro u v w
    simp only [hTdef, sub_apply, isoPull3_apply, hE1 u v w, hAsymm (g v) (F2 u w)]
    ring
  have hK : ∀ u v w, isoKoszul T u v w = A (f z) (F2 u v) (g w) := by
    intro u v w
    rw [isoKoszul_apply, hT, hT, hT, hsymm v u, hsymm v w, hsymm w u, hsymm w v]
    ring
  -- `g` is surjective
  have hHz : ∀ v w, H z v w = A (f z) (g v) (g w) := by
    intro v w
    rw [heq z (mem_of_mem_nhds hs), isoPullForm_apply]
  have hginj : Function.Injective g := by
    intro v₁ v₂ hv
    apply e.injective
    ext w
    have h1 : ∀ v, e v w = A (f z) (g v) (g w) := fun v => by
      rw [← hHz]
      exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w) he
    rw [h1, h1, hv]
  have hgsurj : Function.Surjective g :=
    LinearMap.injective_iff_surjective.mp hginj
  ext u v
  rw [christoffelMap_apply]
  set y := ContinuousLinearMap.inverse (H z) (isoKoszul T u v) with hydef
  have hHy : H z y = isoKoszul T u v := by
    rw [hydef, ← he, inverse_equiv]
    simp
  have hfun : A (f z) (g y) = A (f z) (F2 u v) := by
    ext q
    obtain ⟨w, rfl⟩ := hgsurj q
    rw [← hHz, hHy, hK]
  have hzero : A (f z) (g y - F2 u v) = 0 := by rw [map_sub, hfun, sub_self]
  exact (sub_eq_zero.mp (hAinj _ hzero)).symm

end RicciFlow.Analysis
