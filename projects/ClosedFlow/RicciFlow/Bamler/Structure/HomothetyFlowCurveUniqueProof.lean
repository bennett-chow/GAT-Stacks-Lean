/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyFlowVolumeSplit
import DifferentialGeometry.Topology.Manifold.BoundaryIntegralCurve
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Box 2.18, (Hv-1): uniqueness of homothety flow lines on `[0, τ]`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
The target is (Hv-1) `HomothetyFlowCurveUniqueStatement` (`HomothetyFlowVolumeSplit.lean`).

* `isMIntegralCurveOn_Icc_eqOn_of_mem` (generic): for a `C¹` vector field on a Hausdorff
  manifold, two integral curves on `[a, b]` agreeing at one `t₀ ∈ [a, b]` agree on `[a, b]`.
  Forward from `t₀` this is `isMIntegralCurveOn_Icc_eqOn` (foundation, one-sided Grönwall in a
  chart); backward from `t₀` it is the same lemma for the reversed curves `t ↦ γ (-t)`, integral
  curves of `-v` (`IsMIntegralCurveOn.comp_mul`).
* `contMDiff_coneRadialHomothetyField`: `W = -2∇f` is a smooth section (`gradientFun_smooth`).
* `homothetyFlowCurveUnique`: (Hv-1).
-/

set_option autoImplicit false
noncomputable section

open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

section Generic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] [T2Space M]

/-- **Uniqueness of integral curves on a closed interval from an arbitrary time.** For a `C¹`
vector field `v` on a Hausdorff manifold, two integral curves of `v` on `[a, b]` that agree at
some `t₀ ∈ [a, b]` agree on `[a, b]`. -/
theorem isMIntegralCurveOn_Icc_eqOn_of_mem {v : (x : M) → TangentSpace I x} {γ η : ℝ → M}
    {a b t₀ : ℝ}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hη : IsMIntegralCurveOn η v (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (h : γ t₀ = η t₀) : EqOn γ η (Icc a b) := by
  have hright : EqOn γ η (Icc t₀ b) :=
    Topology.Manifold.isMIntegralCurveOn_Icc_eqOn hv (hγ.mono (Icc_subset_Icc_left ht₀.1))
      (hη.mono (Icc_subset_Icc_left ht₀.1)) h
  have hv' : ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, ((-1 : ℝ) • v) x⟩ : TangentBundle I M)) :=
    hv.const_smul_section
  have hsub : Icc (-t₀) (-a) ⊆ {t | t * -1 ∈ Icc a t₀} := fun t ht ↦
    ⟨by simp only [mul_neg, mul_one]; linarith [ht.2],
      by simp only [mul_neg, mul_one]; linarith [ht.1]⟩
  have hleft' : EqOn (γ ∘ (· * -1)) (η ∘ (· * -1)) (Icc (-t₀) (-a)) :=
    Topology.Manifold.isMIntegralCurveOn_Icc_eqOn hv'
      (((hγ.mono (Icc_subset_Icc_right ht₀.2)).comp_mul (-1)).mono hsub)
      (((hη.mono (Icc_subset_Icc_right ht₀.2)).comp_mul (-1)).mono hsub)
      (by simpa only [comp_apply, mul_neg, mul_one, neg_neg] using h)
  have hleft : EqOn γ η (Icc a t₀) := fun t ht ↦ by
    have := hleft' (show -t ∈ Icc (-t₀) (-a) from ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩)
    simpa only [comp_apply, mul_neg, mul_one, neg_neg] using this
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  exact hleft.union hright

end Generic

/-- **`W = -2∇f` is a smooth vector field** for a smooth Riemannian metric and a smooth `f`. -/
theorem contMDiff_coneRadialHomothetyField {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun x ↦ (⟨x, coneRadialHomothetyField g f x⟩ : TangentBundle (𝓡 n) M)) :=
  (gradientFun_smooth (I := 𝓡 n) g f.contMDiff).const_smul_section (a := -(2 : ℝ))

/-- **(Hv-1) `HomothetyFlowCurveUniqueStatement`, PROVED**: two integral curves of `W = -2∇f`
on `[0, τ]` that agree at one time of `[0, τ]` agree on `[0, τ]`. -/
theorem homothetyFlowCurveUnique : HomothetyFlowCurveUniqueStatement := by
  intro n M _ _ _ _ g f τ γ₁ γ₂ hγ₁ hγ₂ t₀ ht₀ h
  exact isMIntegralCurveOn_Icc_eqOn_of_mem
    ((contMDiff_coneRadialHomothetyField g f).of_le (by norm_num)) hγ₁ hγ₂ ht₀ h

end RicciFlow.Bamler.Structure
