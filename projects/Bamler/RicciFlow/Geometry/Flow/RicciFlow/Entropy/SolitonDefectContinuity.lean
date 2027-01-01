/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.IntrinsicFamilyContinuity
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm

/-! # Joint continuity of the intrinsic Ricci-Hessian defect square -/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The Ricci-Hessian square with any continuous metric shift is jointly
continuous on its physical time domain. The potential is smooth only there. -/
theorem ricciHessian_shift_sq_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hmetric : tensor0SFamilyContinuousOnSet 2 J (fun t x ↦ metricTensorField (g t) x))
    (hRic : tensor0SFamilyContinuousOnSet 2 J (fun t x ↦ metricRicciAt (g t) x))
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ univ))
    (c : ℝ → ℝ) (hc : ContinuousOn c J) :
    ContinuousOn (fun p : ℝ × M ↦ normSq0S (g p.1) p.2 2
      (metricRicciAt (g p.1) p.2 + hessTensorAt (g p.1) (f p.1) p.2 -
        c p.1 • metricTensor0S (g p.1) p.2)) (J ×ˢ univ) := by
  have hH := hessTensorAt_family_continuousOn g hJ hg f hf
  have hC : Continuous (fun q : {t : ℝ // t ∈ J} × M ↦ -c q.1.1) :=
    ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_fst).neg
  have hshift := tensor0SFamilyContinuousOnSet.smul (f := fun t (_ : M) ↦ -c t) hC hmetric
  have hsum := (hRic.add hH).add hshift
  have hsum' : tensor0SFamilyContinuousOnSet 2 J (fun t x ↦
      metricRicciAt (g t) x + hessTensorAt (g t) (f t) x - c t • metricTensor0S (g t) x) := by
    apply hsum.congr
    intro t _ x
    have he : metricTensorField (g t) x = metricTensor0S (g t) x := by
      ext v
      rw [metricTensorField_apply, metricTensor0S_apply]
    rw [he, neg_smul, sub_eq_add_neg]
  have hn := continuous_normSq0S_family g _ hmetric hsum'
  rw [continuousOn_iff_continuous_domRestrict]
  let pull : {p : ℝ × M // p ∈ J ×ˢ univ} → {t : ℝ // t ∈ J} × M :=
    fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
  have hpull : Continuous pull :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p ↦ p.2.1)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hz := hn.comp hpull
  exact hz

end DifferentialGeometry.PDE.RicciFlow.Entropy
