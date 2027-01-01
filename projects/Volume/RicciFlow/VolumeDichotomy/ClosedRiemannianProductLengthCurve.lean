/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRiemannianProductLengthScalar
import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength

/-! # Actual C¹ curves approximating the intrinsic metric -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The physical speed in the given metric and original manifold model. -/
def metricCurveSpeed (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The speed is continuous, including at its zeroes; it need not be smooth. -/
theorem continuous_metricCurveSpeed (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) : Continuous (metricCurveSpeed g γ) := by
  have hunit : Continuous (fun t : ℝ => (⟨t,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun t : ℝ =>
      (⟨γ t,mfderiv 𝓘(ℝ) I γ t 1⟩ : TangentBundle I M)) :=
    (hγ.continuous_tangentMap le_rfl).comp hunit
  have hc : Continuous (fun t : ℝ =>
      (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ t)
        (g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t 1)
          (mfderiv 𝓘(ℝ) I γ t 1)))) :=
    (g.contMDiff.continuous.comp hγ.continuous).clm_bundle_apply₂
      (F₁ := E) (F₂ := E) hv hv
  have hq : Continuous (fun t : ℝ =>
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht := (continuous_iff_continuousAt.mp hc) t
    rw [FiberBundle.continuousAt_totalSpace] at ht
    exact ht.2
  exact hq.sqrt

/-- The native metric is bounded by the actual scalar speed integral. -/
theorem riemannianEDistOf_le_metricCurveSpeed_integral
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    riemannianEDistOf g (γ 0) (γ 1) ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, metricCurveSpeed g γ t) := by
  exact riemannianEDistOf_le_arcLength g (by norm_num) hγ.contMDiffOn

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Any strict finite upper bound on intrinsic distance has a global C¹ curve
with smaller physical length. No spatial completeness is needed. -/
theorem exists_metricCurveSpeed_integral_lt
    (g : SmoothRiemannianMetric I M) (x y : M) (r : ℝ)
    (hr : riemannianEDistOf g x y < ENNReal.ofReal r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ) I 1 γ ∧
      (∫ t in (0 : ℝ)..1, metricCurveSpeed g γ t) < r := by
  let : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist I x y < ENNReal.ofReal r at hr
  obtain ⟨γ,h0,h1,hγ,hlen,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr (by norm_num : (0 : ℝ) < 1)
  have he := Geodesic.pathELength_eq_arcLength_of_enorm_eq g (by norm_num : (0 : ℝ) ≤ 1)
    ((Geodesic.speedSqrt_integrableOn_Icc_of_C1 g (by norm_num) hγ.contMDiffOn).mono_set
      Ioo_subset_Icc_self) (by
        intro t _
        rw [← ofReal_norm, norm_eq_sqrt_real_inner]
        rfl)
  rw [he] at hlen
  refine ⟨γ,h0,h1,hγ,?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by
    have : 0 < ENNReal.ofReal r := lt_of_le_of_lt (by exact bot_le) hlen
    exact ENNReal.ofReal_pos.mp this)).mp hlen

end RicciFlow.VolumeDichotomy
