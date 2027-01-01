import IndexTheory.Analysis.SignaturePontryagin4
import IndexTheory.Topology.DeRhamTwoFormPairingInvariance
import IndexTheory.Integration.MetricVolumeBasisOrientation

/-! # Two consequences of the signature formula

* `metricSignatureDensity4_opposite`: reversing the orientation negates the signature
  density. It follows from the orientation-free Pontryagin form and the sign change of the
  metric volume form.
* `integralTopForm_pontryaginForm_changeMetric`: the oriented integral of the Chern–Weil
  Pontryagin form does not depend on the Riemannian metric, because it is three times the
  signature of the de Rham wedge pairing, which does not involve the metric.
-/
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Reversing the orientation negates the signature curvature density. -/
theorem metricSignatureDensity4_opposite
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    metricSignatureDensity4 g o.opposite x = -metricSignatureDensity4 g o x := by
  obtain ⟨b, -, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  have hv : 0 < metricVolumeFormAt g o x b :=
    (metricVolumeFormAt_apply_basis_pos_iff g o x b).mpr hpos
  have h1 := congrArg (fun T => T b) (pontryaginFormAt_eq_smul_metricVolumeFormAt g o x)
  have h2 := congrArg (fun T => T b)
    (pontryaginFormAt_eq_smul_metricVolumeFormAt g o.opposite x)
  simp only [metricVolumeFormAt_opposite, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply, smul_eq_mul] at h1 h2
  have h3 : (metricSignatureDensity4 g o.opposite x + metricSignatureDensity4 g o x) *
      metricVolumeFormAt g o x b = 0 := by
    linear_combination (h2 - h1) / 3
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · linarith

/-- The oriented integral of the Chern–Weil Pontryagin form is the same for every
Riemannian metric on a closed oriented four-manifold. -/
theorem integralTopForm_pontryaginForm_changeMetric [CompactSpace M]
    (g h : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    integralTopForm h o (pontryaginForm h o) = integralTopForm g o (pontryaginForm g o) := by
  have hg := deRham_signature_eq_third_integral_pontryaginForm g o
  have hh := deRham_signature_eq_third_integral_pontryaginForm h o
  rw [deRhamTwoFormPairing_changeMetric g h o] at hh
  linarith

end IndexTheory.Analysis
