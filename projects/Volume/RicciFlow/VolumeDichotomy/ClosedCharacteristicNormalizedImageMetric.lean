/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricImageTransport
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedCoordinateCoefficients
import DifferentialGeometry.Geometry.Metric.Family.OpenSubtypeCoefficients
import DifferentialGeometry.Geometry.Metric.Family.Stationary

/-! # Derived coefficient continuity for the actual normalized image metric -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- A genuine smooth metric on an open coordinate domain has continuous
bilinear coefficients in the fixed model norm. -/
theorem smooth_metric_inner_opens_continuousAt
    {U : TopologicalSpace.Opens A} (g : SmoothRiemannianMetric 𝓘(ℝ, A) U) (p : U) :
    ContinuousAt (show U → A →L[ℝ] A →L[ℝ] ℝ from fun x => g.inner x) p := by
  have hG := metricFamilySmoothOn_stationary g (RealTimeInterval.univ 0)
  have ht : (0 : ℝ) ∈ (RealTimeInterval.univ 0).regular := by
    simp only [RealTimeInterval.univ, mem_univ]
  have hc := MetricFamilySmoothOn.inner_opens_continuousAt hG (q := (0,p)) ht
  exact hc.comp (continuous_const.prodMk continuous_id).continuousAt

set_option backward.isDefEq.respectTransparency false in
/-- Central normalization transports to the actual image metric using the
surjectivity of the given partial-chart differential, not an assumed inverse
metric formula. -/
theorem characteristicPartialImageMetric_center_bounds
    (Φ : PartialDiffeomorph I 𝓘(ℝ, A) M A ∞)
    (g : SmoothRiemannianMetric I M) (p : M) (hp : p ∈ Φ.source)
    (normalized : ∀ v : TangentSpace I p,
      ‖(mfderiv I 𝓘(ℝ, A) Φ p v : A)‖^2 ≤ g.inner p v v ∧
      g.inner p v v ≤ 2*‖(mfderiv I 𝓘(ℝ, A) Φ p v : A)‖^2) :
    ∀ w : A, ‖w‖^2 ≤ (characteristicPartialImageMetric Φ g).inner
        ⟨Φ p,Φ.map_source' hp⟩ w w ∧
      (characteristicPartialImageMetric Φ g).inner
        ⟨Φ p,Φ.map_source' hp⟩ w w ≤ 2*‖w‖^2 := by
  let L := (PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := 𝓘(ℝ, A))
    (n := ∞) Φ hp).mfderivToContinuousLinearEquiv (by simp)
  intro w
  obtain ⟨v,hv⟩ := L.surjective w
  change mfderiv I 𝓘(ℝ, A) Φ p v = w at hv
  rw [← hv, characteristicPartialImageMetric_pullback Φ g p hp]
  exact normalized v

/-- The universal local coordinate constants follow from actual smooth
image-metric coefficients and normalization at one point. The neighborhood
is chosen before tangent directions and before any smoothing tolerance. -/
theorem characteristicPartialImageMetric_eventually_normalized_bounds
    (Φ : PartialDiffeomorph I 𝓘(ℝ, A) M A ∞)
    (g : SmoothRiemannianMetric I M) (p : M) (hp : p ∈ Φ.source)
    (normalized : ∀ v : TangentSpace I p,
      ‖(mfderiv I 𝓘(ℝ, A) Φ p v : A)‖^2 ≤ g.inner p v v ∧
      g.inner p v v ≤ 2*‖(mfderiv I 𝓘(ℝ, A) Φ p v : A)‖^2) :
    ∀ᶠ z in 𝓝 (⟨Φ p,Φ.map_source' hp⟩ : characteristicMetricImageDomain Φ),
      ∀ w : A, ‖w‖/2 ≤ Real.sqrt ((characteristicPartialImageMetric Φ g).inner z w w) ∧
        Real.sqrt ((characteristicPartialImageMetric Φ g).inner z w w) ≤ 2*‖w‖ := by
  exact eventually_normalized_metric_coefficient_bounds
    (fun z => (characteristicPartialImageMetric Φ g).inner z)
    ⟨Φ p,Φ.map_source' hp⟩
    (smooth_metric_inner_opens_continuousAt (characteristicPartialImageMetric Φ g) _)
    (characteristicPartialImageMetric_center_bounds Φ g p hp normalized)

/-- The derived lower image-coefficient bound controls the actual coordinate
differential in the original metric. -/
theorem characteristicPartialImageMetric_forward_norm_bound
    (Φ : PartialDiffeomorph I 𝓘(ℝ, A) M A ∞)
    (g : SmoothRiemannianMetric I M) (p : M) (hp : p ∈ Φ.source)
    (lower : ∀ w : A, ‖w‖/2 ≤ Real.sqrt ((characteristicPartialImageMetric Φ g).inner
      ⟨Φ p,Φ.map_source' hp⟩ w w)) (v : TangentSpace I p) :
    ‖(mfderiv I 𝓘(ℝ, A) Φ p v : A)‖ ≤ 2*Real.sqrt (g.inner p v v) := by
  have h := lower (mfderiv I 𝓘(ℝ, A) Φ p v)
  rw [characteristicPartialImageMetric_pullback Φ g p hp] at h
  linarith

/-- The upper image-coefficient bound controls the actual inverse coordinate
differential, in the same original metric. -/
theorem characteristicPartialImageMetric_inverse_norm_bound
    (Φ : PartialDiffeomorph I 𝓘(ℝ, A) M A ∞)
    (g : SmoothRiemannianMetric I M) (z : characteristicMetricImageDomain Φ)
    (upper : ∀ w : A, Real.sqrt ((characteristicPartialImageMetric Φ g).inner z w w) ≤ 2*‖w‖)
    (v : A) :
    Real.sqrt (g.inner (Φ.symm z.val)
      (mfderiv 𝓘(ℝ, A) I (fun y : characteristicMetricImageDomain Φ => Φ.symm y.val) z v)
      (mfderiv 𝓘(ℝ, A) I (fun y : characteristicMetricImageDomain Φ => Φ.symm y.val) z v)) ≤
      2*‖v‖ := by
  rw [← characteristicPartialImageMetric_inner Φ g z v v]
  exact upper v

set_option backward.isDefEq.respectTransparency false in
/-- The same bound for the literal inverse map on ambient coordinates;
restricting its domain to its open image does not change its differential. -/
theorem characteristicPartialImageMetric_inverse_ambient_norm_bound
    (Φ : PartialDiffeomorph I 𝓘(ℝ, A) M A ∞)
    (g : SmoothRiemannianMetric I M) (z : A) (hz : z ∈ Φ.target)
    (upper : ∀ w : A, Real.sqrt ((characteristicPartialImageMetric Φ g).inner
      (⟨z,hz⟩ : characteristicMetricImageDomain Φ) w w) ≤ 2*‖w‖) (v : A) :
    Real.sqrt (g.inner (Φ.symm z)
      (mfderiv 𝓘(ℝ, A) I Φ.symm z v) (mfderiv 𝓘(ℝ, A) I Φ.symm z v)) ≤ 2*‖v‖ := by
  have backward : MDifferentiableAt 𝓘(ℝ, A) I Φ.symm z :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have inclusion : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, A)
      (Subtype.val : characteristicMetricImageDomain Φ → A) (⟨z,hz⟩ :
        characteristicMetricImageDomain Φ) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, A)) (U := characteristicMetricImageDomain Φ)
      (n := ∞)).mdifferentiableAt (by simp)
  have equal : mfderiv 𝓘(ℝ, A) I
      (fun y : characteristicMetricImageDomain Φ => Φ.symm y.val) (⟨z,hz⟩ :
        characteristicMetricImageDomain Φ) =
      mfderiv 𝓘(ℝ, A) I Φ.symm z := by
    change mfderiv 𝓘(ℝ, A) I (Φ.symm ∘ Subtype.val) (⟨z,hz⟩ : characteristicMetricImageDomain Φ) = _
    rw [mfderiv_comp _ backward inclusion, mfderiv_subtype_val]
    rfl
  have h := characteristicPartialImageMetric_inverse_norm_bound Φ g (⟨z,hz⟩ :
    characteristicMetricImageDomain Φ) upper v
  rw [equal] at h
  exact h
end RicciFlow.VolumeDichotomy
