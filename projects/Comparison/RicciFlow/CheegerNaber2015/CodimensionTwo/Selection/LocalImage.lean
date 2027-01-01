import RicciFlow.CheegerNaber2015.Slicing.Theorem
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingScaling
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Curvature.RicciLowerScaling
import DifferentialGeometry.Geometry.Measure.BallComparison
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The small-ball form of (1.34), used to select an original good fiber near the cone vertex. -/

noncomputable section
open Bundle Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal Pointwise

namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- The original splitting image of the radius-τ ball misses at most τᵏ times
the unit-scale error in the radius-τ ball about its actual target center. -/
theorem exists_componentSplitting_local_image_coverage (n k : ℕ) (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (p : M) (u : Fin k → M → ℝ) {τ d : ℝ}, 0 < τ → τ ≤ 1 →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) → IsComponentSplittingOnBall g u p (2 * τ) d →
      d ≤ δ → volume (ball (euclideanTuple u p) τ \ euclideanTuple u '' riemannianBallOf g p τ) <
        ENNReal.ofReal (τ ^ k * η) := by
  obtain ⟨δ, hδ, hδ1, hcov⟩ := exists_componentSplitting_image_coverage.{u} n k hn hη
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u τ d hτ hτ1 hRic hu hd
  let c := τ⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hτ)
  have hc1 : 1 ≤ c := one_le_pow₀ ((one_le_inv₀ hτ).mpr hτ1)
  have hroot : Real.sqrt c = τ⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hτ.le)
  let g' := scaleMetric c hc g
  let u' : Fin k → M → ℝ := fun a => τ⁻¹ • u a
  have hh := hu.scaleMetric hc
  rw [hroot, show τ⁻¹ * (2 * τ) = 2 by field_simp] at hh
  have hK : 0 ≤ ((n - 1 : ℕ) : ℝ) * d := mul_nonneg (by positivity) hu.tolerance_pos.le
  rw [neg_mul] at hRic
  have hRic' := hRic.scaleMetric_of_one_le hK c hc1
  have h := hcov M g' (hg.scaleMetric c hc) p u' (by simpa only [neg_mul] using hRic') hh hd
  have hball := riemannianBallOf_scaleMetric c hc g p τ
  rw [hroot, inv_mul_cancel₀ hτ.ne'] at hball
  change riemannianBallOf g' p 1 = _ at hball
  rw [hball] at h
  have htu (z : M) : τ • euclideanTuple u' z = euclideanTuple u z := by
    ext a
    change τ * (τ⁻¹ * u a z) = u a z
    exact mul_inv_cancel_left₀ hτ.ne' _
  let A := ball (euclideanTuple u' p) 1 \ euclideanTuple u' '' riemannianBallOf g p τ
  have himg : τ • (euclideanTuple u' '' riemannianBallOf g p τ) =
      euclideanTuple u '' riemannianBallOf g p τ := by
    change (fun z => τ • z) '' (euclideanTuple u' '' _) = _
    rw [Set.image_image]
    simp only [htu]
  have he : τ • A = ball (euclideanTuple u p) τ \ euclideanTuple u '' riemannianBallOf g p τ := by
    simp only [A, Set.smul_set_sdiff₀ hτ.ne', _root_.smul_ball hτ.ne', htu,
      Real.norm_of_nonneg hτ.le, mul_one, himg]
  rw [← he, Measure.addHaar_smul_of_nonneg volume hτ.le, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hτ.le _)]
  exact (ENNReal.mul_lt_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mpr h

end DifferentialGeometry
