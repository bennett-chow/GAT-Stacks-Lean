import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Naturality
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! # Homotheties of the invariant Ricci tensor and its first covariant derivative -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Tensor Tensor0SBundle HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}

structure HasRicciJetBoundOn (g : SmoothRiemannianMetric (𝓡 n) M) (S : Set M) (N D : ℝ) : Prop where
  ricci : ∀ x ∈ S, Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ N
  derivative : ∀ x ∈ S, Real.sqrt (normSq0S g x 3 (metricNablaRic g x)) ≤ D

theorem HasRicciJetBoundOn.mono {S T : Set M} {N D : ℝ} (h : HasRicciJetBoundOn g S N D)
    (hT : T ⊆ S) : HasRicciJetBoundOn g T N D :=
  ⟨fun x hx => h.ricci x (hT hx), fun x hx => h.derivative x (hT hx)⟩

theorem metricNablaRic_scaleMetric (g : SmoothRiemannianMetric (𝓡 n) M) (c : ℝ) (hc : 0 < c) :
    metricNablaRic (scaleMetric c hc g) = metricNablaRic g := by
  have he : metricRicci (scaleMetric c hc g) = metricRicci g := by
    apply DFunLike.ext
    intro x
    exact metricRicciAt_scaleMetric c hc g x
  rw [metricNablaRic_eq_iterCov, metricNablaRic_eq_iterCov g, he, iterCov_scaleMetric]

theorem HasRicciJetBoundOn.rescale {S : Set M} {N D : ℝ} (h : HasRicciJetBoundOn g S N D)
    {t : ℝ} (ht : 0 < t) :
    HasRicciJetBoundOn (scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g) S
      (t ^ 2 * N) (t ^ 3 * D) := by
  constructor
  · intro x hx
    rw [metricRicciAt_scaleMetric, sqrt_normSq0S_scaleMetric_sq _ _ (inv_pos.mpr ht), inv_inv]
    exact mul_le_mul_of_nonneg_left (h.ricci x hx) (sq_nonneg _)
  · intro x hx
    rw [metricNablaRic_scaleMetric, sqrt_normSq0S_scaleMetric_sq _ _ (inv_pos.mpr ht), inv_inv]
    exact mul_le_mul_of_nonneg_left (h.derivative x hx) (pow_nonneg ht.le _)

end DifferentialGeometry
