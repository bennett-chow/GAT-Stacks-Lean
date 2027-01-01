import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.CoefficientOscillation
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Normalization of the central quadratic form of a uniformly elliptic chart. -/

noncomputable section
open Manifold Bundle Set Metric
open scoped Manifold ContDiff ENNReal Topology InnerProductSpace
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {φ : OpenPartialHomeomorph (Coordinates n) M} {x : M} {r m L : ℝ}

private theorem exists_metric_orthonormal_equiv (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) :
    ∃ A : Coordinates n ≃ₗ[ℝ] TangentSpace (𝓡 n) p,
      ∀ v w, g.inner p (A v) (A w) = inner ℝ v w := by
  let P := TangentSpace (𝓡 n) p
  let : NormedAddCommGroup P := (g.toRiemannianMetric.toCore p).toNormedAddCommGroupOfTopology
    (g.toRiemannianMetric.continuousAt p) (g.toRiemannianMetric.isVonNBounded p)
  let : InnerProductSpace ℝ P := .ofCoreOfTopology (g.toRiemannianMetric.toCore p)
    (g.toRiemannianMetric.continuousAt p) (g.toRiemannianMetric.isVonNBounded p)
  let C : P ≃L[ℝ] Coordinates n := tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) p
  let b := (stdOrthonormalBasis ℝ P).reindex
    (finCongr (C.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))))
  let A : Coordinates n ≃ₗᵢ[ℝ] P := b.repr.symm
  exact ⟨A.toLinearEquiv, A.inner_map_map⟩

/-- A linear change of the coordinate domain normalizes the central form exactly.
Its inverse distortion is bounded by the two original ellipticity constants. -/
theorem IsEllipticChart.exists_normalizing_linearEquiv (H : IsEllipticChart g m L x r φ) :
    ∃ A : Coordinates n ≃L[ℝ] Coordinates n,
      (∀ v, g.inner (φ 0) (mfderiv (𝓡 n) (𝓡 n) φ 0 (A v))
        (mfderiv (𝓡 n) (𝓡 n) φ 0 (A v)) = ‖v‖ ^ 2) ∧
      (∀ v, m * ‖A v‖ ≤ ‖v‖) ∧ ∀ v, ‖v‖ ≤ L * ‖A v‖ := by
  let p := φ 0
  let D : Coordinates n →ₗ[ℝ] TangentSpace (𝓡 n) p := (mfderiv (𝓡 n) (𝓡 n) φ 0).toLinearMap
  have h0 : (0 : Coordinates n) ∈ ball 0 r := mem_ball_self H.chart.radius_pos
  have hD : Function.Injective D := by
    apply (LinearMap.ker_eq_bot.mp _)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hb := H.ellipticity.lower 0 h0 v
    change m ^ 2 * ‖v‖ ^ 2 ≤ g.inner p (D v) (D v) at hb
    rw [hv] at hb
    simp only [map_zero] at hb
    by_contra hne
    have hp := mul_pos (sq_pos_of_pos H.ellipticity.lower_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hne))
    exact hp.not_ge hb
  have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (Coordinates n) = Module.finrank ℝ (TangentSpace (𝓡 n) p)
      from rfl)).mp hD
  let B := LinearEquiv.ofBijective D ⟨hD, hbij⟩
  obtain ⟨T, hT⟩ := exists_metric_orthonormal_equiv g p
  let A := (T.trans B.symm).toContinuousLinearEquiv
  have hd (v) : D (A v) = T v := B.apply_symm_apply (T v)
  have hform (v) : g.inner p (D (A v)) (D (A v)) = ‖v‖ ^ 2 := by
    rw [hd, hT, real_inner_self_eq_norm_sq]
  refine ⟨A, hform, ?_, ?_⟩
  · intro v
    apply (sq_le_sq₀ (mul_nonneg H.ellipticity.lower_pos.le (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, ← hform v]
    exact H.ellipticity.lower 0 h0 (A v)
  · intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg H.ellipticity.upper_nonneg (norm_nonneg _))).mp
    rw [mul_pow, ← hform v]
    exact H.ellipticity.upper 0 h0 (A v)

end DifferentialGeometry.HarmonicRadius
