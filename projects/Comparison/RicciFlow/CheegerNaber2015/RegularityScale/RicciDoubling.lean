/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling
import RicciFlow.CheegerNaber2015.Slicing.Covering.VariationCharge

/-! # The dimensional volume factors needed in the §7.1 cover -/

noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RegularityScale
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

def unitDoublingFactor (n : ℕ) : ℝ := doublingConstant n (4 * ((n : ℝ) - 1))

theorem unitDoublingFactor_pos {n : ℕ} (hn : 2 ≤ n) : 0 < unitDoublingFactor n := by
  apply doublingConstant_pos _ _ hn
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem volume_double_of_ricci_lower (hn : 2 ≤ n) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1)))
    (x : M) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g x (2*a)) ≤
      ENNReal.ofReal (unitDoublingFactor n) * riemannianVolumeMeasure (𝓡 n) M g
        (riemannianBallOf g x a) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hk : -(4*((n:ℝ)-1)) / (2*a) ^ 2 ≤ -((n:ℝ)-1) := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<2*a))).mpr
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) (by linarith : 2*a ≤ 2) 2
    nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ (n : ℝ)-1)]
  have h := riemannianBallOf_volume_doubling g hg x (by simpa only [hdim] using hn)
    (a := 4*((n : ℝ)-1))
    (by linarith) ha (by linarith : a ≤ 2*a) le_rfl (fun y _ v =>
      (mul_le_mul_of_nonneg_right hk (metric_inner_self_nonneg g y v)).trans
        (hRic y (mem_univ y) v))
  simpa only [hdim, unitDoublingFactor] using h

theorem volume_sixfold_of_ricci_lower (hn : 2 ≤ n) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1)))
    (x : M) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 48) :
    riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g x (6*a)) ≤
      (ENNReal.ofReal (unitDoublingFactor n)) ^ 3 *
        riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g x a) := by
  apply measure_sixfold_ball_le_of_doubling g _ x ha (by linarith)
    (ENNReal.ofReal (unitDoublingFactor n))
  exact fun r hr _ hr1 => volume_double_of_ricci_lower hn g hg hRic x hr (by linarith)

end DifferentialGeometry.RegularityScale
