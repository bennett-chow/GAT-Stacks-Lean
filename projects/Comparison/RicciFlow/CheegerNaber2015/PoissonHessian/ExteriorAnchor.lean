/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmoothTransfer

/-! # A uniform exterior point for every small interior Dirichlet ball -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure

/-- A positive data-dependent radius suitable at all the interior centers. -/
def anchorRadius (n : ℕ) (v : ℝ) : ℝ :=
  min (1/240) (v / (12 * (euclideanUnitBallVolume n * Real.exp (n-1 : ℕ))))

theorem anchorRadius_pos (n : ℕ) {v : ℝ} (hv : 0 < v) : 0 < anchorRadius n v := by
  unfold anchorRadius
  exact lt_min (by norm_num) (div_pos hv (by positivity [euclideanUnitBallVolume_pos n]))

theorem anchorRadius_le (n : ℕ) (v : ℝ) : anchorRadius n v ≤ 1/240 := min_le_left _ _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
  [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If all of the manifold lay too close to an interior center, the measured unit ball would
violate Bishop's absolute small-ball estimate. This also treats closed manifolds. -/
theorem exists_exterior_anchor (hn : 0 < n) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (p : M) {v : ℝ} (hv : 0 < v)
    (hvol : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p 2) (-((n - 1 : ℕ) : ℝ)))
    {x : M} (hx : x ∈ riemannianBallOf g p (7 / 4)) :
    ∃ z : M, 6 * anchorRadius n v ≤ (riemannianEDistOf g x z).toReal := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let R := anchorRadius n v
  let D := euclideanUnitBallVolume n * Real.exp (n-1 : ℕ)
  have hD : 0 < D := mul_pos (euclideanUnitBallVolume_pos n) (Real.exp_pos _)
  have hR : 0 < R := anchorRadius_pos n hv
  have hR' : R ≤ 1/240 := anchorRadius_le _ _
  have hRv : R * (12*D) ≤ v := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  by_contra! h
  have hc (z : M) : dist x z < 6*R := h z
  have hd : dist p x < 7 / 4 := ENNReal.toReal_lt_of_lt_ofReal hx
  have hglob : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) := by
    intro z
    apply hRic z
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p z)).mpr
    change dist p z < 2
    linarith only [hc z,hd,dist_triangle p x z,hR']
  have hsub : riemannianBallOf g p 1 ⊆ riemannianBallOf g x (6*R) :=
    fun z _ => (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x z)).mpr (hc z)
  have hu := (measure_mono (μ := μ) hsub).trans
    (volume_ball_le_euclidean_pow_of_unit_ricci_deficit hn g hg hglob x
      (by positivity : 0<6*R) (by linarith))
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  change μ.real (riemannianBallOf g p 1) ≤ (ENNReal.ofReal (D*(6*R)^n)).toReal at hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  have hp : (6*R)^n ≤ 6*R := pow_le_of_le_one (by positivity) (by linarith) hn.ne'
  nlinarith only [hvol,hh,hRv,mul_le_mul_of_nonneg_left hp hD.le,hv]

end DifferentialGeometry.PoissonHessian
