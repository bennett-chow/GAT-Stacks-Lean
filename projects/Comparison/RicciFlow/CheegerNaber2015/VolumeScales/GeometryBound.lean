/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors, RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.Geometry
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count

/-!
# Uniform bound on the logarithmic volume ratio near a noncollapsed ball

At x ∈ B₂(p), the ball B₃(x) contains B₁(p). Monotonicity at x and an
upper bound on the model volume then give (8.18) with an explicit constant.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open BonnetMyers
open DifferentialGeometry.Integral.Measure

/-- The volume of a hyperbolic model ball is at most the Euclidean volume times
an explicit exponential depending on the curvature bound and observation radius. -/
theorem modelVolume_neg_le_euclidean_mul_exp (n : ℕ) {δ D r : ℝ} (hδ : 0 ≤ δ)
    (hD : δ ≤ D) (hr : 0 ≤ r) :
    modelVolume (-δ) n r ≤ modelVolume 0 n r * Real.exp (Real.sqrt D * (n - 1 : ℕ) * r) := by
  let q := Real.sqrt δ
  let d := n - 1
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hqD : q ≤ Real.sqrt D := Real.sqrt_le_sqrt hD
  have hzero : hyperbolicRadialVolume 0 d r = ∫ t in (0 : ℝ)..r, t ^ d := by
    simp [hyperbolicRadialVolume, hyperbolicDensity, hyperbolicSn]
  have hrad : hyperbolicRadialVolume q d r ≤
      hyperbolicRadialVolume 0 d r * Real.exp (Real.sqrt D * d * r) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..r, t ^ d * Real.exp (Real.sqrt D * d * r) := by
        apply intervalIntegral.integral_mono_on hr
          ((hyperbolicDen_continuous q d).intervalIntegrable _ _)
          (((continuous_id.pow d).mul continuous_const).intervalIntegrable _ _)
        intro t ht
        refine (hyperbolicDen_le d hq ht.1).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.1 d))
        apply Real.exp_le_exp.mpr
        exact mul_le_mul (mul_le_mul_of_nonneg_right hqD (Nat.cast_nonneg _)) ht.2 ht.1
          (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by rw [intervalIntegral.integral_mul_const, ← hzero]
  rw [modelVolume_eq_hypRadVol_of_nonpos (-δ) n r (neg_nonpos.mpr hδ),
    modelVolume_eq_hypRadVol_of_nonpos 0 n r le_rfl]
  simp only [neg_neg, neg_zero, Real.sqrt_zero, mul_assoc]
  rw [mul_assoc] at hrad
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad
    (euclideanUnitBallVolume_pos n).le) (Nat.cast_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In dimension four, a lower unit-ball volume at p bounds the log ratio at
radii at most three about every x in B₂(p), uniformly over curvature parameters 0 ≤ δ ≤ D. -/
theorem logVolumeRatio_le_of_recenter (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    {δ D v : ℝ} (hδ : 0 ≤ δ) (hD : δ ≤ D) (hv : 0 < v)
    (hRic : RicciBoundedBelow g (-3 * δ)) (p : M)
    (hnc : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 2)
    {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    logVolumeRatio g δ x r ≤
      Real.log ((euclideanUnitBallVolume 4 * 3 ^ 4 * Real.exp (Real.sqrt D * 9)) / v) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hRic' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) := by
    simpa [hn] using hRic
  have hsub : riemannianBallOf g p 1 ⊆ riemannianBallOf g x 3 := by
    intro y hy
    change riemannianEDistOf g p x < ENNReal.ofReal 2 at hx
    change riemannianEDistOf g p y < ENNReal.ofReal 1 at hy
    change riemannianEDistOf g x y < ENNReal.ofReal 3
    rw [riemannianEDistOf_comm] at hx
    calc
      _ ≤ _ := riemannianEDistOf_triangle g x p y
      _ < ENNReal.ofReal 2 + ENNReal.ofReal 1 := ENNReal.add_lt_add hx hy
      _ = _ := by norm_num
  have hcomp := (riemannianBallOf_volume_model_comparison g hg (-δ) hRic' x
    (by norm_num : (0 : ℝ) < 3) le_rfl (fun h => (not_lt_of_ge (neg_nonpos.mpr hδ) h).elim)).2
  have hmass := hnc.trans (measureReal_mono hsub (hcomp.trans_lt ENNReal.ofReal_lt_top).ne)
  have hmod : 0 < modelVolume (-δ) 4 3 := modelVolume_pos (by norm_num) (by norm_num)
    ⟨by norm_num, fun h => (not_lt_of_ge (neg_nonpos.mpr hδ) h).elim⟩
  have hub := modelVolume_neg_le_euclidean_mul_exp 4 hδ hD (by norm_num : (0 : ℝ) ≤ 3)
  rw [modelVolume_zero 4 3 (by norm_num)] at hub
  norm_num only [Nat.reduceSub, Nat.cast_ofNat] at hub
  rw [mul_assoc] at hub
  have hub' : modelVolume (-δ) 4 3 ≤
      euclideanUnitBallVolume 4 * 3 ^ 4 * Real.exp (Real.sqrt D * 9) := by
    convert hub using 1
    ring_nf
  refine (logVolumeRatio_monotoneOn g hg hδ hRic' x hr
    (by norm_num : (0 : ℝ) < 3) hr3).trans ?_
  unfold logVolumeRatio
  rw [hn, ← Real.log_inv, inv_div]
  exact Real.log_le_log (div_pos hmod (hv.trans_le hmass))
    (div_le_div₀ (hmod.le.trans hub') hub' hv hmass)

/-- In dimension four, a lower unit-ball volume at p bounds the log ratio at
unit radius about every x in B₂(p), uniformly over curvature parameters 0 ≤ δ ≤ D. -/
theorem logVolumeRatio_one_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    {δ D v : ℝ} (hδ : 0 ≤ δ) (hD : δ ≤ D) (hv : 0 < v)
    (hRic : RicciBoundedBelow g (-3 * δ)) (p : M)
    (hnc : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 2) :
    logVolumeRatio g δ x 1 ≤
      Real.log ((euclideanUnitBallVolume 4 * 3 ^ 4 * Real.exp (Real.sqrt D * 9)) / v) :=
  logVolumeRatio_le_of_recenter g hg hn hδ hD hv hRic p hnc hx (by norm_num) (by norm_num)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
