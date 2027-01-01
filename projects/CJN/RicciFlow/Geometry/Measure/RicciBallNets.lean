/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.CompletenessCompatibility
import RicciFlow.Geometry.Comparison.MovingBallAverages
import RicciFlow.CheegerNaber2015.Laplacian.Topology.MetricSpace.SeparatedCover

/-! Ricci volume comparison constructs finite inner-ball nets and
positive-volume patches with explicit dimension and curvature-scale bounds.
Absolute noncollapse is not required. -/

noncomputable section
open Bundle Manifold Set Filter _root_.MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.Geometry
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian.BonnetMyers Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Relative Ricci volume comparison constructs a finite inner-ball net
with dimension-and-scale cardinal control and positive-volume patches.
No absolute noncollapse assumption or supplied covering number is needed. -/
theorem exists_inner_ball_net_with_volume_control
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (o : M)
    {q r a η : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2)) :
    let μ := riemannianVolumeMeasure I M g
    let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (4 / η) ^ Module.finrank ℝ E
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o (r / 2) ∧
      (∀ x ∈ riemannianBallOf g o (r / 2), ∃ z ∈ s, dist x z ≤ η * r) ∧
      (s.card : ℝ≥0∞) ≤ ENNReal.ofReal D ∧
      ∀ z ∈ s, riemannianBallOf g z (η * r / 2) ⊆ riemannianBallOf g o r ∧
        μ (riemannianBallOf g o r) / ENNReal.ofReal D ≤
          μ (riemannianBallOf g z (η * r / 2)) := by
  classical
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (4 / η) ^ Module.finrank ℝ E
  have hD : 0 < D := by positivity
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hedist (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
  have hball (x : M) (s : ℝ) : riemannianBallOf g x s = Metric.ball x s := by
    ext y
    change riemannianEDistOf g x y < ENNReal.ofReal s ↔ dist y x < s
    rw [hedist, edist_lt_ofReal, dist_comm]
  let σ : ℝ≥0 := ⟨η * r, mul_nonneg hη.le hr.le⟩
  have hσ : σ ≠ 0 := by
    intro hh
    have he := congrArg (fun v : ℝ≥0 => (v : ℝ)) hh
    exact (mul_pos hη hr).ne' he
  have hσE : (σ : ℝ≥0∞) = ENNReal.ofReal (η * r) :=
    (ENNReal.ofReal_coe_nnreal (p := σ)).symm
  obtain ⟨s, hsK, hssep, hscover⟩ :=
    (hg.closedEBall_isCompact o (r / 2)).exists_finset_isSeparated_isCover hσ
  have hzx (z : M) (hz : z ∈ s) : dist z o ≤ r / 2 := by
    have hh := hsK hz
    change riemannianEDistOf g o z ≤ ENNReal.ofReal (r / 2) at hh
    rw [hedist, edist_dist] at hh
    simpa only [dist_comm] using
      (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ r / 2)).mp hh
  have hsub (z : M) (hz : z ∈ s) :
      riemannianBallOf g z (η * r / 2) ⊆ riemannianBallOf g o r := by
    rw [hball, hball]
    intro x hx
    have hh := dist_triangle x z o
    have hz' := hzx z hz
    have hx' : dist x z < η * r / 2 := hx
    change dist x o < r
    nlinarith
  have hmass (z : M) (hz : z ∈ s) :
      μ (riemannianBallOf g o r) ≤ ENNReal.ofReal D *
        μ (riemannianBallOf g z (η * r / 2)) := by
    have hm := moving_ball_volume_le_scaledRicci_power g hg hq hRic z o
      (d := r) (r := η * r / 2) (R := r) hr.le (by positivity) hr.le
      (by rw [hedist, edist_dist]; exact ENNReal.ofReal_le_ofReal ((hzx z hz).trans (by linarith)))
      (by nlinarith)
    apply hm.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hn1 : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hN : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hN0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by rw [← hN]; positivity
    have he : q * ((Module.finrank ℝ E : ℝ) - 1) * (r + r) ≤
        2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      rw [hN]
      nlinarith [mul_le_mul_of_nonneg_right hscale hN0]
    have hratio : (r + r) / (η * r / 2) = 4 / η := by field_simp; ring
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
  have hdisj : (s : Set M).PairwiseDisjoint
      (fun z => riemannianBallOf g z (η * r / 2)) := by
    intro x hx y hy hxy
    change Disjoint (riemannianBallOf g x (η * r / 2))
      (riemannianBallOf g y (η * r / 2))
    rw [hball, hball]
    apply Metric.ball_disjoint_ball
    have hh := hssep hx hy hxy
    rw [hσE, edist_dist] at hh
    have he := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hη.le hr.le)).mp hh
    linarith
  have hunion : (⋃ z ∈ s, riemannianBallOf g z (η * r / 2)) ⊆
      riemannianBallOf g o r := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    exact hsub z hz hxz
  have hsum : (s.card : ℝ≥0∞) * μ (riemannianBallOf g o r) ≤
      ENNReal.ofReal D * μ (riemannianBallOf g o r) := calc
    _ = ∑ _z ∈ s, μ (riemannianBallOf g o r) := by simp
    _ ≤ ∑ z ∈ s, ENNReal.ofReal D * μ (riemannianBallOf g z (η * r / 2)) :=
      Finset.sum_le_sum hmass
    _ = ENNReal.ofReal D * ∑ z ∈ s, μ (riemannianBallOf g z (η * r / 2)) :=
      (Finset.mul_sum ..).symm
    _ = ENNReal.ofReal D * μ (⋃ z ∈ s, riemannianBallOf g z (η * r / 2)) := by
      rw [measure_biUnion_finset hdisj
        (fun z _ => by rw [hball]; exact Metric.isOpen_ball.measurableSet)]
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono hunion)
  have hM := riemannianBall_volume_ne_zero_ne_top g hg o hr
  refine ⟨s, hsK, ?_, (ENNReal.mul_le_mul_iff_left hM.1 hM.2).mp hsum, ?_⟩
  · intro x hx
    have hxK : x ∈ riemannianClosedBallOf g o (r / 2) :=
      show riemannianEDistOf g o x ≤ ENNReal.ofReal (r / 2) from le_of_lt hx
    obtain ⟨z, hz, hd⟩ := hscover hxK
    refine ⟨z, hz, ?_⟩
    change edist x z ≤ (σ : ℝ≥0∞) at hd
    rw [hσE, edist_dist] at hd
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hη.le hr.le)).mp hd
  · intro z hz
    refine ⟨hsub z hz, ?_⟩
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hD))
      ENNReal.ofReal_ne_top).mpr
    exact (hmass z hz).trans_eq (mul_comm _ _)
end RicciFlow.Geometry
