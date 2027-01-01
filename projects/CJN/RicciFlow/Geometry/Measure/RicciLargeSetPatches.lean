/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.RicciBallNets

/-! Ricci volume comparison gives quantitative anchor patches inside
a set with small discarded volume. No absolute noncollapse is required. -/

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
/-- A sufficiently large measurable subset of the middle ball meets every
Ricci-controlled inner net patch in a quantitative amount of volume. -/
theorem exists_inner_patches_in_large_set
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (o : M)
    {q r a η : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {K : Set M}
    (hbad :
      let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (8 / η) ^ Module.finrank ℝ E
      μ (riemannianBallOf g o (r / 2) \ K) ≤ μ (riemannianBallOf g o r) /
        (2 * ENNReal.ofReal D)) :
    let μ := riemannianVolumeMeasure I M g
    let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (8 / η) ^ Module.finrank ℝ E
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o (r / 4) ∧
      (s.card : ℝ≥0∞) ≤ ENNReal.ofReal D ∧
      (∀ x ∈ riemannianBallOf g o (r / 4), ∃ z ∈ s,
        ∀ y ∈ riemannianBallOf g z (η * r / 4) ∩ K, dist x y ≤ 3 * η * r / 4) ∧
      ∀ z ∈ s, riemannianBallOf g z (η * r / 4) ⊆ riemannianBallOf g o (r / 2) ∧
        μ (riemannianBallOf g o r) / (2 * ENNReal.ofReal D) ≤
          μ (riemannianBallOf g z (η * r / 4) ∩ K) := by
  classical
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (8 / η) ^ Module.finrank ℝ E
  let m := μ (riemannianBallOf g o r) / (2 * ENNReal.ofReal D)
  have hD : 0 < D := by positivity
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hedist (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
  have hrhalf : 0 < r / 2 := by positivity
  have hscalehalf : q * (r / 2) ≤ a := by nlinarith
  obtain ⟨s, hsK, hscover, hcard, hpatch⟩ :=
    exists_inner_ball_net_with_volume_control g hEnorm o hq hrhalf hscalehalf hη hηhalf hRic
  have hquarter : r / 2 / 2 = r / 4 := by ring
  have hpatchRadius : η * (r / 2) / 2 = η * r / 4 := by ring
  rw [hquarter] at hsK hscover
  simp only [hpatchRadius] at hpatch
  have hzx (z : M) (hz : z ∈ s) : dist z o ≤ r / 4 := by
    have hh := hsK hz
    change riemannianEDistOf g o z ≤ ENNReal.ofReal (r / 4) at hh
    rw [hedist, edist_dist] at hh
    simpa only [dist_comm] using
      (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ r / 4)).mp hh
  have hmass (z : M) (hz : z ∈ s) :
      μ (riemannianBallOf g o r) ≤ ENNReal.ofReal D *
        μ (riemannianBallOf g z (η * r / 4)) := by
    have hm := moving_ball_volume_le_scaledRicci_power g hg hq hRic z o
      (d := r) (r := η * r / 4) (R := r) hr.le (by positivity) hr.le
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
    have hratio : (r + r) / (η * r / 4) = 8 / η := by field_simp; ring
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
  have hmtop : m ≠ (∞ : ℝ≥0∞) := ENNReal.div_ne_top
    (riemannianBall_volume_ne_zero_ne_top g hg o hr).2
    (mul_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0) (ne_of_gt (ENNReal.ofReal_pos.mpr hD)))
  refine ⟨s, hsK, hcard.trans ?_, ?_, ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) _
  · intro x hx
    obtain ⟨z, hz, hdist⟩ := hscover x hx
    refine ⟨z, hz, ?_⟩
    intro y hy
    have hh : dist z y < η * r / 4 := by
      have he := hy.1
      change riemannianEDistOf g z y < ENNReal.ofReal (η * r / 4) at he
      rwa [hedist, edist_lt_ofReal] at he
    exact (dist_triangle x z y).trans (by linarith)
  · intro z hz
    refine ⟨(hpatch z hz).1, ?_⟩
    have hbase : μ (riemannianBallOf g o r) / ENNReal.ofReal D ≤
        μ (riemannianBallOf g z (η * r / 4)) := by
      apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hD))
        ENNReal.ofReal_ne_top).mpr
      exact (hmass z hz).trans_eq (mul_comm _ _)
    have htwom : m + m = μ (riemannianBallOf g o r) / ENNReal.ofReal D := by
      simp only [m, div_eq_mul_inv, ENNReal.mul_inv (a := 2)
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)))]
      calc
        _ = (2 * (2 : ℝ≥0∞)⁻¹) *
          (μ (riemannianBallOf g o r) * (ENNReal.ofReal D)⁻¹) := by ring
        _ = _ := by
          rw [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)), one_mul]
    apply ENNReal.le_of_add_le_add_right hmtop
    calc
      m + m ≤ μ (riemannianBallOf g z (η * r / 4)) := by rw [htwom]; exact hbase
      _ ≤ μ (riemannianBallOf g z (η * r / 4) ∩ K) +
          μ (riemannianBallOf g o (r / 2) \ K) := by
        apply (measure_mono (show riemannianBallOf g z (η * r / 4) ⊆
          (riemannianBallOf g z (η * r / 4) ∩ K) ∪
            (riemannianBallOf g o (r / 2) \ K) from ?_)).trans (measure_union_le _ _)
        intro y hy
        by_cases hyK : y ∈ K
        · exact Or.inl ⟨hy, hyK⟩
        · exact Or.inr ⟨(hpatch z hz).1 hy, hyK⟩
      _ ≤ _ := add_le_add le_rfl hbad
end RicciFlow.Geometry
