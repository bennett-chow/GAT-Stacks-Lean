/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalRicciBallAverageL2
import CheegerColdingNaber.Analysis.Convex.FiniteBallAverageL2
import CheegerColdingNaber.Geometry.Comparison.LocalRicciUniformOverlap

/-! Actual finite averaging operators with local Ricci L2 and pointwise bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Classical in
/-- Local Ricci control constructs actual finite distance-tent averages.
Their L2 operator bound is independent of scale and absolute volume, and their
pointwise bound has the expected dimensional inverse-volume power. -/
theorem exists_local_ricci_finite_average_L2_pointwise
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 12)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : Continuous f) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o (1 / 2) ∧
      (∀ x ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ s,
        riemannianEDistOf g x z ≤ ENNReal.ofReal r) ∧
    let a := fun x => s.centerMass
      (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
      (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])
    ContinuousOn a (riemannianClosedBallOf g o (1 / 2)) ∧
    (∫⁻ x in riemannianClosedBallOf g o (1 / 2), ‖a x‖ₑ ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (localRicciUniformOverlap (Module.finrank ℝ E)) *
        ∫⁻ y in riemannianBallOf g o 1, ‖f y‖ₑ ^ 2 ∂riemannianVolumeMeasure I M g ∧
    ∀ x ∈ riemannianClosedBallOf g o (1 / 2), (a x) ^ 2 ≤
      (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (2 * r) ^ Module.finrank ℝ E) *
        (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hball (z : M) (t : ℝ) : ball z t = riemannianBallOf g z t := by
    ext y
    change dist y z < t ↔ edist z y < ENNReal.ofReal t
    rw [edist_lt_ofReal, dist_comm]
  have hclosed : closedBall o (1 / 2) = riemannianClosedBallOf g o (1 / 2) := by
    ext y
    change dist y o ≤ 1 / 2 ↔ edist o y ≤ ENNReal.ofReal (1 / (2 : ℝ))
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_comm]
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := by
    change (edist x y).toReal = _
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  obtain ⟨s, hs, hcover, hover⟩ := exists_buffered_ricci_cover_with_uniform_overlap
    g hg (R := 1 / 2) (by norm_num) hr (by linarith) (by linarith) o hRic
  let v := fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)]
  have hcov : ∀ x ∈ closedBall o (1 / 2), ∃ z ∈ s, dist x z ≤ r := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hcover x (hclosed ▸ hx)
    refine ⟨z, hz, ?_⟩
    change edist x z ≤ ENNReal.ofReal r at hzx
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hzx
  have hsub (z : M) (hz : z ∈ s) : ball z (2 * r) ⊆ riemannianBallOf g o 1 := by
    intro x hx
    rw [← hball]
    have hz' : dist z o ≤ 1 / 2 := by
      have hh := hs hz
      rwa [← hclosed] at hh
    have hx' : dist x z < 2 * r := hx
    have hh := dist_triangle x z o
    change dist x o < 1
    linarith
  have hpos (z : M) (_ : z ∈ s) : μ (ball z (2 * r)) ≠ 0 := by
    rw [hball]
    exact (riemannianBall_volume_ne_zero_ne_top g hg z (by positivity : 0 < 2 * r)).1
  have hfin (z : M) (_ : z ∈ s) : μ (ball z (2 * r)) ≠ ⊤ := by
    rw [hball]
    exact (riemannianBall_volume_ne_zero_ne_top g hg z (by positivity : 0 < 2 * r)).2
  have hfi (z : M) (_ : z ∈ s) : IntegrableOn f (ball z (2 * r)) μ := by
    rw [hball]
    exact (hf.continuousOn.integrableOn_compact (hg.closedEBall_isCompact z (2 * r))).mono_set
      (fun x hx => (show riemannianEDistOf g z x < ENNReal.ofReal (2 * r) from hx).le)
  have hf2i (z : M) (_ : z ∈ s) :
      IntegrableOn (fun x => f x ^ 2) (ball z (2 * r)) μ := by
    rw [hball]
    exact ((hf.pow 2).continuousOn.integrableOn_compact
      (hg.closedEBall_isCompact z (2 * r))).mono_set
      (fun x hx => (show riemannianEDistOf g z x < ENNReal.ofReal (2 * r) from hx).le)
  have hmult (x : M) : ((s.filter (fun z => x ∈ ball z (2 * r))).card : ℝ≥0∞) ≤
      ENNReal.ofReal (localRicciUniformOverlap (Module.finrank ℝ E)) := by
    have hfilter : s.filter (fun z => x ∈ ball z (2 * r)) ⊆
        s.filter (fun z => riemannianEDistOf g x z ≤ ENNReal.ofReal (2 * r)) := by
      intro z hz
      obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hzs, ?_⟩
      have hh := (hball z (2 * r) ▸ hzx)
      simpa only [riemannianEDistOf_comm] using
        (show riemannianEDistOf g z x < ENNReal.ofReal (2 * r) from hh).le
    have hh := (Nat.cast_le.mpr (Finset.card_le_card hfilter)).trans (hover x)
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh
  refine ⟨s, hs, hcover, ?_, ?_, ?_⟩
  · simp only [hd, ← hclosed]
    exact continuousOn_centerMass_distance_tent s id hr hcov v
  · have hh := setLIntegral_centerMass_ball_average_sq_le_overlap μ s id hr
      isClosed_closedBall.measurableSet hcov hsub hpos hfin hf.measurable hfi hf2i hmult
    simpa only [hd, hball, hclosed, id_eq, μ] using! hh
  · intro x hx
    let w := fun z => max 0 (2 * r - dist x z)
    let W := ∑ z ∈ s, w z
    let B := (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
      (2 * r) ^ Module.finrank ℝ E) * (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ) /
        μ.real (riemannianBallOf g o (1 / 2))
    have hW : 0 < W := hr.trans_le
      (le_sum_distance_tent_of_exists_dist_le s id x (hcov x (hclosed.symm ▸ hx)))
    have hv (z : M) (hz : z ∈ s) : v z ^ 2 ≤ B := by
      have hh := sq_ball_average_abs_le_local_L2 g hg (by omega) o
        (by positivity : 0 < 2 * r) (by linarith) hRic (hs hz) hf.continuousOn
      have hsq := pow_le_pow_left₀ (abs_nonneg (v z))
        (abs_integral_le_integral_abs (f := f) (μ := μ[|riemannianBallOf g z (2 * r)])) 2
      rw [sq_abs] at hsq
      exact hsq.trans hh
    have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_centerMass_le
      (t := s) (w := w) (p := v) (fun _ _ => le_max_left _ _) hW (fun _ _ => mem_univ _)
    have hsum : ∑ z ∈ s, w z * v z ^ 2 ≤ W * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hv z hz) (le_max_left _ _))
    have hc : s.centerMass w (fun z => v z ^ 2) ≤ B := by
      change W⁻¹ * (∑ z ∈ s, w z * v z ^ 2) ≤ B
      apply (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hW.le)).trans_eq
      rw [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul]
    simpa only [hd] using hj.trans hc
end DifferentialGeometry
