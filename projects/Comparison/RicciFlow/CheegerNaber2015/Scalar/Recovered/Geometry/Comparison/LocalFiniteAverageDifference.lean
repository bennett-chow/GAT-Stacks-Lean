/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciNearbyMeanL2
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteMeanDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteBallAverageL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalRicciUniformOverlap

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

/-- Actual finite distance-tent averages at adjacent scales have a pointwise
increment bound in terms of the original gradient L2 mass. The nets may be
chosen independently and their overlap cardinalities do not enter this bound. -/
theorem abs_ricci_finite_average_dyadic_difference_le_gradient_L2
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 30)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (s t : Finset M) (hs : (s : Set M) ⊆ riemannianClosedBallOf g o (1 / 2))
    (hcovers : ∀ x ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ s,
      riemannianEDistOf g x z ≤ ENNReal.ofReal r)
    (hcovert : ∀ x ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ t,
      riemannianEDistOf g x z ≤ ENNReal.ofReal (r / 2)) :
    ∀ x ∈ riemannianClosedBallOf g o (1 / 2),
    |s.centerMass (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
        (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)]) -
      t.centerMass (fun z => max 0 (r - (riemannianEDistOf g x z).toReal))
        (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z r])| ≤
      10 * (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 8 ^ Module.finrank ℝ E) *
        Analysis.localRicciPoincareBound (Module.finrank ℝ E) * r *
          Real.sqrt ((Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
            (15 * r) ^ Module.finrank ℝ E) *
            (∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y
              ∂riemannianVolumeMeasure I M g) /
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro x hx
  have hd (y z : M) : (riemannianEDistOf g y z).toReal = dist y z := by
    change (edist y z).toReal = _
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hcs : ∃ z ∈ s, dist x z ≤ r := by
    obtain ⟨z, hz, hz'⟩ := hcovers x hx
    refine ⟨z, hz, ?_⟩
    change edist x z ≤ ENNReal.ofReal r at hz'
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hz'
  have hct : ∃ z ∈ t, dist x z ≤ r / 2 := by
    obtain ⟨z, hz, hz'⟩ := hcovert x hx
    refine ⟨z, hz, ?_⟩
    change edist x z ≤ ENNReal.ofReal (r / 2) at hz'
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz'
  have hWs : 0 < ∑ z ∈ s, max 0 (2 * r - dist x z) :=
    hr.trans_le (le_sum_distance_tent_of_exists_dist_le s id x hcs)
  have hWt : 0 < ∑ z ∈ t, max 0 (r - dist x z) := by
    have hh := (half_pos hr).trans_le (le_sum_distance_tent_of_exists_dist_le t id x hct)
    simpa only [mul_div_cancel₀ r (by norm_num : (2 : ℝ) ≠ 0), id_eq] using! hh
  simp only [hd]
  apply Finset.abs_centerMass_sub_centerMass_le s t
    (fun _ _ => le_max_left _ _) hWs (fun _ _ => le_max_left _ _) hWt
  intro z hz hzx w _hw hwx
  have hz' : dist x z < 2 * r := by
    have hh := (lt_max_iff.mp hzx).resolve_left (lt_irrefl 0)
    linarith
  have hw' : dist x w < r := by
    have hh := (lt_max_iff.mp hwx).resolve_left (lt_irrefl 0)
    linarith
  have hzw : riemannianEDistOf g z w ≤ ENNReal.ofReal (3 * r) := by
    change edist z w ≤ ENNReal.ofReal (3 * r)
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hh := dist_triangle z x w
    rw [dist_comm z x] at hh
    linarith
  exact abs_nearby_ball_means_le_gradient_L2 g hg hn o z w hr hr1 (hs hz) hzw hRic hf
end DifferentialGeometry
