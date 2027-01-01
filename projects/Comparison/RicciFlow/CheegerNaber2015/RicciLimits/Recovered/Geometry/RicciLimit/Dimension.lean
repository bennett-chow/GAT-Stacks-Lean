/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PrescribedLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic

/-! An actual Riemannian pointed-limit application of the ambient dimension bound.
No noncollapse or measured-convergence data are required as input: the normalized
comparison measure is produced on the prescribed target. This does not identify
that measure with Hausdorff measure or prove a singular-set codimension bound. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry BonnetMyers _root_.Metric
open scoped Manifold ContDiff ENNReal NNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every complete metric pointed limit of complete connected n-dimensional
Riemannian manifolds with one uniform Ricci lower bound has Hausdorff dimension
at most n. Properness and the comparison measure are constructed internally. -/
theorem dimH_le_of_complete_riemannian_pointed_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] (p : Y)
    (hlim :
      let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
      let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) :
    dimH (univ : Set Y) ≤ Module.finrank ℝ E := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ProperSpace Y := properSpace_of_complete_riemannian_pointed_limit M g hg o p hlim
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hR (m : ℕ) : (1 : ℝ) < m + 2 := by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hmono : StrictMono (fun m : ℕ => (m : ℝ) + 2) := by
    intro a b hab
    have : (a : ℝ) < b := by exact_mod_cast hab
    dsimp only
    linarith
  have hRtop : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; linarith
    · exact tendsto_natCast_atTop_atTop
  obtain ⟨_, _, μ, _, _, _, _, hloc, hsupp, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hcomp⟩ :=
    exists_normalized_riemannian_exhaustion_on_limit M g hg o hq
      (fun m => (m : ℝ) + 2) hR hmono hRtop hRic p hlim
  let : IsLocallyFiniteMeasure μ := hloc
  let : μ.IsOpenPosMeasure := ⟨fun U hU hUne => by
    obtain ⟨x, hx⟩ := hUne
    exact ((Measure.mem_support_iff_forall x).mp
      (by rw [hsupp]; trivial) U (hU.mem_nhds hx)).ne'⟩
  have hh := dimH_univ_le_of_hyperbolic_comparison μ (Module.finrank ℝ E - 1) hq hcomp p
  simpa only [Nat.sub_add_cancel (NeZero.pos (Module.finrank ℝ E))] using hh
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
