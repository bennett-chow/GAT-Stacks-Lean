/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Contradiction.Schedule
import RicciFlow.Pseudolocality.Theorems.Normalized
import RicciFlow.Pseudolocality.Theorems.ClosedInput

/-!
# Actual counterexamples at the prescribed constants

The witness bundle contains an actual manifold, metric family and bad point.
It does not assume a selected point, a controlled cylinder or any analytic
conclusion of pseudolocality. Different indices may have different manifolds and
flow-dependent global curvature bounds. Closed witnesses retain compactness.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Pseudolocality.Contradiction

/-- Concrete normalized counterexample with all original geometric data retained. -/
structure CompleteCounterexample (n : ℕ) (a δ e : ℝ) where
  /-- The counterexample manifold, allowed to vary with the sequence index. -/
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [smooth : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hausdorff : T2Space M]
  [sigmaCompact : SigmaCompactSpace M]
  [connected : ConnectedSpace M]
  /-- The actual source metric family. -/
  g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M
  /-- Center of the initial geometry and all tested moving balls. -/
  basepoint : M
  /-- Positive duration parameter; the terminal time is its square. -/
  duration : ℝ
  duration_pos : 0 < duration
  duration_le : duration ≤ e
  flow : IsRicciFlowOn g (Icc 0 (duration ^ 2))
  complete : ∀ t ∈ Icc 0 (duration ^ 2), RiemannianMetricComplete (g t)
  curvature_bound : UniformCurvatureBound g (Icc 0 (duration ^ 2))
  initial : InitialGeometry (g 0) basepoint 1 δ
  /-- Positive time of the retained bad point. -/
  time : ℝ
  /-- Actual point violating the stated curvature bound. -/
  point : M
  time_mem : time ∈ Ioc 0 (duration ^ 2)
  point_mem : point ∈ riemannianBallOf (g time) basepoint e
  bad : a / time + 1 / e ^ 2 < curvatureNorm (g time) point

attribute [instance] CompleteCounterexample.topology CompleteCounterexample.charted
  CompleteCounterexample.smooth CompleteCounterexample.hausdorff
  CompleteCounterexample.sigmaCompact CompleteCounterexample.connected

/-- The closed source class is retained as data; its complete bounds are derived. -/
structure ClosedCounterexample (n : ℕ) (a δ e : ℝ)
    extends CompleteCounterexample.{u} n a δ e where
  [compact : CompactSpace M]

attribute [instance] ClosedCounterexample.compact

/-- Negation of a fixed complete estimate yields an actual counterexample. -/
theorem nonempty_completeCounterexample {n : ℕ} {a δ e : ℝ}
    (h : ¬ CompleteUnitScaleEstimate.{u} n a δ e) :
    Nonempty (CompleteCounterexample.{u} n a δ e) := by
  classical
  by_contra hc
  apply h
  intro M itop ichart ism it2 isc iconn g p ε hε hεe hg hcomplete hbound hi t ht x hx
  by_contra hle
  have ht' : t ∈ Ioc 0 (ε ^ 2) := by simpa only [mul_one] using ht
  have hx' : x ∈ riemannianBallOf (g t) p e := by simpa only [mul_one] using hx
  have hbad : a / t + 1 / e ^ 2 < curvatureNorm (g t) x := by
    simpa only [mul_one] using lt_of_not_ge hle
  exact hc ⟨{
    M := M, topology := itop, charted := ichart, smooth := ism,
    hausdorff := it2, sigmaCompact := isc, connected := iconn, g := g, basepoint := p,
    duration := ε, duration_pos := hε, duration_le := hεe, flow := hg,
    complete := hcomplete, curvature_bound := hbound, initial := hi,
    time := t, point := x, time_mem := ht', point_mem := hx', bad := hbad }⟩

/-- Negation of a fixed closed estimate retains compactness of the actual manifold. -/
theorem nonempty_closedCounterexample {n : ℕ} {a δ e : ℝ}
    (h : ¬ ClosedUnitScaleEstimate.{u} n a δ e) :
    Nonempty (ClosedCounterexample.{u} n a δ e) := by
  classical
  by_contra hc
  apply h
  intro M itop ichart ism it2 icomp iconn g p ε hε hεe hg hi t ht x hx
  by_contra hle
  have ht' : t ∈ Ioc 0 (ε ^ 2) := by simpa only [mul_one] using ht
  have hx' : x ∈ riemannianBallOf (g t) p e := by simpa only [mul_one] using hx
  have hbad : a / t + 1 / e ^ 2 < curvatureNorm (g t) x := by
    simpa only [mul_one] using lt_of_not_ge hle
  obtain ⟨hcomplete, hbound⟩ := closed_input_complete_bounded (sq_pos_of_pos hε) hg
  exact hc ⟨{
    M := M, topology := itop, charted := ichart, smooth := ism,
    hausdorff := it2, sigmaCompact := inferInstance, connected := iconn, g := g,
    basepoint := p, duration := ε, duration_pos := hε, duration_le := hεe, flow := hg,
    complete := hcomplete, curvature_bound := hbound, initial := hi, compact := icomp,
    time := t, point := x, time_mem := ht', point_mem := hx', bad := hbad }⟩

/-- A bad point for the headline coefficient is bad for the fixed internal coefficient. -/
theorem CompleteCounterexample.bad_internal {n : ℕ} {a δ e : ℝ}
    (c : CompleteCounterexample.{u} n a δ e) :
    internalCoefficient n a / c.time + 1 / e ^ 2 < curvatureNorm (c.g c.time) c.point := by
  have hcoef : internalCoefficient n a ≤ a := min_le_left _ _
  have h := div_le_div_of_nonneg_right hcoef c.time_mem.1.le
  linarith [c.bad]


/-- Failure of the normalized complete theorem gives one actual counterexample
at each prescribed pair. Its actual duration may be strictly shorter than e_i. -/
theorem exists_complete_countersequence {n : ℕ} (hn : 2 ≤ n) {a Γ : ℝ} (hΓ : 1 ≤ Γ)
    (h : ¬ NormalizedCompletePseudolocalityPlus.{u} n a) :
    ∃ c : ∀ i : ℕ, CompleteCounterexample.{u} n a (deficit i) (spatialScale n Γ i),
      ∀ i, internalCoefficient n a / (c i).time + 1 / spatialScale n Γ i ^ 2 <
        curvatureNorm ((c i).g (c i).time) (c i).point := by
  classical
  have hc : ∀ i : ℕ, Nonempty
      (CompleteCounterexample.{u} n a (deficit i) (spatialScale n Γ i)) := by
    intro i
    apply nonempty_completeCounterexample
    intro he
    obtain ⟨hδ, hδ1, he0, he1, _⟩ := schedule_bounds hn hΓ i
    exact h ⟨deficit i, spatialScale n Γ i, hδ, hδ1, he0, he1, he⟩
  let c := fun i => Classical.choice (hc i)
  exact ⟨c, fun i => (c i).bad_internal⟩

/-- Failure of the normalized closed theorem gives a sequence of actual compact
counterexamples, retaining all the same source hypotheses and the internal badness. -/
theorem exists_closed_countersequence {n : ℕ} (hn : 2 ≤ n) {a Γ : ℝ} (hΓ : 1 ≤ Γ)
    (h : ¬ NormalizedClosedPseudolocalityPlus.{u} n a) :
    ∃ c : ∀ i : ℕ, ClosedCounterexample.{u} n a (deficit i) (spatialScale n Γ i),
      ∀ i, internalCoefficient n a / (c i).time + 1 / spatialScale n Γ i ^ 2 <
        curvatureNorm ((c i).g (c i).time) (c i).point := by
  classical
  have hc : ∀ i : ℕ, Nonempty
      (ClosedCounterexample.{u} n a (deficit i) (spatialScale n Γ i)) := by
    intro i
    apply nonempty_closedCounterexample
    intro he
    obtain ⟨hδ, hδ1, he0, he1, _⟩ := schedule_bounds hn hΓ i
    exact h ⟨deficit i, spatialScale n Γ i, hδ, hδ1, he0, he1, he⟩
  let c := fun i => Classical.choice (hc i)
  exact ⟨c, fun i => (c i).toCompleteCounterexample.bad_internal⟩

end RicciFlow.Pseudolocality.Contradiction
