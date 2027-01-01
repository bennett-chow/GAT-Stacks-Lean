/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Contradiction.Countersequence
import RicciFlow.Pseudolocality.PointPicking.FirstContact
import RicciFlow.Pseudolocality.PointPicking.RadialSelection
import RicciFlow.Pseudolocality.PointPicking.BackwardCylinder

/-!
# One actual counterexample through stopping, selection and cylinder control

All outputs refer to the metric family and initial geometry of the input
counterexample. The transparent result record is constructed by the proved
geometric steps; none of its conclusions is assumed by the producer.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Pseudolocality.Contradiction
open RicciFlow.Pseudolocality.PointPicking

/-- Verified output data on one unchanged counterexample flow. -/
structure SelectedCounterexample {n : ℕ} {a δ e : ℝ}
    (c : CompleteCounterexample.{u} n a δ e) (α A : ℝ) where
  /-- Shortened duration parameter. -/
  duration : ℝ
  duration_pos : 0 < duration
  duration_le : duration ≤ c.duration
  /-- Retained interior bad point at the shortened terminal time. -/
  badpoint : c.M
  badpoint_mem : badpoint ∈ riemannianBallOf (c.g (duration ^ 2)) c.basepoint e
  badpoint_bad : α / duration ^ 2 + 1 / e ^ 2 <
    curvatureNorm (c.g (duration ^ 2)) badpoint
  core_bound : ∀ t ∈ Ioc 0 (duration ^ 2),
    ∀ x ∈ riemannianClosedBallOf (c.g t) c.basepoint e,
      curvatureNorm (c.g t) x ≤ α / t + 3 / (2 * e ^ 2)
  /-- Selected positive pole time, no later than the shortened terminal time. -/
  time : ℝ
  time_mem : time ∈ Ioc 0 (duration ^ 2)
  /-- Selected pole on the original manifold. -/
  point : c.M
  /-- Actual full-curvature scale at the pole. -/
  Q : ℝ
  Q_eq : Q = curvatureNorm (c.g time) point
  Q_lower : 1 / e ^ 2 < Q
  large : α < Q * time
  curvature_increase : curvatureNorm (c.g (duration ^ 2)) badpoint ≤ Q
  radial_budget : (riemannianEDistOf (c.g time) c.basepoint point).toReal +
      2 * A / Real.sqrt Q ≤
    (riemannianEDistOf (c.g (duration ^ 2)) c.basepoint badpoint).toReal +
      2 * A / Real.sqrt (curvatureNorm (c.g (duration ^ 2)) badpoint)
  distance_bound : (riemannianEDistOf (c.g time) c.basepoint point).toReal < (2 * A + 1) * e
  radial_control : ∀ t ∈ Ioc 0 time, ∀ x : c.M, α < t * curvatureNorm (c.g t) x →
    (riemannianEDistOf (c.g t) c.basepoint x).toReal ≤
      (riemannianEDistOf (c.g time) c.basepoint point).toReal + A / Real.sqrt Q →
    curvatureNorm (c.g t) x ≤ 4 * Q
  cylinder : ∀ x ∈ riemannianClosedBallOf (c.g time) point (A / (10 * Real.sqrt Q)),
    ∀ t ∈ Icc (time - α / (2 * Q)) time, curvatureNorm (c.g t) x ≤ 4 * Q

/-- Construct every selected-data field from an actual normalized counterexample. -/
theorem CompleteCounterexample.nonempty_selected {n : ℕ} {a δ e A : ℝ}
    (c : CompleteCounterexample.{u} n a δ e) (hn : 2 ≤ n) (ha : 0 < a)
    (he : 0 < e) (hA : 1 ≤ A) :
    Nonempty (SelectedCounterexample c (internalCoefficient n a) A) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn' : 2 ≤ Module.finrank ℝ E := by simpa [E] using hn
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let α := internalCoefficient n a
  obtain ⟨hα, _, _, hsmall⟩ := internalCoefficient_bounds hn ha
  obtain ⟨C, hC, hRm⟩ := c.curvature_bound
  obtain ⟨ε', hε', hε'c, hε'e, hg', ⟨y, hy, hbad⟩, hcore⟩ :=
    exists_shortened_counterexample hα c.duration_pos he c.duration_le c.flow
      c.complete hC hRm c.basepoint c.point c.time_mem c.point_mem c.bad_internal
  have hεsq : ε' ^ 2 ≤ c.duration ^ 2 :=
    pow_le_pow_left₀ hε'.le hε'c 2
  have hbounded : UniformCurvatureBound c.g (Icc 0 (ε' ^ 2)) :=
    ⟨C, hC, fun t ht x => hRm t ⟨ht.1, ht.2.trans hεsq⟩ x⟩
  obtain ⟨T, hT, q, Q, hQeq, hQlow, hlarge, hincrease, hbudget, hdist, hcontrol⟩ :=
    exists_radial_curvature_pole hα he (show 0 ≤ A by linarith) hbounded
      c.basepoint y ⟨sq_pos_of_pos hε', le_rfl⟩ hy hbad
  have hQT : 0 < Q := (by positivity : 0 < 1 / e ^ 2).trans hQlow
  have hgT := hg'.mono (Icc_subset_Icc le_rfl hT.2)
  have hcompleteT : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (c.g t) :=
    fun t ht => c.complete t ⟨ht.1, ht.2.trans (hT.2.trans hεsq)⟩
  have hsmall' : α < 1 / (13 * ((Module.finrank ℝ E : ℝ) - 1) *
      Real.sqrt (Module.finrank ℝ E : ℝ)) := by simpa [E, α] using hsmall
  have hcyl := backward_cylinder_curvature_bound hn' hgT hcompleteT hQT hα hsmall'
    hlarge hA c.basepoint q hcontrol
  exact ⟨{
    duration := ε', duration_pos := hε', duration_le := hε'c,
    badpoint := y, badpoint_mem := hy, badpoint_bad := hbad, core_bound := hcore,
    time := T, time_mem := hT, point := q, Q := Q, Q_eq := hQeq, Q_lower := hQlow,
    large := hlarge, curvature_increase := hincrease, radial_budget := hbudget,
    distance_bound := hdist, radial_control := hcontrol, cylinder := hcyl }⟩

/-- The selected time is bounded by the original spatial scale squared. -/
theorem SelectedCounterexample.time_le_scale_sq {n : ℕ} {a δ e α A : ℝ}
    {c : CompleteCounterexample.{u} n a δ e} (s : SelectedCounterexample c α A) :
    s.time ≤ e ^ 2 :=
  s.time_mem.2.trans (pow_le_pow_left₀ s.duration_pos.le
    (s.duration_le.trans c.duration_le) 2)

/-- A failed normalized complete endpoint supplies the selected geometric data
for every prescribed counterexample on its original manifold and metric family. -/
theorem exists_selected_complete_countersequence {n : ℕ} (hn : 2 ≤ n)
    {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (h : ¬ NormalizedCompletePseudolocalityPlus.{u} n a) :
    ∃ c : ∀ i : ℕ, CompleteCounterexample.{u} n a (deficit i) (spatialScale n Γ i),
      Nonempty (∀ i : ℕ, SelectedCounterexample (c i)
        (internalCoefficient n a) (selectionRadius n Γ i)) := by
  classical
  obtain ⟨c, _⟩ := exists_complete_countersequence hn hΓ h
  refine ⟨c, ⟨fun i => Classical.choice ((c i).nonempty_selected hn ha ?_ ?_)⟩⟩
  · exact (schedule_bounds hn hΓ i).2.2.1
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : 1 ≤ 67 * Γ * (n : ℝ) := by nlinarith
    exact hbase.trans (schedule_bounds hn hΓ i).2.2.2.2

/-- The selected closed countersequence retains compactness throughout every
stopping and selection step. No completion or change of manifold is performed. -/
theorem exists_selected_closed_countersequence {n : ℕ} (hn : 2 ≤ n)
    {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (h : ¬ NormalizedClosedPseudolocalityPlus.{u} n a) :
    ∃ c : ∀ i : ℕ, ClosedCounterexample.{u} n a (deficit i) (spatialScale n Γ i),
      Nonempty (∀ i : ℕ, SelectedCounterexample (c i).toCompleteCounterexample
        (internalCoefficient n a) (selectionRadius n Γ i)) := by
  classical
  obtain ⟨c, _⟩ := exists_closed_countersequence hn hΓ h
  refine ⟨c, ⟨fun i => Classical.choice
    ((c i).toCompleteCounterexample.nonempty_selected hn ha ?_ ?_)⟩⟩
  · exact (schedule_bounds hn hΓ i).2.2.1
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : 1 ≤ 67 * Γ * (n : ℝ) := by nlinarith
    exact hbase.trans (schedule_bounds hn hΓ i).2.2.2.2

/-- Along any selected prescribed sequence, the actual pole times vanish and
its actual curvature scales diverge, even though the manifolds vary. -/
theorem selected_countersequence_limits {n : ℕ} (hn : 2 ≤ n) {a Γ : ℝ} (hΓ : 1 ≤ Γ)
    {c : ∀ i : ℕ, CompleteCounterexample.{u} n a (deficit i) (spatialScale n Γ i)}
    (s : ∀ i : ℕ, SelectedCounterexample (c i)
      (internalCoefficient n a) (selectionRadius n Γ i)) :
    Tendsto (fun i => (s i).time) atTop (𝓝 0) ∧
      Tendsto (fun i => (s i).Q) atTop atTop := by
  have he := (schedule_limits hn hΓ).2.1
  have he2 : Tendsto (fun i => spatialScale n Γ i ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using he.pow 2
  constructor
  · exact squeeze_zero (fun i => (s i).time_mem.1.le)
      (fun i => (s i).time_le_scale_sq) he2
  · have hpos : ∀ i : ℕ, 0 < spatialScale n Γ i ^ 2 :=
      fun i => sq_pos_of_pos (schedule_bounds hn hΓ i).2.2.1
    have hwithin : Tendsto (fun i => spatialScale n Γ i ^ 2) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨he2, Eventually.of_forall hpos⟩
    have hinv : Tendsto (fun i => 1 / spatialScale n Γ i ^ 2) atTop atTop := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hwithin
    exact tendsto_atTop_mono (fun i => (s i).Q_lower.le) hinv

end RicciFlow.Pseudolocality.Contradiction
