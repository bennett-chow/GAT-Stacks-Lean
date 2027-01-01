/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndHeat

/-! # GH convergence from common centers -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open scoped BoundedContinuousFunction

/-- One finite set of centers controls GH distance along the full time filter.
Compactness of the proper completions is included on the same tail. -/
def nativeDiscEndGHContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] [PreconnectedSpace Y] [Nonempty Y]
    {D : RealTimeInterval} (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (G : Set X) (j : G → Y) (T : ℝ),
    nativeCommonHeatNets flow G j T →
    (∀ x y : G, Tendsto (fun t => riemannianEDistOf (flow.family.metric t) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist x.val y.val))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T,
      let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace Y := (flow.family.metric t).toPseudoMetricSpace
      ∃ h : CompactSpace (UniformSpace.Completion Y),
        let : CompactSpace (UniformSpace.Completion Y) := h
        letI : Nonempty (UniformSpace.Completion Y) :=
          Nonempty.map (fun y : Y => (y : UniformSpace.Completion Y)) inferInstance
        GromovHausdorff.ghDist (UniformSpace.Completion Y) X < ε

open UniformSpace GromovHausdorff

/-- Map just the finite terminal subset to the proper completion. -/
private lemma match_centers {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (G : Set X) (A : Finset G) (j : G → Y) (r : ℝ)
    (hx : ∀ x : X, ∃ z ∈ A, dist x (z : X) < r)
    (hy : ∀ y : Y, ∃ z ∈ A, dist y (j z) < r)
    (hp : ∀ z ∈ A, ∀ w ∈ A, |dist (j z) (j w) - dist z.val w.val| < r) :
    ghDist Y X ≤ r + r / 2 + r := by
  let S := {x : X | ∃ z ∈ A, z.val = x}
  let l : S → G := fun x => Classical.choose x.property
  have hl (x : S) : l x ∈ A ∧ (l x).val = x.val := Classical.choose_spec x.property
  have h : ghDist Y X = ghDist X Y := dist_comm _ _
  rw [h]
  refine ghDist_le_of_approx_subsets (s := S) (fun x => j (l x)) ?_ ?_ ?_
  · intro x
    obtain ⟨z, hz, hzx⟩ := hx x
    exact ⟨z.val, ⟨z, hz, rfl⟩, hzx.le⟩
  · intro y
    obtain ⟨z, hz, hzy⟩ := hy y
    let x : S := ⟨z.val, z, hz, rfl⟩
    have he : l x = z := Subtype.ext (hl x).2
    exact ⟨x, he.symm ▸ hzy.le⟩
  · intro x y
    have h' := hp (l x) (hl x).1 (l y) (hl y).1
    rw [(hl x).2, (hl y).2, abs_sub_comm] at h'
    exact h'.le

/-- Convert extended distance only at the finite target value and then
intersect the finitely many eventual estimates for this net. -/
theorem native_disc_end_gh : nativeDiscEndGHContract := by
  intro F _ _ _ Y _ _ _ _ _ _ _ D flow X _ _ _ G j T hn hlim ε hε
  let r := ε / 3
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨A, hx, hy⟩ := hn r hr
  let d := fun t (x y : G) =>
    (riemannianEDistOf (flow.family.metric t) (j x) (j y)).toReal
  have hp : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ A, ∀ y ∈ A, |d t x y - dist x.val y.val| < r := by
    refine (eventually_all_finset A).mpr fun x _ => (eventually_all_finset A).mpr fun y _ => ?_
    have h : Tendsto (fun t => d t x y) (𝓝[<] T) (𝓝 (dist x.val y.val)) := by
      rw [dist_edist]
      exact (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp (hlim x y)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h r hr
  filter_upwards [hy, hp] with t ht hp'
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := (flow.family.metric t).toPseudoMetricSpace
  obtain ⟨hc, hcov⟩ := ht
  let : Nonempty (Completion Y) := Nonempty.map (fun y : Y => (y : Completion Y)) inferInstance
  refine ⟨hc, ?_⟩
  apply lt_of_le_of_lt (match_centers G A (fun z => (j z : Completion Y)) r hx hcov ?_)
  · unfold r
    linarith only [hε]
  intro x hx' y hy'
  rw [dist_edist (j x : Completion Y), Completion.edist_eq]
  exact hp' x hx' y hy'

end DifferentialGeometry.PDE.RicciFlow
end
