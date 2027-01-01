/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowPullback

/-! # Common radius for the component equations -/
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
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Component data at a chart center. An active component has
a local equation times a smooth positive unit. Inactive factors
are only tested at the center. -/
def nativeDiscAxisGerms {ι : Type*} (r : M → ι → ℝ) {n : ℕ} (p : M)
    (χ : OpenPartialHomeomorph M (Model (n + 2))) (I : Finset ι)
    (j : ι → Fin (n + 2)) : Prop :=
  (∀ i ∉ I, 0 < r p i) ∧
  ∀ i ∈ I, ∃ u : Model (n + 2) → ℝ, (0 < u 0) ∧
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ u x ∧ r (χ.symm x) i = u x * ‖coord n (j i) x‖ ^ 2

/-- Centered charts on the actual resolution with local equations
and affine projections along the active branches. -/
def nativeDiscAffineChart {ι : Type*} (r : M → ι → ℝ) (Θ : Form E M 2)
    (n : ℕ) (p : M) : Prop :=
  ∃ χ : OpenPartialHomeomorph M (Model (n + 2)),
    p ∈ χ.source ∧ χ p = 0 ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source ∧
    ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ χ.symm χ.target ∧
    ∃ (I : Finset ι) (j : ι → Fin (n + 2)),
      Set.InjOn j (I : Set ι) ∧ nativeDiscAxisGerms r p χ I j ∧
      ∀ i ∈ I, ∀ᶠ x in 𝓝 (0 : Model (n + 2)), ∀ y : Model (n + 1),
        tangentInclusion n y = x → nativeDiscAffineBranch Θ χ.symm (j i) y

/-- Shrink once for every smooth factor, equation and branch. -/
def nativeDiscAxisUnitsContract (Θ : Form E M 2) : Prop :=
  ∀ {ι : Type*} [Fintype ι] (r : M → ι → ℝ),
    (∀ i, ContMDiff II 𝓘(ℝ) ∞ (fun x => r x i)) →
    ∀ (n : ℕ) (p : M), nativeDiscAffineChart r Θ n p →
    ∃ (χ : OpenPartialHomeomorph M (Model (n + 2))) (a : ℝ), (0 < a) ∧
      p ∈ χ.source ∧ χ p = 0 ∧ Metric.ball 0 (2 * a) ⊆ χ.target ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ χ.symm χ.target ∧
      ∃ (I : Finset ι) (j : ι → Fin (n + 2)) (u : ι → Model (n + 2) → ℝ),
        Set.InjOn j (I : Set ι) ∧
        (∀ i, ContDiffOn ℝ ∞ (u i) (Metric.ball 0 (2 * a))) ∧
        (∀ i, ∀ x ∈ Metric.ball 0 (2 * a), 0 < u i x) ∧
        (∀ i ∈ I, ∀ x ∈ Metric.ball 0 (2 * a),
          r (χ.symm x) i = u i x * ‖coord n (j i) x‖ ^ 2) ∧
        (∀ i ∉ I, ∀ x ∈ Metric.ball 0 (2 * a), r (χ.symm x) i = u i x) ∧
        ∀ i ∈ I, ∀ y : Model (n + 1), tangentInclusion n y ∈ Metric.ball 0 (2 * a) →
          nativeDiscAffineBranch Θ χ.symm (j i) y

open private inverse_axes from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFactorChart

omit [FiniteDimensional ℂ E] in
/-- Finitely many components allow one neighborhood at each center.
The branch presentations within that neighborhood may vary by point. -/
theorem native_disc_axis_units (Θ : Form E M 2) : nativeDiscAxisUnitsContract Θ := by
  intro ι _ r hs n p h
  obtain ⟨χ, hp, hz, hc, hd, I, j, hj, hu, hw⟩ := h
  have ht : (0 : Model (n + 2)) ∈ χ.target := hz ▸ χ.map_source hp
  have h0 : χ.symm 0 = p := by rw [← hz, χ.left_inv hp]
  have hh (i : ι) : ∃ u : Model (n + 2) → ℝ, ∀ᶠ x in 𝓝 0,
      ContDiffAt ℝ ∞ u x ∧ (0 < u x) ∧
        (i ∈ I → r (χ.symm x) i = u x * ‖coord n (j i) x‖ ^ 2) ∧
        (i ∉ I → r (χ.symm x) i = u x) := by
    by_cases hi : i ∈ I
    · obtain ⟨u, hpos, he⟩ := hu.2 i hi
      have hv := he.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds hpos)
      refine ⟨u, ?_⟩
      filter_upwards [he, hv] with x hx hx'
      exact ⟨hx.1, hx', fun _ => hx.2, fun hn => (hn hi).elim⟩
    let u := fun x => r (χ.symm x) i
    have he (x) (hx : x ∈ χ.target) : ContDiffAt ℝ ∞ u x :=
      contMDiffAt_iff_contDiffAt.mp ((hs i (χ.symm x)).comp x (inverse_axes χ hc hd x hx).1)
    have hpos : 0 < u 0 := by unfold u; rw [h0]; exact hu.1 i hi
    have hv := (he 0 ht).continuousAt.eventually (lt_mem_nhds hpos)
    refine ⟨u, ?_⟩
    filter_upwards [χ.open_target.mem_nhds ht, hv] with x hx hx'
    exact ⟨he x hx, hx', fun hm => (hi hm).elim, fun _ => rfl⟩
  choose u he using hh
  have hnear := (eventually_mem_set.mpr (χ.open_target.mem_nhds ht)).and
    ((eventually_all.mpr he).and ((eventually_all_finset I).mpr hw))
  obtain ⟨b, hb, hb'⟩ := Metric.mem_nhds_iff.mp hnear
  let a := b / 2
  have hball : Metric.ball (0 : Model (n + 2)) (2 * a) ⊆ Metric.ball 0 b :=
    Metric.ball_subset_ball (by unfold a; linarith)
  refine ⟨χ, a, half_pos hb, hp, hz, fun _ hx => (hb' (hball hx)).1,
    hc, hd, I, j, u, hj, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i _ hx => ((hb' (hball hx)).2.1 i).1.contDiffWithinAt
  · exact fun i _ hx => ((hb' (hball hx)).2.1 i).2.1
  · exact fun i hi _ hx => ((hb' (hball hx)).2.1 i).2.2.1 hi
  · exact fun i hi _ hx => ((hb' (hball hx)).2.1 i).2.2.2 hi
  exact fun i hi y hy => (hb' (hball hy)).2.2 i hi y rfl

end DifferentialGeometry.PDE.RicciFlow
end
