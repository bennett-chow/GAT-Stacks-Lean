/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularVolumeSpeed

/-! # Strict smooth inputs at a positive restart -/

open Filter Real Set
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : I → LeviMean Y} {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {τ : Measure X} {u : X → ℝ}

/-- Smooth on the regular part and strictly admissible there, with
a continuous extension to the model. No lower bound on the determinant
is needed for the input of the next implicit step. -/
def strictInputs (C : RegularMassChart X Y n) (A : I → LeviMean Y) : Set (X → ℝ) :=
  {u | (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) ∧
    ∃ f : Y → ℝ, Continuous f ∧ u = f ∘ C.inclusion ∧
      ∀ y ∈ range C.inclusion, HasStrictMeans A y f}

/-- Approximate the actual input in the class of the starting node.
The approximation is admissible for that same class. -/
theorem HasStokesModel.approximate_input [CompactSpace Y] [T2Space Y]
    [BorelSpace Y] [FiniteDimensional ℝ E] (model : C.HasStokesModel E A τ P m)
    (hu : u ∈ P) {δ : ℝ} (hd : 0 < δ) :
    ∃ v ∈ C.strictInputs A, v ∈ P ∧ ∀ x, |u x - v x| ≤ δ := by
  obtain ⟨f, cf, rfl, tests⟩ := (model.admissible u).mp hu
  obtain ⟨a, ca, strict⟩ := model.reference
  obtain ⟨_, _, _, cover⟩ := model.patches.moments.richberg
  obtain ⟨b, lim, reg⟩ := cover.dense (isMaxStableGerm_smoothInCharts model.centers) cf ca
    (fun _ _ => ⟨univ, univ_mem, cf.continuousOn, fun i _ => tests i⟩) strict
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.mp lim δ hd).exists
  have sm (x : X) : ContDiffAt ℝ ∞ ((b j ∘ C.inclusion) ∘ C.chart x) 0 :=
    ((reg j).2 _ ⟨x, rfl⟩).2 x rfl
  have st := fun y hy => ((reg j).2 y hy).1
  refine ⟨b j ∘ C.inclusion, ⟨sm, b j, (reg j).1, rfl, st⟩,
    (model.volume _ (reg j).1 st sm).1, fun x => ?_⟩
  exact (le_of_eq (Real.dist_eq _ _).symm).trans (hj (C.inclusion x)).le

end MeasureTheory.RegularMassChart
