/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # Gluing compatible smooth tangent fields on open spacetime patches -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- One smooth field retaining every prescribed local field on its original open patch. -/
def smoothTangentGluingContract {ι : Type*} (A : Set ℝ) (B : ι → Set ℝ) (W : ι → Set M)
    (Y : ι → ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  ∃ Z : ℝ → ∀ x : M, TangentSpace I x,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ univ) ∧
    ∀ i t, t ∈ B i → ∀ x, x ∈ W i → Z t x = Y i t x

/-- Compatible smooth tangent fields on an actual open cover admit a common smooth extension. -/
def smoothTangentGluingProducer : Prop :=
  ∀ (ι : Type*) (A : Set ℝ) (B : ι → Set ℝ) (W : ι → Set M)
    (Y : ι → ℝ → ∀ x : M, TangentSpace I x),
    (∀ i, IsOpen (B i)) → (∀ i, IsOpen (W i)) →
    (∀ t ∈ A, ∀ x : M, ∃ i, t ∈ B i ∧ x ∈ W i) →
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y i p.1 p.2⟩ : TangentBundle I M)) (B i ×ˢ W i)) →
    (∀ i j t, t ∈ B i ∩ B j → ∀ x, x ∈ W i ∩ W j → Y i t x = Y j t x) →
    smoothTangentGluingContract A B W Y

/-- Glue compatible smooth tangent fields while preserving their actual local values. -/
theorem smooth_tangent_gluing (ι : Type*) (A : Set ℝ) (B : ι → Set ℝ) (W : ι → Set M)
    (Y : ι → ℝ → ∀ x : M, TangentSpace I x)
    (hB : ∀ i, IsOpen (B i)) (hW : ∀ i, IsOpen (W i))
    (hcover : ∀ t ∈ A, ∀ x : M, ∃ i, t ∈ B i ∧ x ∈ W i)
    (hY : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y i p.1 p.2⟩ : TangentBundle I M)) (B i ×ˢ W i))
    (hcompat : ∀ i j t, t ∈ B i ∩ B j → ∀ x, x ∈ W i ∩ W j → Y i t x = Y j t x) :
    smoothTangentGluingContract A B W Y := by
  classical
  let Z : ℝ → ∀ x : M, TangentSpace I x := fun t x =>
    if h : ∃ i, t ∈ B i ∧ x ∈ W i then Y h.choose t x else 0
  have he (i : ι) (t : ℝ) (ht : t ∈ B i) (x : M) (hx : x ∈ W i) : Z t x = Y i t x := by
    have hp : ∃ j, t ∈ B j ∧ x ∈ W j := ⟨i, ht, hx⟩
    dsimp only [Z]
    rw [dite_eq_left hp]
    exact hcompat hp.choose i t ⟨hp.choose_spec.1, ht⟩ x ⟨hp.choose_spec.2, hx⟩
  refine ⟨Z, ?_, he⟩
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  obtain ⟨i, hpi, hpx⟩ := hcover p.1 hp.1 p.2
  refine ⟨B i ×ˢ W i, (hB i).prod (hW i), ⟨hpi, hpx⟩, ?_⟩
  apply ((hY i).congr ?_).mono inter_subset_right
  intro q hq
  exact congrArg (fun v : TangentSpace I q.2 => (⟨q.2, v⟩ : TangentBundle I M))
    (he i q.1 hq.1 q.2 hq.2)

end DifferentialGeometry.Geometry
end
