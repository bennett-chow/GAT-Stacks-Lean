/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Isometry

/-! # Inverse Lipschitz estimates across a finite collection of physical chart cores -/
open Filter Metric Set
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- On a compact parameter space a local inverse Lipschitz estimate survives
gluing across the chart cores. The common metric realization controls every
pair separated in the limit, with arbitrarily small uniform additive error. -/
theorem eventually_inverse_lipschitz_on_compact {X Z ι : Type*}
    [MetricSpace X] [CompactSpace X] [PseudoMetricSpace Z] {l : Filter ι}
    {j : X → Z} (hj : Isometry j) (jₙ : ι → X → Z)
    (hclose : ∀ ε > 0, ∀ᶠ n in l, ∀ x, dist (jₙ n x) (j x) < ε)
    (hloc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᶠ n in l,
      ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ 2 * dist (jₙ n a) (jₙ n b)) :
    ∀ᶠ n in l, ∀ a b, dist a b ≤ 2 * dist (jₙ n a) (jₙ n b) := by
  classical
  choose U hopen hmem hpair using hloc
  obtain ⟨T,hcover⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x,hmem x⟩)
  have hcov : (univ : Set X) ⊆ ⋃ i : T, U i := by
    intro x _
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : T => hopen i) hcov
  filter_upwards [T.eventually_all.mpr (fun i _ => hpair i),hclose (δ/4) (by positivity)]
    with n hl hc
  intro a b
  by_cases hab : dist a b < δ
  · obtain ⟨i,hi⟩ := hball a (mem_univ a)
    exact hl i i.2 a (hi (mem_ball_self hδ)) b (hi (mem_ball.mpr (dist_comm a b ▸ hab)))
  · have htri := dist_triangle4 (j a) (jₙ n a) (jₙ n b) (j b)
    rw [hj.dist_eq,dist_comm (j a) (jₙ n a)] at htri
    linarith [hc a,hc b]

end BryantBlueprint.SphericalEnd
