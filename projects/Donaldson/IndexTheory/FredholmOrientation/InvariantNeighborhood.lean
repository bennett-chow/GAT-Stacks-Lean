import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linter

/-! Shrink an open neighborhood of an invariant set to an invariant open
neighborhood under a compact group action. The base need not be locally
compact, Hausdorff, connected, or nonempty. -/

namespace IndexTheory.FredholmOrientation.InvariantNeighborhood

open Set Topology

variable {G B : Type*} [Group G] [MulAction G B]

/-- Points whose entire orbit is contained in the specified set. -/
def core (O : Set B) : Set B := {x | ∀ g : G, g • x ∈ O}

theorem core_subset (O : Set B) : core (G := G) O ⊆ O := by
  intro x hx
  simpa only [one_smul] using hx (1 : G)

theorem mem_core_smul_iff (O : Set B) (g : G) (x : B) :
    g • x ∈ core (G := G) O ↔ x ∈ core (G := G) O := by
  constructor
  · intro hx h
    simpa only [smul_smul, inv_mul_cancel_right] using hx (h * g⁻¹)
  · intro hx h
    simpa only [smul_smul] using hx (h * g)

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace B] [ContinuousSMul G B]

/-- Compactness is used only in the group parameter, through the tube
lemma. The infinitely many orbit conditions still define an open set. -/
theorem isOpen_core {O : Set B} (hO : IsOpen O) :
    IsOpen (core (G := G) O) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hprod : (univ : Set G) ×ˢ ({x} : Set B) ⊆
      (fun p : G × B => p.1 • p.2) ⁻¹' O := by
    rintro ⟨g, y⟩ ⟨_, hy⟩
    have heq : y = x := mem_singleton_iff.mp hy
    subst y
    exact hx g
  obtain ⟨V, N, _, hN, hGV, hxN, hVN⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (hO.preimage continuous_smul) hprod
  apply Filter.mem_of_superset (hN.mem_nhds (hxN (mem_singleton x)))
  intro y hy g
  exact hVN (show (g, y) ∈ V ×ˢ N from ⟨hGV (mem_univ g), hy⟩)

/-- The invariant neighborhood has the same underlying points and action;
no change of quotient, saturation, or new compactness of the base is used. -/
theorem exists_invariant_open {K O : Set B} (hO : IsOpen O) (hKO : K ⊆ O)
    (hK : ∀ (g : G) x, x ∈ K → g • x ∈ K) :
    ∃ N : Set B, IsOpen N ∧ K ⊆ N ∧ N ⊆ O ∧
      ∀ (g : G) x, g • x ∈ N ↔ x ∈ N := by
  refine ⟨core (G := G) O, isOpen_core hO, ?_, core_subset O, mem_core_smul_iff O⟩
  intro x hx g
  exact hKO (hK g x hx)

end IndexTheory.FredholmOrientation.InvariantNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
