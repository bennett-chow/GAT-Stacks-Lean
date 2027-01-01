import ChernCoefficients
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import DifferentialGeometry.Topology.Homology.EulerCharacteristic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.GroupTheory.Perm.Fin

/-! The convention in dimension zero is integration against counting measure.
The normalized Pfaffian is a sum with one term, an empty product. -/
noncomputable section
open DifferentialGeometry Equiv Equiv.Perm MeasureTheory
open scoped Manifold BigOperators

namespace IndexTheory.EvenRank

def emptyEuler (F : Fin 0 → Fin 0 → ℝ) : ℝ :=
  coefficient 0 0 * ∑ τ : Perm (Fin 0), sign τ •
    ∏ i : Fin 0, F (τ ⟨2*i.val,by omega⟩) (τ ⟨2*i.val+1,by omega⟩)

theorem emptyEuler_one (F : Fin 0 → Fin 0 → ℝ) : emptyEuler F = 1 := by
  rw [emptyEuler,Fintype.sum_unique]
  have h : (default : Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  simp [h,coefficient, Nat.doubleFactorial]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- There is exactly one empty curvature matrix at each point. -/
theorem moving_frames_zero (F : M → Fin 0 → Fin 0 → ℝ) :
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
    (∫ x, emptyEuler (F x) ∂Measure.count) =
      (Homology.eulerChar ℚ (TopCat.of M) : ℝ) := by
  let : DiscreteTopology M := discrete_topology_of_subsingleton_model 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  let : Finite M := finite_of_compact_subsingleton_model 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  let : Fintype M := Fintype.ofFinite M
  refine ⟨Homology.finiteHomologyType_of_finite_totallyDisconnected ℚ, ?_⟩
  rw [Homology.eulerChar_of_finite_totallyDisconnected,integral_count]
  change (∑ x : M, emptyEuler (F x)) = ((Nat.card M : ℤ) : ℝ)
  simp [emptyEuler_one,Nat.card_eq_fintype_card]
end IndexTheory.EvenRank
