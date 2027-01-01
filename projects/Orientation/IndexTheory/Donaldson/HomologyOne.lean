import IndexTheory.Donaldson.Targets
import DifferentialGeometry.Topology.Homology.HurewiczOne

/-! # Integral first homology of a simply connected space -/
namespace IndexTheory.Donaldson
noncomputable section
open DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- An actual singular-homology vanishing theorem, from the upstream Hurewicz map. -/
theorem integralHomology_one_eq_zero (a : integralSingularHomology 1 X) : a = 0 := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨p, hp⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  have h : p = 1 := Subsingleton.elim _ _
  have hp' : Multiplicative.ofAdd a = 1 := hp.symm.trans ((congrArg (hurewiczOne x) h).trans (map_one _))
  exact congrArg Multiplicative.toAdd hp'

end
end IndexTheory.Donaldson
