import IndexTheory.Donaldson.Targets
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.PathCones

/-!
# Actual third integral cohomology vanishing for the Donaldson target

Cap product with the supplied fundamental class identifies actual integral H³
with actual integral H₁. The latter vanishes by the upstream singular-chain
cone construction on a simply connected space. This does not construct a
spin-c bundle or identify its obstruction class.

This module is downstream of Donaldson and stays outside the common index layer.
-/

noncomputable section
open IndexTheory.Donaldson DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace IndexTheory.Index

variable {M : Type} [TopologicalSpace M]

/-- Cap with the supplied actual degree-four integral class. -/
def capThreeOneLinearMap (u : integralSingularHomology 4 M) :
    integralSingularCohomology 3 M →ₗ[ℤ] integralSingularHomology 1 M where
  toFun a := integralSingularCohomologyCapProduct 3 1 a u
  map_add' := by intros; simp
  map_smul' := by
    intro z a
    simp only [map_smul, integer_smul_linearMap_apply, RingHom.id_apply]
    exact (Int.cast_smul_eq_zsmul ℤ z
      (integralSingularCohomologyCapProduct 3 1 a u)).symm

/-- Degree-three cap duality uses exactly the supplied fundamental class. -/
theorem cap_three_one_bijective [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    Function.Bijective (capThreeOneLinearMap u) :=
  integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    (E := Model4) 3 1 finrank_euclideanSpace_fin.symm u hu

/-- Actual Poincaré cap equivalence in degree three. -/
def capThreeOneLinearEquiv [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    integralSingularCohomology 3 M ≃ₗ[ℤ] integralSingularHomology 1 M :=
  LinearEquiv.ofBijective (capThreeOneLinearMap u) (cap_three_one_bijective u hu)

@[simp] theorem capThreeOneLinearEquiv_apply
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (a : integralSingularCohomology 3 M) :
    capThreeOneLinearEquiv u hu a = integralSingularCohomologyCapProduct 3 1 a u := rfl

/-- Every pair of actual integral degree-three cohomology classes agrees.
No smooth structure beyond the target's underlying charts is needed here. -/
theorem integralH3_subsingleton_of_fundamentalClass4
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    Subsingleton (integralSingularCohomology 3 M) := by
  let : Subsingleton (integralSingularHomology 1 M) :=
    integralSingularHomology_one_subsingleton (X := M)
  exact (cap_three_one_bijective u hu).injective.subsingleton

/-- Vanishing as an equality in the actual singular cohomology carrier. -/
theorem integralH3_eq_zero_of_fundamentalClass4
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (a : integralSingularCohomology 3 M) : a = 0 := by
  let := integralH3_subsingleton_of_fundamentalClass4 u hu
  exact Subsingleton.elim _ _

/-- The original manifold hypotheses alone imply H³(M;ℤ)=0, since they also
produce an actual integral fundamental class. -/
theorem integralH3_subsingleton
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M] :
    Subsingleton (integralSingularCohomology 3 M) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 M
  exact integralH3_subsingleton_of_fundamentalClass4 u hu

/-- No extra geometric choice is needed for actual degree-three vanishing. -/
theorem integralH3_eq_zero
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M]
    (a : integralSingularCohomology 3 M) : a = 0 := by
  let := integralH3_subsingleton (M := M)
  exact Subsingleton.elim _ _

end IndexTheory.Index
