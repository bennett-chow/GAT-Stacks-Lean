/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.IntegratedSemidirect
import RicciFlow.Algebra.Lie.FilteredNorm

/-! # Integration of finite-dimensional real solvable Lie algebras

The induction constructs an actual smooth group with genuine global coordinates
of the second kind and an equivalence to its canonical tangent Lie algebra.
The codimension-one ideal is integrated first; its complementary derivation
then acts by actual smooth automorphisms. No Lie III or Lie II theorem is assumed.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup
universe u
namespace LieAlgebra

/-- An actual integration equipped with global ordered exponential coordinates.
The coordinate map is a genuine diffeomorphism; the Lie equivalence uses the
canonical tangent bracket of the constructed smooth group. -/
structure OrderedIntegration (L : Type u) [LieRing L] [LieAlgebra ℝ L] where
  Model : Type u
  [modelNorm : NormedAddCommGroup Model]
  [modelScalar : NormedSpace ℝ Model]
  [modelFinite : FiniteDimensional ℝ Model]
  [modelComplete : CompleteSpace Model]
  Chart : Type u
  [chartTopology : TopologicalSpace Chart]
  model : ModelWithCorners ℝ Model Chart
  [modelBoundaryless : model.Boundaryless]
  Group : Type u
  [group : _root_.Group Group]
  [topology : TopologicalSpace Group]
  [chartedSpace : ChartedSpace Chart Group]
  [hausdorff : T2Space Group]
  [lieGroup : LieGroup model ∞ Group]
  Index : Type
  [indexFinite : Fintype Index]
  coordinates : OrderedExponentialCoordinates (I := model) (G := Group) Index
  tangentEquiv : letI : LieGroup model (minSmoothness ℝ 3) Group :=
      LieGroup.of_le (n := ∞) (by simp)
    L ≃ₗ⁅ℝ⁆ GroupLieAlgebra model Group

attribute [instance] OrderedIntegration.modelNorm OrderedIntegration.modelScalar
  OrderedIntegration.modelFinite OrderedIntegration.modelComplete
  OrderedIntegration.chartTopology OrderedIntegration.modelBoundaryless
  OrderedIntegration.group OrderedIntegration.topology OrderedIntegration.chartedSpace
  OrderedIntegration.hausdorff OrderedIntegration.lieGroup OrderedIntegration.indexFinite

namespace OrderedIntegration
variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

/-- The actual integrating group is contractible by its constructed coordinates. -/
instance instContractibleSpace (s : OrderedIntegration L) : ContractibleSpace s.Group :=
  s.coordinates.contractibleSpace

/-- In particular the constructed integrating group is simply connected. -/
instance instSimplyConnectedSpace (s : OrderedIntegration L) : SimplyConnectedSpace s.Group :=
  inferInstance

private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The actual model dimension equals the dimension of the integrated algebra. -/
theorem finrank_model (s : OrderedIntegration L) :
    Module.finrank ℝ s.Model = Module.finrank ℝ L :=
  s.tangentEquiv.toLinearEquiv.finrank_eq.symm

/-- Nilpotence is transported to the canonical tangent bracket. This does not
identify Lie-algebra nilpotence with group nilpotence. -/
theorem isNilpotent_tangent [LieRing.IsNilpotent L] (s : OrderedIntegration L) :
    LieRing.IsNilpotent (GroupLieAlgebra s.model s.Group) :=
  s.tangentEquiv.symm.injective.lieAlgebra_isNilpotent

variable [FiniteDimensional ℝ L] [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)

/-- The actual zero-dimensional vector group supplies the induction base. -/
def ofSubsingleton [Subsingleton L] : OrderedIntegration L := by
  letI : IsLieAbelian L := ⟨fun _ _ => Subsingleton.elim _ _⟩
  exact {
    Model := L
    Chart := L
    model := 𝓘(ℝ, L)
    Group := Multiplicative L
    Index := PEmpty
    coordinates := Multiplicative.orderedCoordinatesOfSubsingleton
    tangentEquiv := Multiplicative.tangentVectorLieEquiv }

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Extend an actual integration by an arbitrary derivation. The resulting
coordinates and tangent equivalence are produced, not supplied by the caller. -/
def semidirect (s : OrderedIntegration L) (D : LieDerivation ℝ L L) :
    OrderedIntegration (L ⋊⁅scalarDerivationAction D⁆ ℝ) := by
  letI : LieGroup s.model (minSmoothness ℝ 3) s.Group :=
    LieGroup.of_le (n := ∞) (by simp)
  exact {
    Model := s.Model × ℝ
    Chart := ModelProd s.Chart ℝ
    model := s.model.prod 𝓘(ℝ, ℝ)
    Group := s.coordinates.semidirectGroup s.tangentEquiv D
    Index := s.Index ⊕ PUnit
    coordinates := s.coordinates.semidirectCoordinates s.tangentEquiv D
    tangentEquiv := s.coordinates.semidirectTangentEquiv s.tangentEquiv D }

end OrderedIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem nonempty_orderedIntegration_of_finrank (n : ℕ) :
    ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
      [IsSolvable L], Module.finrank ℝ L = n → Nonempty (OrderedIntegration L) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ _ _ hn
    classical
    let : InnerProductSpace.Core ℝ L := (Module.finBasis ℝ L).euclideanInnerProductCore
    rcases subsingleton_or_nontrivial L with hL | hL
    · let := hL
      exact ⟨OrderedIntegration.ofSubsingleton⟩
    · let := hL
      obtain ⟨χ, z, hz⟩ := exists_character_apply_eq_one (K := ℝ) (L := L)
      have hdim := finrank_ker_character_add_one χ hz
      have hlt : Module.finrank ℝ χ.ker < n := by omega
      obtain ⟨s⟩ := ih (Module.finrank ℝ χ.ker) hlt χ.ker rfl
      let : InnerProductSpace.Core ℝ χ.ker :=
        (Module.finBasis ℝ χ.ker).euclideanInnerProductCore
      let t := s.semidirect (idealAdjointDerivation χ.ker z)
      let : LieGroup t.model (minSmoothness ℝ 3) t.Group :=
        LieGroup.of_le (n := ∞) (by simp)
      exact ⟨{ t with
        tangentEquiv := (characterSemidirectEquiv χ z hz).symm.trans t.tangentEquiv }⟩

/-- Every finite-dimensional real solvable Lie algebra has an actual contractible
smooth integration with global ordered exponential coordinates. -/
theorem nonempty_orderedIntegration (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [IsSolvable L] : Nonempty (OrderedIntegration L) :=
  nonempty_orderedIntegration_of_finrank (Module.finrank ℝ L) L rfl

/-- The nilpotent case of the actual integration theorem. Group nilpotence is a
separate conclusion; this statement supplies the simply connected integration. -/
theorem nonempty_orderedIntegration_of_nilpotent (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieRing.IsNilpotent L] : Nonempty (OrderedIntegration L) :=
  nonempty_orderedIntegration L

end LieAlgebra
