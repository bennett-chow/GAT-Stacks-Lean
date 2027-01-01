/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.EmbeddedSmoothCorestriction
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import Smoothability.Topology.OrientedOrthonormalFrameChart
public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Projection

/-! # Smooth original special-orthogonal range transitions

The canonical closed-subgroup atlas detects smoothness in the actual ambient matrix
coordinates. Applied to oriented orthonormal frames, this supplies the precise smooth
SO-range input required by the original Spin projection's local lifting theorem.
-/

public section
noncomputable section
open Bundle TauCeti TauCeti.CliffordAlgebra
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace Smoothability
attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SORange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))
local notation "SOModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SORange(n)))

/-- Smoothness in the original matrix algebra implies smoothness in the canonical
special-orthogonal range atlas. The existing subgroup topology and atlas are retained. -/
theorem contMDiff_specialOrthogonalRange_of_matrix (n : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → SORange(n))
    (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (fun x => ((f x : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ))) :
    ContMDiff I 𝓘(ℝ, SOModel(n)) ∞ f :=
  embeddedUnitsSubgroup_contMDiff_of_ambient
    (realCliffordSpecialOrthogonalEmbeddedLieSubgroupData n) f hf

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContMDiffRiemannianBundle IB ∞ F E]
  (o : ∀ x, Orientation ℝ (E x) (Fin 4))
  (U V : TopologicalSpace.Opens B)
  (b : ∀ x : U, OrthonormalBasis (Fin 4) ℝ (E x.val))
  (c : ∀ x : V, OrthonormalBasis (Fin 4) ℝ (E x.val))
  (hb : ∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) ∞
    (fun x : U => TotalSpace.mk' F x.val (b x i)))
  (hc : ∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) ∞
    (fun x : V => TotalSpace.mk' F x.val (c x i)))
  (hbo : ∀ x : U, (b x).toBasis.orientation = o x.val)
  (hco : ∀ x : V, (c x).toBasis.orientation = o x.val)
  (m m' : F ≃L[ℝ] (Fin 4 → ℝ))

/-- The actual original normalized-chart transition is smooth in the canonical SO range,
using the same metric and orientation for both frames. This is stronger than ambient matrix
smoothness and gives the precise input for smooth continuous Spin lifts. -/
theorem contMDiff_orientedOrthonormalFrameChart_transition_range :
    let _ : IsContinuousRiemannianBundle F E :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := ∞)
    ContMDiff IB 𝓘(ℝ, SOModel(4)) ∞ (fun x : ↥(U ⊓ V) =>
      (QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordForm 4 0 : QuadraticForm ℝ (Fin 4 → ℝ))).rangeRestrict
        ((orientedOrthonormalFrameChart o U b (fun i => (hb i).continuous) hbo m).transition
          (orientedOrthonormalFrameChart o V c (fun i => (hc i).continuous) hco m')
          x.val x.property.1 x.property.2)) := by
  let _ : IsContinuousRiemannianBundle F E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := ∞)
  apply contMDiff_specialOrthogonalRange_of_matrix 4
  exact contMDiff_orientedOrthonormalFrameChart_transition_matrix
    o U b hbo m V c hco m' hb hc

end Smoothability
