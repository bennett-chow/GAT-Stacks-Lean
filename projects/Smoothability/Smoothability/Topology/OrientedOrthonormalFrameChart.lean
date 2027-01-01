/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedMetricChartExistence
public import Smoothability.Topology.SmoothOrthonormalFrameTransition

/-! # Oriented orthonormal charts and their smooth original transition matrices

This constructor retains the original vector-bundle topology. Smoothness is proved for the
actual transition entries through the supplied smooth frame columns, with no claim that
arbitrary previously chosen continuous charts belong to a smooth atlas.
-/

public section
noncomputable section
open Bundle Module TauCeti
open scoped Bundle Manifold ContDiff Matrix.Norms.Operator
namespace Smoothability
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  (o : ∀ x, Orientation ℝ (E x) (Fin 4))
  (U : TopologicalSpace.Opens B)
  (b : ∀ x : U, OrthonormalBasis (Fin 4) ℝ (E x.val))
  (hb : ∀ i, Continuous (fun x : U => TotalSpace.mk' F x.val (b x i)))
  (hbo : ∀ x : U, (b x).toBasis.orientation = o x.val)
  (m : F ≃L[ℝ] (Fin 4 → ℝ))

/-- The actual linear chart determined by an oriented orthonormal basis, normalized by the
specified model equivalence. Its metric and orientation equations refer to the original fibres. -/
@[expose] def orientedOrthonormalFrameChart : OrientedMetricBundleChart F E
    (fun y => LinearMap.BilinMap.toQuadraticMap (innerₗ (E y))) o where
  chart := orthonormalFrameTrivialization U b hb m
  model := m
  metric := by
    intro y hy v
    have hc := LinearEquiv.congr_fun
      (orthonormalFrameTrivialization_model_coordinates U b hb m y hy) v
    exact (congrArg (realCliffordForm 4 0) hc).trans
      (realCliffordForm_orthonormalBasis_coordinates (b ⟨y, hy⟩) v)
  orientation := by
    intro y hy
    have hc := orthonormalFrameTrivialization_model_coordinates U b hb m y hy
    refine (congrArg (fun l : E y ≃ₗ[ℝ] (Fin 4 → ℝ) =>
      Orientation.map (Fin 4) l (o y)) hc).trans ?_
    rw [← hbo ⟨y, hy⟩, ← Basis.orientation_map, Basis.map_equivFun_eq_piBasis]

/-- Normalized coordinates of the constructed original chart are exactly the basis coordinates. -/
theorem orientedOrthonormalFrameChart_coordinates (x : B) (hx : x ∈ U) :
    ((orientedOrthonormalFrameChart o U b hb hbo m).coordinates x hx).toLinearEquiv =
      (b ⟨x, hx⟩).toBasis.equivFun :=
  orthonormalFrameTrivialization_model_coordinates U b hb m x hx

variable (V : TopologicalSpace.Opens B)
  (c : ∀ x : V, OrthonormalBasis (Fin 4) ℝ (E x.val))
  (hc : ∀ i, Continuous (fun x : V => TotalSpace.mk' F x.val (c x i)))
  (hco : ∀ x : V, (c x).toBasis.orientation = o x.val)
  (m' : F ≃L[ℝ] (Fin 4 → ℝ))

/-- The matrix of the actual SO transition of these charts is the original change-of-basis
matrix, with the second frame supplying rows and the first frame supplying columns. -/
theorem orientedOrthonormalFrameChart_transition_matrix (x : ↥(U ⊓ V)) (i j : Fin 4) :
    (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordForm 4 0)
      ((orientedOrthonormalFrameChart o U b hb hbo m).transition
        (orientedOrthonormalFrameChart o V c hc hco m') x.val x.property.1 x.property.2) :
          Matrix (Fin 4) (Fin 4) ℝ) i j =
      (c ⟨x.val, x.property.2⟩).toBasis.equivFun (b ⟨x.val, x.property.1⟩ j) i := by
  simp only [QuadraticMap.specialOrthogonalToGeneralLinear_apply]
  have he := orientedOrthonormalFrameChart_coordinates o U b hb hbo m x.val x.property.1
  have hf := orientedOrthonormalFrameChart_coordinates o V c hc hco m' x.val x.property.2
  change ((orientedOrthonormalFrameChart o V c hc hco m').coordinates x.val
    x.property.2).toLinearEquiv
      (((orientedOrthonormalFrameChart o U b hb hbo m).coordinates x.val
        x.property.1).toLinearEquiv.symm (Pi.single j 1)) i = _
  rw [he, hf, Basis.equivFun_symm_apply]
  simp

section Smooth

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] {k : ℕ∞ω} [IsContMDiffRiemannianBundle IB k F E]

/-- The actual special-orthogonal transition of the original charts has smooth ambient matrix
coordinates whenever the two given oriented orthonormal frames are smooth. -/
theorem contMDiff_orientedOrthonormalFrameChart_transition_matrix
    (hbs : ∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) k
      (fun x : U => TotalSpace.mk' F x.val (b x i)))
    (hcs : ∀ i, ContMDiff IB (IB.prod 𝓘(ℝ, F)) k
      (fun x : V => TotalSpace.mk' F x.val (c x i))) :
    ContMDiff IB 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) k (fun x : ↥(U ⊓ V) =>
      (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordForm 4 0)
        ((orientedOrthonormalFrameChart o U b (fun i => (hbs i).continuous) hbo m).transition
          (orientedOrthonormalFrameChart o V c (fun i => (hcs i).continuous) hco m')
          x.val x.property.1 x.property.2) : Matrix (Fin 4) (Fin 4) ℝ)) := by
  apply (contMDiff_orthonormalFrame_transition_matrix U V b c hbs hcs).congr
  intro x
  ext i j
  exact orientedOrthonormalFrameChart_transition_matrix o U b
    (fun i => (hbs i).continuous) hbo m V c (fun i => (hcs i).continuous) hco m' x i j

end Smooth
end Smoothability
