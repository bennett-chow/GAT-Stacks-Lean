/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedOrthonormalFrame
public import Smoothability.Topology.OrthonormalFrameChart
public import Smoothability.Topology.OrientedMetricBundleChart
public import Smoothability.Topology.VectorBundleFiberTopology

/-! # Existence of original oriented metric charts

A continuous Riemannian metric and an actual vector-bundle orientation produce
normalized charts of the original rank-four bundle. Both metric and orientation
compatibility are proved for the varying orthonormal coordinates; a fixed model
equivalence alone does not supply those laws.
-/

public section
noncomputable section

open Bundle Module TauCeti
open scoped Bundle

namespace Smoothability

section Coordinates

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The positive Clifford form of actual orthonormal coordinates is the original inner square. -/
theorem realCliffordForm_orthonormalBasis_coordinates {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ G) (v : G) :
    realCliffordForm n 0 (b.toBasis.equivFun v) = inner ℝ v v := by
  have hw (i : Fin n) : realCliffordWeight n 0 i = 1 :=
    realCliffordWeight_of_lt i.isLt
  simp only [realCliffordForm_apply, hw, one_mul, Basis.equivFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  calc
    ∑ i, inner ℝ (b i) v * inner ℝ (b i) v =
        ∑ i, inner ℝ v (b i) * inner ℝ (b i) v := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun t : ℝ => t * inner ℝ (b i) v) (real_inner_comm v (b i))
    _ = inner ℝ v v := b.sum_inner_mul_inner v v

/-- The coordinate equivalence sends the original basis to the standard coordinate basis. -/
theorem _root_.Module.Basis.map_equivFun_eq_piBasis
    {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Finite ι]
    (b : Basis ι R M) : b.map b.equivFun = Pi.basisFun R ι := by
  classical
  ext i j
  simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]

end Coordinates

section RiemannianBundle

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

/-- Any specified quadratic form equal to the actual continuous metric admits normalized
original charts preserving the given actual vector-bundle orientation. -/
theorem exists_orientedMetricBundleChart_of_quadraticForm_eq_inner
    (hF : Module.finrank ℝ F = 4) (P : ∀ y, QuadraticForm ℝ (E y))
    (hP : ∀ y v, P y v = inner ℝ v v)
    (o : TauCeti.VectorBundleOrientation F E (Fin 4)) (x : B) :
    ∃ c : OrientedMetricBundleChart F E P o, x ∈ c.chart.baseSet := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  obtain ⟨U, hx, b, hb, hbo⟩ := exists_local_oriented_orthonormalBasis hF o x
  let m : F ≃L[ℝ] (Fin 4 → ℝ) :=
    (Module.finBasisOfFinrankEq ℝ F hF).equivFun.toContinuousLinearEquiv
  refine ⟨{
    chart := orthonormalFrameTrivialization U b hb m
    model := m
    metric := ?_
    orientation := ?_ }, hx⟩
  · intro y hy v
    have hc : m ((orthonormalFrameTrivialization U b hb
        m).continuousLinearEquivAt ℝ y hy v) = (b ⟨y, hy⟩).toBasis.equivFun v :=
      LinearEquiv.congr_fun
        (orthonormalFrameTrivialization_model_coordinates U b hb m y hy) v
    exact (congrArg (realCliffordForm 4 0) hc).trans
      ((realCliffordForm_orthonormalBasis_coordinates (b ⟨y, hy⟩) v).trans (hP y v).symm)
  · intro y hy
    have hc : (((orthonormalFrameTrivialization U b hb
        m).continuousLinearEquivAt ℝ y hy).trans m).toLinearEquiv =
          (b ⟨y, hy⟩).toBasis.equivFun :=
      orthonormalFrameTrivialization_model_coordinates U b hb m y hy
    refine (congrArg (fun l : E y ≃ₗ[ℝ] (Fin 4 → ℝ) =>
      Orientation.map (Fin 4) l (o y)) hc).trans ?_
    rw [← hbo ⟨y, hy⟩, ← Basis.orientation_map, Basis.map_equivFun_eq_piBasis]

/-- Continuous oriented Riemannian bundles of rank four admit normalized charts of their
original topology, for their original inner-product quadratic form. -/
theorem exists_orientedMetricBundleChart
    (hF : Module.finrank ℝ F = 4)
    (o : TauCeti.VectorBundleOrientation F E (Fin 4)) (x : B) :
    ∃ c : OrientedMetricBundleChart F E
      (fun y => LinearMap.BilinMap.toQuadraticMap (innerₗ (E y))) o,
      x ∈ c.chart.baseSet :=
  exists_orientedMetricBundleChart_of_quadraticForm_eq_inner hF _ (fun _ _ => rfl) o x

end RiemannianBundle

section Metric

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A supplied actual continuous Riemannian metric and actual bundle orientation produce
normalized original charts, retaining the pre-existing fibre and total-space topologies. -/
theorem exists_orientedMetricBundleChart_of_continuousRiemannianMetric
    (hF : Module.finrank ℝ F = 4) (g : Bundle.ContinuousRiemannianMetric F E)
    (o : TauCeti.VectorBundleOrientation F E (Fin 4)) (x : B) :
    ∃ c : OrientedMetricBundleChart F E
      (fun y => (g.inner y).toBilinForm.toQuadraticMap) o, x ∈ c.chart.baseSet := by
  let : ∀ y, IsTopologicalAddGroup (E y) :=
    fun y => vectorBundle_fiber_isTopologicalAddGroup ℝ F E y
  let : ∀ y, ContinuousSMul ℝ (E y) :=
    fun y => vectorBundle_fiber_continuousSMul ℝ F E y
  let : ∀ y, ContinuousConstSMul ℝ (E y) := fun y => inferInstance
  let : Bundle.RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let : ∀ y, NormedAddCommGroup (E y) := fun y => inferInstance
  let : ∀ y, InnerProductSpace ℝ (E y) := fun y => inferInstance
  let : IsContinuousRiemannianBundle F E := inferInstance
  exact exists_orientedMetricBundleChart_of_quadraticForm_eq_inner hF
    (fun y => (g.inner y).toBilinForm.toQuadraticMap) (fun _ _ => rfl) o x

end Metric
end Smoothability
