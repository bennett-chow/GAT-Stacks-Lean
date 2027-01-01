/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedOrthonormalFrameChart
public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-! # Smooth intrinsic metric frames of the original vector bundle

The metric and orientation are the supplied original data. The constructed intrinsic
frames have smooth columns in the original total space, with its unchanged topology.
-/

public section
noncomputable section
open Bundle TopologicalSpace TauCeti
open scoped Bundle Manifold ContDiff

namespace Smoothability

section MetricFrames

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]

/-- The given smooth metric and continuous bundle orientation have local actual metric
frames with smooth original total-space columns. No fibre topology is replaced. -/
theorem exists_local_smooth_metric_frame
    (hF : Module.finrank ℝ F = 4) (g : ContMDiffRiemannianMetric IB ∞ F E)
    (o : VectorBundleOrientation F E (Fin 4)) (x : B) :
    ∃ U : Opens B, x ∈ U ∧ ∃ f : C(U, OrientedMetricFrame F E (realCliffordForm 4 0)
      (fun y => (g.inner y).toBilinForm.toQuadraticMap)
      (Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))) o),
      (∀ y : U, (f y).proj = y.val) ∧
      ∀ i : Fin 4, ContMDiff IB (IB.prod 𝓘(ℝ, F)) ∞
        (fun y : U => (f y).evaluation.2 (Pi.single i 1)) := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  let : ∀ y, IsTopologicalAddGroup (E y) :=
    fun y => vectorBundle_fiber_isTopologicalAddGroup ℝ F E y
  let : ∀ y, ContinuousSMul ℝ (E y) :=
    fun y => vectorBundle_fiber_continuousSMul ℝ F E y
  let : ∀ y, ContinuousConstSMul ℝ (E y) := fun y => inferInstance
  let : Bundle.RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let : ∀ y, NormedAddCommGroup (E y) := fun y => inferInstance
  let : ∀ y, InnerProductSpace ℝ (E y) := fun y => inferInstance
  let : IsContMDiffRiemannianBundle IB ∞ F E := inferInstance
  let : IsContinuousRiemannianBundle F E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := ∞)
  obtain ⟨U, hx, b, hb, hbo⟩ :=
    exists_local_smooth_oriented_orthonormalBasis (IB := IB) (k := ∞) hF o x
  let m : F ≃L[ℝ] (Fin 4 → ℝ) :=
    (Module.finBasisOfFinrankEq ℝ F hF).equivFun.toContinuousLinearEquiv
  let c := orientedOrthonormalFrameChart o U b (fun i => (hb i).continuous) hbo m
  refine ⟨U, hx, ⟨c.frame, c.continuous_frame⟩, fun _ => rfl, fun i => ?_⟩
  apply (hb i).congr
  intro y
  change TotalSpace.mk' F y.val
    ((c.coordinates y.val y.property).toLinearEquiv.symm (Pi.single i 1)) =
      TotalSpace.mk' F y.val (b y i)
  rw [orientedOrthonormalFrameChart_coordinates, Module.Basis.equivFun_symm_apply]
  simp

end MetricFrames

end Smoothability
