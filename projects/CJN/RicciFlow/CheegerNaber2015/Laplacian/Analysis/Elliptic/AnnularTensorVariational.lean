/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorEnergyCoercivity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Scalar
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Actual closed annular test subspace of the canonical tensor H1 completion. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual smooth compact scalar tests vanishing outside the outer ball and on
its inner ball, as a submodule of the canonical H1 test space. -/
def annularTensorTests (g : SmoothRiemannianMetric I M) (o : M) :
    Submodule ℝ (SmoothCcTensorH1 g 0 0) where
  carrier := {S | Function.support (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆
    riemannianBallOf g o 2 ∧ EqOn (TensorRSField.scalar0 S.toCcTensor.toSection)
      (fun _ => 0) (riemannianBallOf g o 1)}
  zero_mem' := by
    simp [SmoothCcTensorH1.toCcTensor_zero, SmoothCcTensor.toSection_zero,
      TensorRSField.scalar0_zero, EqOn]
  add_mem' := by
    intro S T hS hT
    have hadd : TensorRSField.scalar0 (S + T).toCcTensor.toSection =
        TensorRSField.scalar0 S.toCcTensor.toSection +
          TensorRSField.scalar0 T.toCcTensor.toSection := by
      rw [SmoothCcTensorH1.toCcTensor_add, SmoothCcTensor.toSection_add,
        TensorRSField.scalar0_add]
    constructor
    · rw [hadd]
      exact (Function.support_add _ _).trans (union_subset hS.1 hT.1)
    · intro x hx
      rw [hadd, Pi.add_apply, hS.2 hx, hT.2 hx]
      simp
  smul_mem' := by
    intro c S hS
    have hsm : TensorRSField.scalar0 (c • S).toCcTensor.toSection =
        c • TensorRSField.scalar0 S.toCcTensor.toSection := by
      rw [SmoothCcTensorH1.toCcTensor_smul, SmoothCcTensor.toSection_smul,
        TensorRSField.scalar0_smul]
    constructor
    · rw [hsm]
      exact (Function.support_smul_subset_right _ _).trans hS.1
    · intro x hx
      rw [hsm, Pi.smul_apply, hS.2 hx, smul_zero]

/-- Closed annular test space inside the existing canonical H1 completion. -/
def annularTensorH1Space (g : SmoothRiemannianMetric I M) (o : M) :
    Submodule ℝ (TensorH1Compl g 0 0) :=
  ((annularTensorTests g o).map (smoothToTensorH1Compl g 0 0).toLinearMap).topologicalClosure

instance annularTensorH1Space_complete (g : SmoothRiemannianMetric I M) (o : M) :
    CompleteSpace (annularTensorH1Space g o) :=
  ((annularTensorTests g o).map
    (smoothToTensorH1Compl g 0 0).toLinearMap).isClosed_topologicalClosure.completeSpace_coe

/-- Local Ricci control supplies actual coercivity on the closed annular space. -/
theorem exists_annularTensorH1Space_coercivity
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : annularTensorH1Space g o,
      ‖u‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_annular_tensor_h1_closure_coercivity g hg hn o hRic
  refine ⟨C, hC, fun u => hb u ?_⟩
  exact u.property
/-- A genuine scalar L2 forcing has a unique canonical annular H1 variational
solution. Identifying its gradient representative and local PDE regularity is
separate work; neither boundary continuity nor an actual smooth solution is asserted. -/
theorem exists_unique_annular_tensor_variational
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ∃! u : annularTensorH1Space g o, ∀ v : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ =
        ⟪F, tensorH1ScalarLpNoncompact g v⟫_ℝ := by
  let P := annularTensorH1Space g o
  let D : P →L[ℝ] TensorL2 0 1 g :=
    (tensorCovGradL2Compl g 0 0).comp P.subtypeL
  let B : P →L[ℝ] P →L[ℝ] ℝ := (innerSL ℝ).bilinearComp D D
  obtain ⟨C, hC, hb⟩ := exists_annularTensorH1Space_coercivity g hg hn o hRic
  have hc : IsCoercive B := by
    refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
    intro u
    change C⁻¹ * ‖u‖ * ‖u‖ ≤ ⟪D u, D u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    calc
      _ = C⁻¹ * ‖u‖ ^ 2 := by ring
      _ ≤ C⁻¹ * (C * ‖D u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hb u) (inv_nonneg.mpr hC.le)
      _ = ‖D u‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  let L : P →L[ℝ] ℝ := (tensorH1ScalarForcingNoncompact g F).comp P.subtypeL
  let f : P := (InnerProductSpace.toDual ℝ P).symm L
  let e := hc.continuousLinearEquivOfBilin
  refine ⟨e.symm f, ?_, ?_⟩
  · intro v
    change B (e.symm f) v = L v
    rw [← hc.continuousLinearEquivOfBilin_apply]
    change ⟪e (e.symm f), v⟫_ℝ = L v
    rw [e.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  · intro u hu
    have he : f = e u := hc.unique_continuousLinearEquivOfBilin (fun v => by
      change ⟪(InnerProductSpace.toDual ℝ P).symm L, v⟫_ℝ = B u v
      rw [InnerProductSpace.toDual_symm_apply]
      exact (hu v).symm)
    apply e.injective
    rw [e.apply_symm_apply]
    exact he.symm
end DifferentialGeometry
