/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactVectorForcingLeibniz

/-! # Actual smooth finite-frame forcing coefficients -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual smooth coefficients realize the forcing on finite smooth frame combinations. -/
def compactFrameForcingContract (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) {n : ℕ}
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M) : Prop :=
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  let TG := compactTangentTensorEquiv g Γ
  let B := (2 : ℝ) • vectorWeakConnectionCoreOutput g TG - compactTangentTensorEquiv g A
  ∃ a : Fin n → compactlySupportedSmoothFunctions I M,
  ∃ b : Fin n → Fin n → compactlySupportedSmoothFunctions I M,
    (∀ j x, (a j).val x =
      tensorInnerPointwise g 1 0 x (B.toFun x) ((compactTangentTensorEquiv g (V j)).toFun x) -
        2 * tensorInnerPointwise g 1 1 x ((covGrad g 1 0 TG).toFun x)
          ((covGrad g 1 0 (compactTangentTensorEquiv g (V j))).toFun x)) ∧
    (∀ j l x, (b j l).val x = -2 * g.inner x
      ((LeviCivita g).toFun Γ.val x (gradFun g (ξ l) x)) ((V j).val x)) ∧
    ∀ φ : Fin n → C^∞⟮I, M; ℝ⟯,
      let U := ∑ j, compactTangentMul (φ j) (φ j).contMDiff (V j)
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W →
        F (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) x =
          (∑ j, φ j x * (a j).val x) +
          ∑ j, ∑ l, mvfderiv I (φ j) x ((V l).val x) * (b j l).val x

open private directional tensor_scalar_core scalar_toFun from
  RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing
open private mixed_product from RicciFlow.Analysis.Sobolev.CompactVectorForcingLeibniz
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def forcingScalar (g : SmoothRiemannianMetric I M)
    (Γ A U : Core (I := I) (M := M)) : compactlySupportedSmoothFunctions I M := by
  let TG := compactTangentTensorEquiv g Γ
  let TU := compactTangentTensorEquiv g U
  let B := (2 : ℝ) • vectorWeakConnectionCoreOutput g TG - compactTangentTensorEquiv g A
  refine ⟨⟨fun x => tensorInnerPointwise g 1 0 x (B.toFun x) (TU.toFun x) -
    2 * tensorInnerPointwise g 1 1 x ((covGrad g 1 0 TG).toFun x)
      ((covGrad g 1 0 TU).toFun x), ?_⟩, ?_⟩
  · exact (Tensor.tensorInnerPointwise_contMDiff g 1 0 B TU).sub
      (contMDiff_const.mul (Tensor.tensorInnerPointwise_contMDiff g 1 1
        (covGrad g 1 0 TG) (covGrad g 1 0 TU)))
  · exact (B.hasCompactSupport_inner_cross TU).sub
      ((covGrad g 1 0 TG).hasCompactSupport_inner_cross (covGrad g 1 0 TU)).mul_left

omit [SigmaCompactSpace M] in
private lemma forcingScalar_apply (g : SmoothRiemannianMetric I M)
    (Γ A U : Core (I := I) (M := M)) (x : M) :
    (forcingScalar g Γ A U).val x =
      tensorInnerPointwise g 1 0 x
        (((2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
          compactTangentTensorEquiv g A).toFun x) ((compactTangentTensorEquiv g U).toFun x) -
      2 * tensorInnerPointwise g 1 1 x
        ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x)
        ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x) := rfl

private def derivativeScalar (g : SmoothRiemannianMetric I M)
    (Γ U : Core (I := I) (M := M)) (ξ : C^∞⟮I, M; ℝ⟯) :
    compactlySupportedSmoothFunctions I M := by
  let Y := compactTangentTensorEquiv g (directional g Γ ξ ξ.contMDiff)
  let TU := compactTangentTensorEquiv g U
  exact ⟨⟨fun x => -2 * tensorInnerPointwise g 1 0 x (Y.toFun x) (TU.toFun x),
    contMDiff_const.mul (Tensor.tensorInnerPointwise_contMDiff g 1 0 Y TU)⟩,
    (Y.hasCompactSupport_inner_cross TU).mul_left⟩

omit [SigmaCompactSpace M] in
private lemma derivativeScalar_apply (g : SmoothRiemannianMetric I M)
    (Γ U : Core (I := I) (M := M)) (ξ : C^∞⟮I, M; ℝ⟯) (x : M) :
    (derivativeScalar g Γ U ξ).val x =
      -2 * g.inner x ((LeviCivita g).toFun Γ.val x (gradFun g ξ x)) (U.val x) := by
  change -2 * tensorInnerPointwise g 1 0 x
    ((compactTangentTensorEquiv g (directional g Γ ξ ξ.contMDiff)).toFun x)
    ((compactTangentTensorEquiv g U).toFun x) = _
  congr 1
  exact tensorInnerPointwise_interiorProduct_zero g x
    ((directional g Γ ξ ξ.contMDiff).val x) (U.val x)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gradient_frame (g : SmoothRiemannianMetric I M) {n : ℕ}
    (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (x : M)
    (hspan : ∀ v : TangentSpace I x, v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x)
    (φ : C^∞⟮I, M; ℝ⟯) :
    gradFun g φ x = ∑ l, mvfderiv I φ x ((V l).val x) • gradFun g (ξ l) x := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro v
  have h := congrArg (fun w => mvfderiv I φ x w) (hspan v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp only [map_sum, sum_apply, map_smul, smul_apply, inner_gradFun]
  change mvfderiv I φ x v = ∑ l, mvfderiv I φ x ((V l).val x) * mvfderiv I (ξ l) x v
  simpa only [mul_comm] using h

omit [SigmaCompactSpace M] in
private lemma forcingScalar_product (g : SmoothRiemannianMetric I M)
    (Γ A U : Core (I := I) (M := M)) (φ : C^∞⟮I, M; ℝ⟯) (x : M) :
    (forcingScalar g Γ A (compactTangentMul φ φ.contMDiff U)).val x =
      φ x * (forcingScalar g Γ A U).val x -
        2 * g.inner x ((LeviCivita g).toFun Γ.val x (gradFun g φ x)) (U.val x) := by
  simp only [forcingScalar_apply]
  rw [mixed_product, ← tensor_scalar_core, scalar_toFun, tensorInnerPointwise_smul_right]
  change _ = φ x * _ - 2 * g.inner x ((directional g Γ φ φ.contMDiff).val x) (U.val x)
  ring

omit [SigmaCompactSpace M] in
private lemma forcingScalar_sum (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) {n : ℕ}
    (V : Fin n → Core (I := I) (M := M)) (s : Finset (Fin n)) (x : M) :
    (forcingScalar g Γ A (∑ j ∈ s, V j)).val x = ∑ j ∈ s, (forcingScalar g Γ A (V j)).val x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp only [forcingScalar_apply]
    simp only [map_zero, covGrad_zero, SmoothCcTensor.toFun_zero, Pi.zero_apply,
      tensorInnerPointwise_zero_right, mul_zero, sub_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hadd (U U' : Core (I := I) (M := M)) :
        (forcingScalar g Γ A (U + U')).val x =
          (forcingScalar g Γ A U).val x + (forcingScalar g Γ A U').val x := by
      simp only [forcingScalar_apply]
      simp only [map_add, covGrad_add, SmoothCcTensor.toFun_add, Pi.add_apply,
        tensorInnerPointwise_add_right]
      ring
    rw [hadd, ih]

/-- The actual local dual frame gives compact smooth coefficients of the native forcing. -/
theorem compact_frame_forcing (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) {n : ℕ}
    (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) :
    compactFrameForcingContract g Γ A V ξ W := by
  classical
  dsimp only [compactFrameForcingContract]
  refine ⟨fun j => forcingScalar g Γ A (V j),
    fun j l => derivativeScalar g Γ (V j) (ξ l), fun _ _ => rfl, ?_, ?_⟩
  · intro j l x
    exact derivativeScalar_apply g Γ (V j) (ξ l) x
  · intro φ
    let U := ∑ j, compactTangentMul (φ j) (φ j).contMDiff (V j)
    have hF := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.1
      (compactTangentTensorEquiv g U)
    filter_upwards [hF] with x hx
    intro hxW
    change _ = (∑ j, φ j x * (forcingScalar g Γ A (V j)).val x) +
      ∑ j, ∑ l, mvfderiv I (φ j) x ((V l).val x) * (derivativeScalar g Γ (V j) (ξ l)).val x
    rw [hx]
    change (forcingScalar g Γ A U).val x = _
    rw [forcingScalar_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [forcingScalar_product, gradient_frame g V ξ x (hspan x hxW)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    simp_rw [derivativeScalar_apply]
    simp only [Finset.mul_sum]
    rw [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
