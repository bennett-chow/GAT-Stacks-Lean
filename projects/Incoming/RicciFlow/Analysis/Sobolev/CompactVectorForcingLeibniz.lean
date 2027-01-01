/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier

/-! # Actual completed vector forcing product rule -/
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

/-- The actual geometric forcing obeys its first-order product rule on native completions. -/
def compactVectorForcingLeibnizContract (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) : Prop :=
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ), HasCompactSupport φ →
    ∃ (Aφ Bφ : ℝ) (hAφ : 0 ≤ Aφ) (hBφ : 0 ≤ Bφ)
      (haφ : ∀ x, |φ x| ≤ Aφ)
      (hbφ : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ Bφ),
    ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ x, Y.val x = (LeviCivita g).toFun Γ.val x (gradFun g φ x)) ∧
      tsupport (Y.val : ∀ x, TangentSpace I x) ⊆ tsupport (Γ.val : ∀ x, TangentSpace I x) ∧
      let L := (compact_tensor_l2_contraction g 1 0 (compactTangentTensorEquiv g Y)).2.choose
      ∀ u : TensorH1Compl g 1 0,
        F (vectorH1Mul g φ hφ Aφ Bφ hAφ hBφ haφ hbφ u) =ᵐ[riemannianVolumeMeasure I M g]
          fun x => φ x * F u x - 2 * L (TensorH1ComplToTensorL2 g 1 0 u) x

open private directional directional_support mixed_rankOne tensor_scalar_core scalar_toFun from
  RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing
open private scalarLpMul mul_memLp from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier

omit [SigmaCompactSpace M] in
private lemma mixed_product (g : SmoothRiemannianMetric I M)
    (Γ U : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
    tensorInnerPointwise g 1 1 x
      ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x)
      ((covGrad g 1 0 (compactTangentTensorEquiv g (compactTangentMul φ hφ U))).toFun x) =
    φ x * tensorInnerPointwise g 1 1 x
      ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x)
      ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x) +
    g.inner x ((directional g Γ φ hφ).val x) (U.val x) := by
  have h := mixed_rankOne g Γ U φ hφ x
  change tensorInnerPointwise g 1 1 x
    ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x)
    ((covGrad g 1 0 (compactTangentTensorEquiv g (compactTangentMul φ hφ U)) -
      scalarSmul g 1 1 ⟨φ, hφ⟩ (covGrad g 1 0 (compactTangentTensorEquiv g U))).toFun x) =
    g.inner x ((directional g Γ φ hφ).val x) (U.val x) at h
  rw [SmoothCcTensor.toFun_sub, Pi.sub_apply, scalar_toFun,
    sub_eq_add_neg, ← neg_one_smul ℝ, smul_smul] at h
  simp only [tensorInnerPointwise_add_right, tensorInnerPointwise_smul_right] at h
  change _ + (-1 * φ x) * _ = _ at h
  linarith

private lemma completed_product (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (Aφ Bφ : ℝ)
    (hAφ : 0 ≤ Aφ) (hBφ : 0 ≤ Bφ) (haφ : ∀ x, |φ x| ≤ Aφ)
    (hbφ : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ Bφ)
    (u : TensorH1Compl g 1 0) :
    let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
    let L := (compact_tensor_l2_contraction g 1 0
      (compactTangentTensorEquiv g (directional g Γ φ hφ))).2.choose
    F (vectorH1Mul g φ hφ Aφ Bφ hAφ hBφ haφ hbφ u) =
      scalarLpMul g φ hφ Aφ haφ (F u) -
        (2 : ℝ) • L (TensorH1ComplToTensorL2 g 1 0 u) := by
  dsimp only
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  let L := (compact_tensor_l2_contraction g 1 0
    (compactTangentTensorEquiv g (directional g Γ φ hφ))).2.choose
  change F (vectorH1Mul g φ hφ Aφ Bφ hAφ hBφ haφ hbφ u) =
    scalarLpMul g φ hφ Aφ haφ (F u) - (2 : ℝ) • L (TensorH1ComplToTensorL2 g 1 0 u)
  refine (denseRange_compactTangentTensorH1 g).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  change F (vectorH1Mul g φ hφ Aφ Bφ hAφ hBφ haφ hbφ
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) =
    scalarLpMul g φ hφ Aφ haφ (F
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) -
    (2 : ℝ) • L (TensorH1ComplToTensorL2 g 1 0
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
  rw [vectorH1Mul_core, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  apply Lp.ext
  have hF := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.1
  have hL := (compact_tensor_l2_contraction g 1 0
    (compactTangentTensorEquiv g (directional g Γ φ hφ))).2.choose_spec.1.1
  have hm : scalarLpMul g φ hφ Aφ haφ (F
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) =ᵐ[_]
      fun x => φ x * F (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) x :=
    (mul_memLp g φ hφ Aφ haφ (Lp.memLp _)).coeFn_toLp
  filter_upwards [hF (compactTangentTensorEquiv g (compactTangentMul φ hφ U)),
    hF (compactTangentTensorEquiv g U), hm,
    hL (compactTangentTensorEquiv g U),
    Lp.coeFn_sub (scalarLpMul g φ hφ Aφ haφ
      (F (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)))
      ((2 : ℝ) • L (compactTangentTensorEquiv g U : TensorL2 1 0 g)),
    Lp.coeFn_smul (2 : ℝ) (L (compactTangentTensorEquiv g U : TensorL2 1 0 g))]
    with x hprod hu hm hL hs hsm
  rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hm, hL]
  change F _ x = φ x * F _ x - 2 * _
  rw [hprod, hu, mixed_product, ← tensor_scalar_core, scalar_toFun,
    tensorInnerPointwise_smul_right]
  have hy := tensorInnerPointwise_interiorProduct_zero g x
    ((directional g Γ φ hφ).val x) (U.val x)
  change tensorInnerPointwise g 1 0 x
    ((compactTangentTensorEquiv g (directional g Γ φ hφ)).toFun x)
    ((compactTangentTensorEquiv g U).toFun x) = _ at hy
  rw [hy]
  ring

/-- The exact canonical forcing satisfies its product rule on every native vector H¹ element. -/
theorem compact_vector_forcing_leibniz (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    compactVectorForcingLeibnizContract g Γ A := by
  dsimp only [compactVectorForcingLeibnizContract]
  intro φ hφ hc
  obtain ⟨Aφ, Bφ, hAφ, hBφ, haφ, hbφ⟩ :=
    exists_vectorMultiplier_bounds_of_compactSupport g φ hφ hc
  refine ⟨Aφ, Bφ, hAφ, hBφ, haφ, hbφ, directional g Γ φ hφ, fun _ => rfl,
    directional_support g Γ φ hφ, ?_⟩
  intro u
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  let L := (compact_tensor_l2_contraction g 1 0
    (compactTangentTensorEquiv g (directional g Γ φ hφ))).2.choose
  change F (vectorH1Mul g φ hφ Aφ Bφ hAφ hBφ haφ hbφ u) =ᵐ[_]
    fun x => φ x * F u x - 2 * L (TensorH1ComplToTensorL2 g 1 0 u) x
  rw [completed_product]
  filter_upwards [Lp.coeFn_sub (scalarLpMul g φ hφ Aφ haφ (F u))
    ((2 : ℝ) • L (TensorH1ComplToTensorL2 g 1 0 u)),
    Lp.coeFn_smul (2 : ℝ) (L (TensorH1ComplToTensorL2 g 1 0 u)),
    (mul_memLp g φ hφ Aφ haφ (Lp.memLp (F u))).coeFn_toLp] with x hs hsm hm
  rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
  change scalarLpMul g φ hφ Aφ haφ (F u) x - _ = _
  rw [show scalarLpMul g φ hφ Aφ haφ (F u) x = φ x * F u x from hm]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
