import IndexTheory.Geometry.EigenformDerivativeBounds3
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections
import IndexTheory.Geometry.CollarProductStar

/-!
# Derivative bounds for odd eigenforms of `B` on a closed three-manifold

The pointwise Hodge stars `⋆ : Λᵏ → Λ³⁻ᵏ` of a closed oriented Riemannian three-manifold, applied to the
alternating part of a covariant tensor, form smooth sections of the `Hom` bundle of covariant tensors
(`starHomField`), which act on smooth forms as the smooth Hodge stars (`starHomField_apply_form`).
With the Leibniz bound for smooth `Hom` fields this gives `|∇^j ⋆ω|² ≲ Σ_{a≤j} |∇^a ω|²`, and so the
derivative bounds of `EigenformDerivativeBounds3` transfer to the eigenforms
`(⋆₂ w, ⋆₀ f)` of the odd operator `B_odd = S B_ev S⁻¹` (`exists_oddSigEigen_covGrad_bound3`).
-/

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace EigenDeriv

open Analysis Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-! ### The Hodge star as a smooth `Hom` field -/

/-- The alternating part of a covariant `k`-tensor at a point. -/
def altPart {k : ℕ} (x : M) (T : TensorRSSpace 0 k I x) : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.alternatizationCLM (TensorRSSpace.toCLM T
    (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) 1))

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
theorem altPart_add {k : ℕ} (x : M) (T T' : TensorRSSpace 0 k I x) :
    altPart x (T + T') = altPart x T + altPart x T' := by
  unfold altPart
  exact map_add ContinuousMultilinearMap.alternatizationCLM
    (TensorRSSpace.toCLM T (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) 1))
    (TensorRSSpace.toCLM T' (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) 1))

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
theorem altPart_smul {k : ℕ} (x : M) (c : ℝ) (T : TensorRSSpace 0 k I x) :
    altPart x (c • T) = c • altPart x T := by
  unfold altPart
  exact map_smul ContinuousMultilinearMap.alternatizationCLM c
    (TensorRSSpace.toCLM T (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) 1))

/-- The covariant tensor of a covector `β` at `x`. -/
def outTensor {l : ℕ} (x : M) (β : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) : TensorRSSpace 0 l I x :=
  (MixedSection.eval₀ (F := E) (E := TangentSpace I) x).smulRight β.toContinuousMultilinearMap

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
theorem outTensor_add {l : ℕ} (x : M) (β β' : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
    outTensor x (β + β') = outTensor x β + outTensor x β' := by
  ext D v
  change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (β v + β' v) =
    (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • β v +
      (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • β' v
  exact smul_add _ _ _

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
theorem outTensor_smul {l : ℕ} (x : M) (c : ℝ) (β : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
    outTensor x (c • β) = c • outTensor x β := by
  ext D v
  change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (c • β v) =
    c • ((MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • β v)
  exact smul_comm _ _ _

/-- The pointwise star of the alternating part of a covariant `k`-tensor. -/
def starFibLin {k l : ℕ} (hkl : k + l = 3) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) :
    TensorRSSpace 0 k I x →ₗ[ℝ] TensorRSSpace 0 l I x where
  toFun T := outTensor x (metricHodgeStarAt hkl g o x (altPart x T))
  map_add' T T' := by
    rw [altPart_add, metricHodgeStarAt_add, outTensor_add]
  map_smul' c T := by
    rw [altPart_smul, metricHodgeStarAt_smul, outTensor_smul, RingHom.id_apply]

/-- The pointwise star as a continuous linear map of tensor fibres. -/
def starFib {k l : ℕ} (hkl : k + l = 3) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : M) :
    TensorRSSpace 0 k I x →L[ℝ] TensorRSSpace 0 l I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace 0 k I x) :=
    Tensor0SBundle.tensorRSSpace_finiteDimensional 0 k x
  haveI : T2Space (TensorRSSpace 0 l I x) := by
    unfold TensorRSSpace
    exact ContinuousLinearMap.instT2Space
  LinearMap.toContinuousLinearMap (starFibLin hkl g o x)

variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

omit [T2Space M] in
/-- `starFib` applied to a smooth tensor is the tensor of the smooth star of its alternating part,
for any smooth star operator `st` agreeing pointwise with `metricHodgeStarAt`. -/
theorem starFib_apply_section {k l : ℕ} (hkl : k + l = 3)
    (st : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l)
    (hst : ∀ α x, st α x = metricHodgeStarAt hkl g o x (α x)) (S : SmoothCcTensor g 0 k) (x : M) :
    starFib hkl g o x (S.toSection x) =
      (smoothFormToTensor g (st (smoothTensorAlternatingForm g S))).toSection x := by
  change outTensor x (metricHodgeStarAt hkl g o x (altPart x (S.toSection x))) =
    outTensor x (st (smoothTensorAlternatingForm g S) x)
  rw [hst]
  rfl

/-- **The Hodge star as a smooth `Hom` field** of covariant tensors. -/
def starHomField {k l : ℕ} (hkl : k + l = 3)
    (st : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l)
    (hst : ∀ α x, st α x = metricHodgeStarAt hkl g o x (α x)) :
    HomTensorRSField (E := E) (M := M) 0 k l I where
  toFun x := starFib hkl g o x
  contMDiff_toFun :=
    contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (V₁ := fun x : M => TensorRSSpace 0 k I x) (V₂ := fun x : M => TensorRSSpace 0 l I x)
      (φ := fun x : M => starFib hkl g o x) (fun Y => by
        let S : SmoothCcTensor g 0 k := ⟨Y, HasCompactSupport.of_compactSpace _⟩
        have h : (fun x => TotalSpace.mk' (TensorRSModel 0 l ℝ E)
            (E := fun z : M => TensorRSSpace 0 l I z) x (starFib hkl g o x (Y x))) =
            fun x => TotalSpace.mk' (TensorRSModel 0 l ℝ E)
              (E := fun z : M => TensorRSSpace 0 l I z) x
              ((smoothFormToTensor g (st (smoothTensorAlternatingForm g S))).toSection x) := by
          funext x
          rw [← starFib_apply_section g o hkl st hst S x]
        rw [h]
        exact (smoothFormToTensor g (st (smoothTensorAlternatingForm g S))).toSection.contMDiff)

/-- The `Hom` field acts on smooth forms as the smooth star. -/
theorem starHomField_apply_form {k l : ℕ} (hkl : k + l = 3)
    (st : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l)
    (hst : ∀ α x, st α x = metricHodgeStarAt hkl g o x (α x)) (α : DifferentialForm I M k) :
    homTensorRSFieldApply (I := I) (M := M) g 0 k l (starHomField g o hkl st hst)
        (smoothFormToTensor g α) = smoothFormToTensor g (st α) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [homTensorRSFieldApply_toSection]
  change starFib hkl g o x ((smoothFormToTensor g α).toSection x) = _
  rw [starFib_apply_section g o hkl st hst, smoothTensorAlternatingForm_smoothFormToTensor]

/-! ### Odd eigenforms -/

/-- `⋆₂ : Λ² → Λ¹` as a smooth `Hom` field. -/
def star2HomField : HomTensorRSField (E := E) (M := M) 0 2 1 I :=
  starHomField g o (k := 2) (l := 1) rfl (metricHodgeStar3Two g o).toLinearMap
    (fun α x => metricHodgeStar3Two_apply g o α x)

/-- `⋆₀ : Λ⁰ → Λ³` as a smooth `Hom` field. -/
def star0HomField : HomTensorRSField (E := E) (M := M) 0 0 3 I :=
  starHomField g o (k := 0) (l := 3) rfl (metricHodgeStar3Zero g o).toLinearMap
    (fun α x => metricHodgeStar3Zero_apply g o α x)

/-- **Derivative bounds for eigenforms of the odd operator `B_odd` on `Λ¹ ⊕ Λ³`**: for
`B_odd ξ = λ ξ`, `|∇^j ξ_k(x)|² ≤ C (1 + |λ|)^{4(j+2)} ‖S⁻¹ ξ‖²`, where `S⁻¹ ξ` is the even
eigenform with the same eigenvalue. -/
theorem exists_oddSigEigen_covGrad_bound3 [I.Boundaryless] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (ξ : DifferentialForm I M 1 × DifferentialForm I M 3),
      oddSignatureOperator3 g o ξ = lam • ξ → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (1 + j) x
            ((iteratedCovGrad g 0 1 j (smoothFormToTensor g ξ.1)).toSection x) ≤
          C * (1 + |lam|) ^ (4 * (j + 2)) * ‖evenFormToL2 g ((evenOddStar g o).symm ξ)‖ ^ 2 ∧
        riemannianFiberNormSq (I := I) (M := M) g 0 (3 + j) x
            ((iteratedCovGrad g 0 3 j (smoothFormToTensor g ξ.2)).toSection x) ≤
          C * (1 + |lam|) ^ (4 * (j + 2)) * ‖evenFormToL2 g ((evenOddStar g o).symm ξ)‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hb⟩ := exists_evenSigEigen_covGrad_bound3_le g o j
  obtain ⟨cc₂, hcc₂, hw₂⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound g 0 2 1 (star2HomField g o)
  obtain ⟨cc₀, hcc₀, hw₀⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound g 0 0 3 (star0HomField g o)
  refine ⟨(cc₂ j + cc₀ j) * ((j : ℝ) + 1) * C,
    mul_nonneg (mul_nonneg (add_nonneg (hcc₂ j) (hcc₀ j)) (by positivity)) hC, fun lam ξ hξ x => ?_⟩
  set u := (evenOddStar g o).symm ξ with hu_def
  have hξu : ξ = evenOddStar g o u := (LinearEquiv.apply_symm_apply _ _).symm
  have hu : evenSignatureOperator3 g o u = lam • u :=
    (oddSignatureOperator3_eigen_iff g o u lam).mp (by rw [← hξu]; exact hξ)
  have h1 : ξ.1 = metricHodgeStar3Two g o u.2 := by
    rw [hξu]
    rfl
  have h2 : ξ.2 = metricHodgeStar3Zero g o u.1 := by
    rw [hξu]
    rfl
  set P := (1 + |lam|) ^ (4 * (j + 2)) with hP
  set N := ‖evenFormToL2 g u‖ ^ 2 with hN
  have hPN : 0 ≤ C * P * N := mul_nonneg (mul_nonneg hC (by positivity)) (by positivity)
  have hsum : ∀ (c : ℝ), 0 ≤ c → ∀ (F : ℕ → ℝ), (∀ i ≤ j, F i ≤ C * P * N) →
      c * ∑ i ∈ Finset.range (j + 1), F i ≤ c * (((j : ℝ) + 1) * (C * P * N)) := by
    intro c hc F hF
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (Finset.sum_le_sum fun i hi => hF i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_rfl
  constructor
  · have ht : smoothFormToTensor g ξ.1 =
        homTensorRSFieldApply (I := I) (M := M) g 0 2 1 (star2HomField g o)
          (smoothFormToTensor g u.2) := by
      rw [h1, star2HomField, starHomField_apply_form]
      rfl
    rw [ht]
    refine (hw₂ _ j x).trans ((hsum _ (hcc₂ j) _ fun i hi => (hb lam u hu i hi x).2).trans ?_)
    have : cc₂ j * (((j : ℝ) + 1) * (C * P * N)) ≤ (cc₂ j + cc₀ j) * ((j : ℝ) + 1) * C * P * N := by
      nlinarith [mul_nonneg (mul_nonneg (hcc₀ j) (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)) hPN]
    exact this.trans (le_of_eq (by ring))
  · have ht : smoothFormToTensor g ξ.2 =
        homTensorRSFieldApply (I := I) (M := M) g 0 0 3 (star0HomField g o)
          (smoothFormToTensor g u.1) := by
      rw [h2, star0HomField, starHomField_apply_form]
      rfl
    rw [ht]
    refine (hw₀ _ j x).trans ((hsum _ (hcc₀ j) _ fun i hi => (hb lam u hu i hi x).1).trans ?_)
    have : cc₀ j * (((j : ℝ) + 1) * (C * P * N)) ≤ (cc₂ j + cc₀ j) * ((j : ℝ) + 1) * C * P * N := by
      nlinarith [mul_nonneg (mul_nonneg (hcc₂ j) (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)) hPN]
    exact this.trans (le_of_eq (by ring))

end EigenDeriv

end IndexTheory

end
