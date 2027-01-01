import IndexTheory.Analysis.TwoFormCurvaturePotentialHs
import IndexTheory.Analysis.TwoFormCurvatureResolvent
import IndexTheory.Analysis.SmoothFormAlternatingL2
import IndexTheory.Analysis.AlternatingSobolevDimension
import IndexTheory.Analysis.TensorResolventSobolev
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.SmoothRepresentativeRealization

/-! # Smoothness of the actual shifted two-form curvature resolvent

The bootstrap retains the original L² solution at every spectral Sobolev level.
Smooth forcing and eigenvectors use the same affine right-side induction.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

private theorem realization_of_coeff {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs g 0 2 σ) (u : TensorL2 0 2 g)
    (h : ∀ i, v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2) u i) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ v = u := by
  apply (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 2)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ v) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  exact h i

private theorem affine_source_even_sobolev
    (f : (tensorL2AlternatingProjection g 2).range) (F : SmoothCcTensor g 0 2) (a : ℝ)
    (hf : (f : TensorL2 0 2 g) = (F : TensorL2 0 2 g) +
      a • (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g)) (k : ℕ) :
    ∃ v : TensorHs g 0 2 ((2 * k : ℕ) : ℝ), ∀ i,
      v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2)
        (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g) i := by
  let hc := tensorResolventL2_isCompactOperator g 0 2
  let u : TensorL2 0 2 g := twoFormCurvatureShiftedResolvent g f
  induction k with
  | zero =>
    have hzero : ((2 * 0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hzero]
    refine ⟨(tensorHsZeroEquivL2 hc).symm u, ?_⟩
    exact tensorHsZeroEquivL2_symm_coeff hc u
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    have hvL : tensorHsToL2 hc (by positivity) v = u :=
      realization_of_coeff g (by positivity) v u hv
    let z : TensorHs g 0 2 ((2 * k : ℕ) : ℝ) :=
      ccTensorToHs g 2 ((2 * k : ℕ) : ℝ) F + a • v -
        tensorHsTwoFormCurvaturePotential g (2 * k) v -
        ‖alternatingL2TwoFormCurvaturePotential g‖ • v
    have hVL := congrArg (fun L => L v) (tensorHsTwoFormCurvaturePotential_toL2 g (2 * k))
    simp only [ContinuousLinearMap.comp_apply] at hVL
    have hzL : tensorHsToL2 hc (by positivity) z =
        (f : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u -
          ‖alternatingL2TwoFormCurvaturePotential g‖ • u := by
      simp only [z, map_sub, map_add, map_smul, tensorHsToL2_ccTensorToHs,
        SmoothCcTensor.toL2_apply]
      rw [hVL, hvL, ← hf]
    have horder : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [horder]
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    have hLift := tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 2
      (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)) z
    rw [hzL] at hLift
    have hR : u = tensorResolventL2 g 0 2
        ((f : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u -
          ‖alternatingL2TwoFormCurvaturePotential g‖ • u) :=
      congrArg (TensorH1ComplToTensorL2 g 0 2)
        (twoFormCurvatureShiftedSolution_eq_tensorResolvent g f)
    rw [← hR] at hLift
    intro i
    have hcoeff := congrArg (fun T => tensorL2Coeff hc T i) hLift
    rw [tensorHsToL2_tensorL2Coeff] at hcoeff
    exact hcoeff

private theorem affine_source_smooth_tensor
    (f : (tensorL2AlternatingProjection g 2).range) (F : SmoothCcTensor g 0 2) (a : ℝ)
    (hf : (f : TensorL2 0 2 g) = (F : TensorL2 0 2 g) +
      a • (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g)) :
    ∃ T : SmoothCcTensor g 0 2,
      (T : TensorL2 0 2 g) = (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g) := by
  apply spectralSmoothRealizesAsSmooth_holds g
  intro σ hσ
  obtain ⟨k, hk⟩ := exists_nat_gt σ
  obtain ⟨v, hv⟩ := affine_source_even_sobolev g f F a hf k
  have hσk : σ ≤ ((2 * k : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨tensorHsInclusion hσk v, realization_of_coeff g hσ _ _ ?_⟩
  intro i
  exact hv i

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem form_representative_of_tensor
    (u : (tensorL2AlternatingProjection g 2).range) (T : SmoothCcTensor g 0 2)
    (hT : (T : TensorL2 0 2 g) = (u : TensorL2 0 2 g)) :
    smoothFormToAlternatingL2 g 2 (smoothTensorAlternatingForm g T) = u := by
  apply Subtype.ext
  rw [smoothFormToAlternatingL2_coe, smoothFormToTensor_smoothTensorAlternatingForm,
    ← tensorL2AlternatingProjection_coe, hT]
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g 2 v

omit [NeZero (Module.finrank ℝ E)] in
/-- A solution of the actual inhomogeneous affine resolvent equation is a
smooth differential form. The equation fixes the original completed solution. -/
theorem exists_smooth_of_twoFormCurvatureShiftedResolvent_eq
    (u : (tensorL2AlternatingProjection g 2).range) (α : DifferentialForm I M 2) (a : ℝ)
    (hu : u = twoFormCurvatureShiftedResolvent g
      (smoothFormToAlternatingL2 g 2 α + a • u)) :
    ∃ β : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 β = u := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hP := tensorL2AlternatingProjection_eq_zero_of_finrank_lt g 2 (by omega)
    have hrange : (tensorL2AlternatingProjection g 2).range = ⊥ := by
      rw [hP]
      exact LinearMap.range_zero
    let : Subsingleton (tensorL2AlternatingProjection g 2).range :=
      Submodule.subsingleton_iff_eq_bot.mpr hrange
    exact ⟨0, Subsingleton.elim _ _⟩
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    obtain ⟨T, hT⟩ := affine_source_smooth_tensor g
      (smoothFormToAlternatingL2 g 2 α + a • u) (smoothFormToTensor g α) a
      (by rw [← hu]; rfl)
    refine ⟨smoothTensorAlternatingForm g T, form_representative_of_tensor g u T ?_⟩
    exact hT.trans (congrArg Subtype.val hu.symm)

omit [NeZero (Module.finrank ℝ E)] in
/-- Smooth forcing gives a smooth representative of the actual variational
curvature resolvent. -/
theorem exists_smooth_twoFormCurvatureShiftedResolvent (α : DifferentialForm I M 2) :
    ∃ β : DifferentialForm I M 2,
      smoothFormToAlternatingL2 g 2 β =
        twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) := by
  apply exists_smooth_of_twoFormCurvatureShiftedResolvent_eq g _ α 0
  simp only [zero_smul, add_zero]

omit [NeZero (Module.finrank ℝ E)] in
/-- Every eigenvector of the actual curvature resolvent has a smooth form
representative, including the zero vector. -/
theorem exists_smooth_twoFormCurvatureShiftedResolvent_eigenvector
    (f : (tensorL2AlternatingProjection g 2).range) (μ : ℝ)
    (hf : twoFormCurvatureShiftedResolvent g f = μ • f) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α = f := by
  by_cases hμ : μ = 0
  · have hf0 : f = 0 := (twoFormCurvatureShiftedResolvent_injective g) (by simpa [hμ] using hf)
    exact ⟨0, by rw [map_zero, hf0]⟩
  apply exists_smooth_of_twoFormCurvatureShiftedResolvent_eq g f 0 μ⁻¹
  rw [map_zero, zero_add, map_smul, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]

end IndexTheory.Analysis
