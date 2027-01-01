import IndexTheory.Analysis.TwoFormHeatEquation
import IndexTheory.Analysis.TwoFormCurvatureResolventRegularity
import IndexTheory.Analysis.SmoothFormL2Pairing

/-! # Positive-time smoothing of the actual two-form heat flow -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private theorem heat_resolvent_factorization {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatSemigroup g o t f = twoFormCurvatureShiftedResolvent g
      (twoFormHeatSemigroup g o (t / 2)
        ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          twoFormHeatSemigroup g o (t / 2) f -
          twoFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f)) := by
  let B := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
    twoFormHeatSemigroup g o (t / 2) f -
    twoFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f
  have h := twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g
    ⟨twoFormHeatSemigroup g o (t / 2) f,
      twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o (half_pos ht) f⟩
  rw [hodgeLaplacianTwoFormL2_heatSemigroup g o (half_pos ht) f] at h
  have hb : twoFormCurvatureShiftedResolvent g B = twoFormHeatSemigroup g o (t / 2) f := by
    simpa only [B, sub_eq_add_neg, add_comm] using h
  calc
    _ = twoFormHeatSemigroup g o (t / 2) (twoFormHeatSemigroup g o (t / 2) f) := by
      have ha := congrArg (fun L => L f) ((twoFormHeatSemigroup g o).apply_add
        (t / 2) (t / 2) (half_pos ht).le (half_pos ht).le)
      simpa only [add_halves, ContinuousLinearMap.comp_apply] using ha
    _ = twoFormHeatSemigroup g o (t / 2) (twoFormCurvatureShiftedResolvent g B) :=
      congrArg (twoFormHeatSemigroup g o (t / 2)) hb.symm
    _ = _ := congrArg (fun L => L B)
      (twoFormHeatSemigroup_commute_resolvent g o (half_pos ht).le).eq

variable [NeZero (Module.finrank ℝ E)]

private theorem heat_realization_of_coeff {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs g 0 2 σ) (u : TensorL2 0 2 g)
    (h : ∀ i, v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2) u i) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ v = u := by
  apply (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 2)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ v) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  exact h i

private theorem heat_even_sobolev (k : ℕ) :
    ∀ {t : ℝ}, 0 < t → ∀ f : (tensorL2AlternatingProjection g 2).range,
      ∃ v : TensorHs g 0 2 ((2 * k : ℕ) : ℝ), ∀ i,
        v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2)
          (twoFormHeatSemigroup g o t f : TensorL2 0 2 g) i := by
  let hc := tensorResolventL2_isCompactOperator g 0 2
  induction k with
  | zero =>
    intro t ht f
    have hzero : ((2 * 0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hzero]
    refine ⟨(tensorHsZeroEquivL2 hc).symm (twoFormHeatSemigroup g o t f), ?_⟩
    exact tensorHsZeroEquivL2_symm_coeff hc _
  | succ k ih =>
    intro t ht f
    let B := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
      twoFormHeatSemigroup g o (t / 2) f -
      twoFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f
    let F := twoFormHeatSemigroup g o (t / 2) B
    let u : TensorL2 0 2 g := twoFormHeatSemigroup g o t f
    have huR : twoFormHeatSemigroup g o t f = twoFormCurvatureShiftedResolvent g F :=
      heat_resolvent_factorization g o ht f
    obtain ⟨v, hv⟩ := ih ht f
    obtain ⟨w, hw⟩ := ih (half_pos ht) B
    have hvL : tensorHsToL2 hc (by positivity) v = u :=
      heat_realization_of_coeff g (by positivity) v u hv
    have hwL : tensorHsToL2 hc (by positivity) w = (F : TensorL2 0 2 g) :=
      heat_realization_of_coeff g (by positivity) w F hw
    let z : TensorHs g 0 2 ((2 * k : ℕ) : ℝ) :=
      w - tensorHsTwoFormCurvaturePotential g (2 * k) v -
        ‖alternatingL2TwoFormCurvaturePotential g‖ • v
    have hVL := congrArg (fun L => L v) (tensorHsTwoFormCurvaturePotential_toL2 g (2 * k))
    simp only [ContinuousLinearMap.comp_apply] at hVL
    have hzL : tensorHsToL2 hc (by positivity) z =
        (F : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u -
          ‖alternatingL2TwoFormCurvaturePotential g‖ • u := by
      simp only [z, map_sub, map_smul]
      rw [hVL, hvL, hwL]
    have hR : u = tensorResolventL2 g 0 2
        ((F : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u -
          ‖alternatingL2TwoFormCurvaturePotential g‖ • u) := by
      have h := congrArg (TensorH1ComplToTensorL2 g 0 2)
        (twoFormCurvatureShiftedSolution_eq_tensorResolvent g F)
      change (twoFormCurvatureShiftedResolvent g F : TensorL2 0 2 g) =
        tensorResolventL2 g 0 2 ((F : TensorL2 0 2 g) -
          tensorL2TwoFormCurvaturePotential g (twoFormCurvatureShiftedResolvent g F) -
          ‖alternatingL2TwoFormCurvaturePotential g‖ •
            (twoFormCurvatureShiftedResolvent g F : TensorL2 0 2 g)) at h
      rw [← huR] at h
      exact h
    have horder : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [horder]
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    have hLift := tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 2
      (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)) z
    rw [hzL, ← hR] at hLift
    intro i
    have hcoeff := congrArg (fun T => tensorL2Coeff hc T i) hLift
    rw [tensorHsToL2_tensorL2Coeff] at hcoeff
    exact hcoeff

private theorem heat_smooth_tensor {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ T : SmoothCcTensor g 0 2,
      (T : TensorL2 0 2 g) = (twoFormHeatSemigroup g o t f : TensorL2 0 2 g) := by
  apply spectralSmoothRealizesAsSmooth_holds g
  intro σ hσ
  obtain ⟨k, hk⟩ := exists_nat_gt σ
  obtain ⟨v, hv⟩ := heat_even_sobolev g o k ht f
  have hσk : σ ≤ ((2 * k : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨tensorHsInclusion hσk v, heat_realization_of_coeff g hσ _ _ ?_⟩
  intro i
  exact hv i

omit [NeZero (Module.finrank ℝ E)] in
/-- At every positive time, heat flow of an arbitrary alternating L² input has
an actual smooth two-form representative with exactly the same L² value. -/
theorem exists_smooth_twoFormHeatSemigroup {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α =
      twoFormHeatSemigroup g o t f := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨T, hT⟩ := heat_smooth_tensor g o ht f
  refine ⟨smoothTensorAlternatingForm g T, Subtype.ext ?_⟩
  rw [smoothFormToAlternatingL2_coe, smoothFormToTensor_smoothTensorAlternatingForm,
    ← tensorL2AlternatingProjection_coe, hT]
  obtain ⟨v, hv⟩ := (twoFormHeatSemigroup g o t f).property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g 2 v

omit [NeZero (Module.finrank ℝ E)] in
/-- The positive-time heat operator with values in actual smooth two-forms. -/
def smoothTwoFormHeatSemigroup (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] DifferentialForm I M 2 :=
  (LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 2)
    (smoothFormToAlternatingL2_injective g 2)).symm.toLinearMap.comp
      ((twoFormHeatSemigroup g o t).toLinearMap.codRestrict
        (smoothFormToAlternatingL2 g 2).range (exists_smooth_twoFormHeatSemigroup g o ht))

omit [NeZero (Module.finrank ℝ E)] in
/-- The smooth heat operator realizes exactly the original completed heat flow. -/
theorem smoothTwoFormHeatSemigroup_toL2 (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothFormToAlternatingL2 g 2 (smoothTwoFormHeatSemigroup g o t ht f) =
      twoFormHeatSemigroup g o t f := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 2)
      (smoothFormToAlternatingL2_injective g 2)).apply_symm_apply
        ⟨twoFormHeatSemigroup g o t f, exists_smooth_twoFormHeatSemigroup g o ht f⟩)

omit [NeZero (Module.finrank ℝ E)] in
/-- The smooth realization is compatible with the original heat semigroup law. -/
theorem smoothTwoFormHeatSemigroup_apply_add (t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup g o (t + s) (by linarith) f =
      smoothTwoFormHeatSemigroup g o t ht (twoFormHeatSemigroup g o s f) := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL2, smoothTwoFormHeatSemigroup_toL2]
  exact congrArg (fun L => L f) ((twoFormHeatSemigroup g o).apply_add t s ht.le hs)

end IndexTheory.Analysis
