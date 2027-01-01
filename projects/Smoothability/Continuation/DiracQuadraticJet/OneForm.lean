import Continuation.DiracQuadraticJet.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The quadratic jet of a scalar-weighted one-form evaluated on a varying field. -/
noncomputable section
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {V W E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a zero of a one-form, scalar weights and varying directions contribute only
through their values to its quadratic second jet. Both lower jets vanish. -/
theorem weighted_oneForm_quadratic_jet (B : E →L[ℝ] E →L[ℝ] F)
    {A : V → W →L[ℝ] E} {Z : V → W} {p : V → ℝ} {x : V}
    (hA : ContDiffAt ℝ 2 A x) (hZ : ContDiffAt ℝ 2 Z x)
    (hp : ContDiffAt ℝ 2 p x) (hzero : A x = 0) :
    let φ := fun y => p y • B (A y (Z y)) (A y (Z y))
    φ x = 0 ∧ fderiv ℝ φ x = 0 ∧ ∀ X Y : V,
      fderiv ℝ (fun y => fderiv ℝ φ y X) x Y =
        p x • (B (fderiv ℝ A x X (Z x)) (fderiv ℝ A x Y (Z x)) +
          B (fderiv ℝ A x Y (Z x)) (fderiv ℝ A x X (Z x))) := by
  dsimp only
  let u := fun y => A y (Z y)
  let v := fun y => p y • u y
  have hu : ContDiffAt ℝ 2 u x := hA.clm_apply hZ
  have hv : ContDiffAt ℝ 2 v x := hp.smul hu
  have hu0 : u x = 0 := by simp only [u, hzero, zero_apply]
  have hv0 : v x = 0 := by simp only [v, hu0, smul_zero]
  have hfun : (fun y => p y • B (A y (Z y)) (A y (Z y))) =
      fun y => B (v y) (u y) := by
    funext y
    simp only [v, u, map_smul, smul_apply]
  have hdu (X : V) : fderiv ℝ u x X = fderiv ℝ A x X (Z x) := by
    have h := ((hA.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (hZ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hx := congrArg (fun T : V →L[ℝ] E => T X) h
    simpa only [hzero, zero_comp, zero_add, flip_apply] using hx
  have hdv (X : V) : fderiv ℝ v x X = p x • fderiv ℝ u x X := by
    have h := ((hp.differentiableAt (by norm_num)).hasFDerivAt.smul
      (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hx := congrArg (fun T : V →L[ℝ] E => T X) h
    change fderiv ℝ (p • u) x X = _
    simpa only [hu0, smulRight_zero, add_zero, smul_apply] using hx
  rw [hfun]
  refine ⟨?_, ?_, ?_⟩
  · change p x • B (u x) (u x) = 0
    rw [hu0, map_zero, smul_zero]
  · have h := ((B.hasFDerivAt.comp x
        (hv.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
        (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    simpa only [Function.comp_def, hv0, hu0, map_zero, zero_comp, add_zero] using h
  · intro X Y
    simpa only [hdv, hdu, map_smul, smul_apply, ← smul_add] using
      B.fderiv_fderiv_bilinear_at_zero hv hu hv0 hu0 X Y

end ContinuousLinearMap
