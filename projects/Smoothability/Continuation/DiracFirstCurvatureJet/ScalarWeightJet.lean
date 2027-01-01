import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Scalar weights preserve a second jet whose lower jets vanish. -/
noncomputable section
open Filter
open scoped Topology ContDiff
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplying a C2 germ with zero value and first derivative by a C2 scalar
weight multiplies its mixed second derivative only by the weight's value. -/
theorem ContDiffAt.smul_second_jet_of_zero_first_jet
    {q : V → ℝ} {u : V → F} {x : V}
    (hq : ContDiffAt ℝ 2 q x) (hu : ContDiffAt ℝ 2 u x)
    (hu0 : u x = 0) (hdu0 : fderiv ℝ u x = 0) :
    (q x • u x = 0) ∧ fderiv ℝ (fun y => q y • u y) x = 0 ∧ ∀ X Y : V,
      fderiv ℝ (fun y => fderiv ℝ (fun z => q z • u z) y X) x Y =
        q x • fderiv ℝ (fun y => fderiv ℝ u y X) x Y := by
  have hqd := hq.differentiableAt (by norm_num)
  have hud := hu.differentiableAt (by norm_num)
  refine ⟨by rw [hu0, smul_zero], ?_, ?_⟩
  · change fderiv ℝ (q • u) x = 0
    have h := (hqd.hasFDerivAt.smul hud.hasFDerivAt).fderiv
    simpa only [hu0, hdu0, ContinuousLinearMap.smulRight_zero, smul_zero, add_zero] using h
  · intro X Y
    let qX := fun y => fderiv ℝ q y X
    let uX := fun y => fderiv ℝ u y X
    have hqX : DifferentiableAt ℝ qX x :=
      ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const X)
    have huX : DifferentiableAt ℝ uX x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const X)
    have heq : (fun y => fderiv ℝ (fun z => q z • u z) y X) =ᶠ[𝓝 x]
        fun y => q y • uX y + qX y • u y := by
      filter_upwards [(hq.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num),
        (hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)] with y hqy huy
      exact congrArg (fun L : V →L[ℝ] F => L X)
        (((hqy.differentiableAt (by norm_num)).hasFDerivAt.smul
          (huy.differentiableAt (by norm_num)).hasFDerivAt).fderiv)
    have hd := ((hqd.hasFDerivAt.smul huX.hasFDerivAt).add
      (hqX.hasFDerivAt.smul hud.hasFDerivAt)).fderiv
    refine (congrArg (fun L : V →L[ℝ] F => L Y) heq.fderiv_eq).trans
      ((congrArg (fun L : V →L[ℝ] F => L Y) hd).trans ?_)
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      uX, hdu0, zero_apply, hu0, smul_zero, add_zero]
