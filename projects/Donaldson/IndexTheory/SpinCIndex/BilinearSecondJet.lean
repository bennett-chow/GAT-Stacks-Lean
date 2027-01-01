import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# First and second jets of bilinear fields at a common zero

These local calculus statements support the actual radial spinor transport
calculation. They retain both orders of a possibly nonsymmetric bilinear pair;
no commutativity or cyclic trace identity is assumed.
-/

noncomputable section
open Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- At a common zero of two twice differentiable fields, a bilinear pairing
has only mixed first jets in its Hessian. No symmetry is needed. -/
theorem fderiv_fderiv_bilinear_of_zero (B : F →L[ℝ] G →L[ℝ] H)
    {a : E → F} {b : E → G} {x : E} (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x)
    (ha0 : a x = 0) (hb0 : b x = 0) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => B (a y) (b y))) x X Y =
      B (fderiv ℝ a x X) (fderiv ℝ b x Y) +
        B (fderiv ℝ a x Y) (fderiv ℝ b x X) := by
  have heq : fderiv ℝ (fun y => B (a y) (b y)) =ᶠ[𝓝 x]
      fun y => B.precompR E (a y) (fderiv ℝ b y) +
        B.precompL E (fderiv ℝ a y) (b y) := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hya hyb
    exact B.fderiv_of_bilinear (hya.differentiableAt (by norm_num))
      (hyb.differentiableAt (by norm_num))
  have had := ha.differentiableAt (by norm_num)
  have hbd := hb.differentiableAt (by norm_num)
  have hDbd := (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hDad := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [heq.fderiv_eq]
  have hh := ((B.precompR E).hasFDerivAt_of_bilinear had.hasFDerivAt hDbd.hasFDerivAt).add
    ((B.precompL E).hasFDerivAt_of_bilinear hDad.hasFDerivAt hbd.hasFDerivAt)
  have hh' := hh.fderiv
  change fderiv ℝ (fun y => B.precompR E (a y) (fderiv ℝ b y) +
    B.precompL E (fderiv ℝ a y) (b y)) x = _ at hh'
  rw [hh']
  simp [ha0, hb0, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply]

/-- A bilinear pairing of two vanishing differentiable fields has zero first jet. -/
theorem fderiv_bilinear_of_zero (B : F →L[ℝ] G →L[ℝ] H)
    {a : E → F} {b : E → G} {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (ha0 : a x = 0) (hb0 : b x = 0) :
    fderiv ℝ (fun y => B (a y) (b y)) x = 0 := by
  rw [B.fderiv_of_bilinear ha hb]
  simp [ha0, hb0]

/-- Variable scalar weights contribute only their value at a zero first jet. -/
theorem fderiv_fderiv_mul_of_zero_first_jet
    {w f : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x) (hf : ContDiffAt ℝ 2 f x)
    (hf0 : f x = 0) (hDf0 : fderiv ℝ f x = 0) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => w y * f y)) x X Y =
      w x * fderiv ℝ (fderiv ℝ f) x X Y := by
  have heq : fderiv ℝ (fun y => w y * f y) =ᶠ[𝓝 x]
      fun y => w y • fderiv ℝ f y + f y • fderiv ℝ w y := by
    filter_upwards [hw.eventually (by norm_num), hf.eventually (by norm_num)] with y hyw hyf
    exact fderiv_fun_mul (hyw.differentiableAt (by norm_num)) (hyf.differentiableAt (by norm_num))
  have hwd := hw.differentiableAt (by norm_num)
  have hfd := hf.differentiableAt (by norm_num)
  have hDw := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [heq.fderiv_eq]
  have hh := (hwd.hasFDerivAt.smul hDf.hasFDerivAt).add (hfd.hasFDerivAt.smul hDw.hasFDerivAt)
  have hh' := hh.fderiv
  change fderiv ℝ (fun y => w y • fderiv ℝ f y + f y • fderiv ℝ w y) x = _ at hh'
  rw [hh']
  simp [hf0, hDf0]

/-- The Hessian of a variable scalar weight times a vanishing bilinear pair
uses no derivatives of the weight. This applies to inverse metric coefficients. -/
theorem fderiv_fderiv_weighted_bilinear_of_zero (B : F →L[ℝ] G →L[ℝ] ℝ)
    {a : E → F} {b : E → G} {w : E → ℝ} {x : E}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (hw : ContDiffAt ℝ 2 w x)
    (ha0 : a x = 0) (hb0 : b x = 0) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => w y * B (a y) (b y))) x X Y =
      w x * (B (fderiv ℝ a x X) (fderiv ℝ b x Y) +
        B (fderiv ℝ a x Y) (fderiv ℝ b x X)) := by
  have hf : ContDiffAt ℝ 2 (fun y => B (a y) (b y)) x :=
    B.isBoundedBilinearMap.contDiff.comp₂_contDiffAt ha hb
  rw [fderiv_fderiv_mul_of_zero_first_jet hw hf (by simp [ha0])
    (fderiv_bilinear_of_zero B (ha.differentiableAt (by norm_num))
      (hb.differentiableAt (by norm_num)) ha0 hb0),
    fderiv_fderiv_bilinear_of_zero B ha hb ha0 hb0]

end IndexTheory.SpinCIndex
