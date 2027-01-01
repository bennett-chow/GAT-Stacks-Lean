/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Neck.Barycenter
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Derivative estimates for gluing the lifted inverse maps on overlapping neck charts. -/
noncomputable section
open Set Metric Filter Finset
open scoped Topology
namespace DifferentialGeometry.FourManifold
variable {ι X E : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise interpolation on an overlap with a partition of unity. A value discrepancy
is multiplied by the total gradient of the cutoffs. A derivative discrepancy is averaged. -/
theorem norm_fderiv_weighted_gluing_sub_le (w : ι → X → ℝ) (z : ι → X → E) (f : X → E)
    (x : X) (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hz : ∀ i, DifferentiableAt ℝ (z i) x)
    (hf : DifferentiableAt ℝ f x) (hn : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    {a b : ℝ} (hval : ∀ i, ‖z i x - f x‖ ≤ a)
    (hder : ∀ i, ‖fderiv ℝ (z i) x - fderiv ℝ f x‖ ≤ b) :
    ‖fderiv ℝ (fun y => ∑ i, w i y • z i y) x - fderiv ℝ f x‖ ≤
      b + (∑ i, ‖fderiv ℝ (w i) x‖) * a := by
  let G (y : X) := ∑ i, w i y • z i y
  let e (i : ι) (y : X) := z i y - f y
  have hg : DifferentiableAt ℝ G x := DifferentiableAt.fun_sum fun i _ => (hw i).smul (hz i)
  have he (i : ι) : DifferentiableAt ℝ (e i) x := (hz i).sub hf
  have heq : (fun y => G y - f y) =ᶠ[𝓝 x] fun y => ∑ i, w i y • e i y := by
    filter_upwards [hs] with y hy
    simp only [G,e,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hy,one_smul]
  have hDF := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sub hg hf, fderiv_fun_sum (u := Finset.univ)
    (A := fun i y => w i y • e i y) (fun i _ => (hw i).smul (he i))] at hDF
  change ‖fderiv ℝ G x - fderiv ℝ f x‖ ≤ _
  rw [hDF]
  apply (norm_sum_le _ _).trans
  have hterm (i : ι) : ‖fderiv ℝ (fun y => w i y • e i y) x‖ ≤
      w i x * b + ‖fderiv ℝ (w i) x‖ * a := by
    rw [fderiv_fun_smul (hw i) (he i)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn i),ContinuousLinearMap.norm_smulRight_apply]
    apply add_le_add (mul_le_mul_of_nonneg_left _ (hn i))
      (mul_le_mul_of_nonneg_left (hval i) (norm_nonneg _))
    simpa only [e,fderiv_fun_sub (hz i) hf] using hder i
  apply (Finset.sum_le_sum fun i _ => hterm i).trans_eq
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hs.self_of_nhds,one_mul]

end DifferentialGeometry.FourManifold
