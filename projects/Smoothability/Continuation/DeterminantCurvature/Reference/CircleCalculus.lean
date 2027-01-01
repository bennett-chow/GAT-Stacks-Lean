import Continuation.SpinCCompatibility.Donor.MvfderivCLM
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Selected original donor slice. Fixed provenance and serial order: provenance.json.
No compiler acceptance is claimed by this extraction. -/

namespace IndexTheory.Index.Spin4.DeterminantConnection4.Helpers

noncomputable section
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mvfderiv_clm_comp_apply
    {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : W →L[ℝ] Q) {f : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := L)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

theorem mvfderiv_complex_mul_apply
    {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (X : TangentSpace I x) :
    mvfderiv I (fun y => f y * g y) x X =
      f x * mvfderiv I g x X + mvfderiv I f x X * g x := by
  let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hLf : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℂ) (fun y => L (f y)) x :=
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hf
  have h := congrArg (fun D => D X) (hLf.mvfderiv_clm_apply hg)
  change mvfderiv I (fun y => f y * g y) x X =
    f x * mvfderiv I g x X + mvfderiv I (fun y => L (f y)) x X (g x) at h
  rw [mvfderiv_clm_comp_apply L hf X] at h
  exact h

theorem circle_star_eq_inv (z : Circle) : star (z : ℂ) = (z : ℂ)⁻¹ := by
  exact z.coe_inv_eq_conj.symm

def circleLogDerivative (f : M → Circle) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  (f x : ℂ)⁻¹ • mvfderiv I (fun y => (f y : ℂ)) x

theorem circleLogDerivative_imaginary
    {f : M → Circle} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x)
    (X : TangentSpace I x) :
    star (circleLogDerivative (I := I) f x X) = -circleLogDerivative (I := I) f x X := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hstar : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => star (f y : ℂ)) x :=
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hf
  have hderiv : mvfderiv I (fun y => star (f y : ℂ)) x X =
      star (mvfderiv I (fun y => (f y : ℂ)) x X) :=
    mvfderiv_clm_comp_apply L hf X
  have hprod : (fun y => (f y : ℂ) * star (f y : ℂ)) = (fun _ : M => (1 : ℂ)) := by
    funext y
    simp only [circle_star_eq_inv, mul_inv_cancel₀ (Circle.coe_ne_zero (f y))]
  have h := mvfderiv_complex_mul_apply hf hstar X
  rw [hprod, mvfderiv_const, zero_apply, hderiv] at h
  have hinv : star ((f x : ℂ)⁻¹) = (f x : ℂ) := by
    rw [← circle_star_eq_inv, star_star]
  change star ((f x : ℂ)⁻¹ * mvfderiv I (fun y => (f y : ℂ)) x X) =
    -((f x : ℂ)⁻¹ * mvfderiv I (fun y => (f y : ℂ)) x X)
  rw [star_mul, hinv]
  apply eq_neg_of_add_eq_zero_left
  simpa only [circle_star_eq_inv, mul_comm] using h.symm

theorem circleLogDerivative_mul
    {f g : M → Circle} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (g y : ℂ)) x) :
    circleLogDerivative (I := I) (fun y => f y * g y) x =
      circleLogDerivative (I := I) f x + circleLogDerivative (I := I) g x := by
  ext X
  change ((f x : ℂ) * (g x : ℂ))⁻¹ *
      mvfderiv I (fun y => (f y : ℂ) * (g y : ℂ)) x X =
    (f x : ℂ)⁻¹ * mvfderiv I (fun y => (f y : ℂ)) x X +
      (g x : ℂ)⁻¹ * mvfderiv I (fun y => (g y : ℂ)) x X
  rw [mvfderiv_complex_mul_apply hf hg X]
  field_simp
  ring

end
end IndexTheory.Index.Spin4.DeterminantConnection4.Helpers
