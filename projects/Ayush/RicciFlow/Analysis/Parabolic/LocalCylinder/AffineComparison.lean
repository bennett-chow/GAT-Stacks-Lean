/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple

/-! # Actual affine-source comparison on compact coordinate cylinders -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- An actual constant source bound and affine parabolic-boundary bound imply
the same affine bound throughout the compact cylinder, including its top time. -/
theorem compact_cylinder_affine_upper_bound
    {a b : ℝ} {K : Set E} (hK : IsCompact K)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (F : ℝ → E → ℝ) (M Q : ℝ)
    (hF : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc a b ×ˢ K))
    (hbottom : ∀ x ∈ K, F a x ≤ M)
    (hlateral : ∀ t ∈ Icc a b, ∀ x ∈ frontier K, F t x ≤ M + Q * (t - a))
    (htime : ∀ t ∈ Ioc a b, ∀ x ∈ interior K,
      DifferentiableWithinAt ℝ (fun s => F s x) (Icc a b) t)
    (hspace : ∀ t ∈ Ioc a b, ∀ x ∈ interior K, ContDiffAt ℝ 2 (F t) x)
    (hA : ∀ t ∈ Ioc a b, ∀ x ∈ interior K, (A t x).PosSemidef)
    (hsource : ∀ t ∈ Ioc a b, ∀ x ∈ interior K,
      cylinderOperator a b e A drift F t x ≤ Q) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, F t x ≤ M + Q * (t - a) := by
  let G : ℝ → E → ℝ := fun s y => F s y - (M + Q * (s - a))
  have hG : ContinuousOn (fun p : ℝ × E => G p.1 p.2) (Icc a b ×ˢ K) :=
    hF.sub (continuous_const.add
      (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn
  have hGt (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior K) :
      DifferentiableWithinAt ℝ (fun s => G s x) (Icc a b) t :=
    (htime t ht x hx).sub
      (differentiableWithinAt_const M |>.fun_add
        ((differentiableWithinAt_id.sub_const a).const_mul Q))
  have hGs (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior K) :
      ContDiffAt ℝ 2 (G t) x := (hspace t ht x hx).sub contDiffAt_const
  have hGop (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior K) :
      cylinderOperator a b e A drift G t x ≤ 0 := by
    have huq := (uniqueDiffOn_Icc (ht.1.trans_le ht.2)) t ⟨ht.1.le, ht.2⟩
    have hlinear : HasDerivWithinAt (fun s : ℝ => M + Q * (s - a)) Q (Icc a b) t := by
      simpa using ((((hasDerivAt_id t).sub_const a).const_mul Q).const_add M).hasDerivWithinAt
    have heq : cylinderOperator a b e A drift G t x =
        cylinderOperator a b e A drift F t x - Q := by
      have hspatial : fderiv ℝ (fun y => F t y - (M + Q * (t - a))) =
          fderiv ℝ (F t) := by
        funext y
        exact fderiv_sub_const _
      unfold cylinderOperator G
      rw [derivWithin_fun_sub (htime t ht x hx) hlinear.differentiableWithinAt,
        hlinear.derivWithin huq]
      rw [hspatial]
      ring
    rw [heq]
    exact sub_nonpos.mpr (hsource t ht x hx)
  have hmax := compact_cylinder_maximum_principle hK e A drift G hG
    (fun x hx => by simpa only [G, sub_self, mul_zero, add_zero, sub_nonpos] using hbottom x hx)
    (fun t ht x hx => sub_nonpos.mpr (hlateral t ht x hx)) hGt hGs hA hGop
  intro t ht x hx
  exact sub_nonpos.mp (hmax t ht x hx)

end RicciFlow.Analysis.Parabolic.LocalCylinder
