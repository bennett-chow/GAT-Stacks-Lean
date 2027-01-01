/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.AffineComparison
import RicciFlow.Analysis.Parabolic.LocalCylinder.GradientEnergyRegularity
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorLinear

/-! # Time-weighted Bernstein comparison on the original closed cylinder -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder

/-- A numerical weight that absorbs the gradient-energy source. -/
def bernsteinSquareWeight (ell C B : ℝ) : ℝ := 1 + (1 + C + B) / ell

/-- The resulting numerical squared-energy upper bound. -/
def bernsteinComparisonCoefficient (ell C B : ℝ) : ℝ :=
  bernsteinSquareWeight ell C B + C * (1 + bernsteinSquareWeight ell C B)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The actual elapsed-time cutoff expression obeys a uniform bound on the
whole original closed cylinder. The two differential-energy hypotheses are
explicit intermediate inputs, to be discharged from the actual scalar PDE. -/
theorem bernstein_compact_energy_bound
    {a b r ell C B M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hab : b - a = r ^ 2)
    (hell : 0 < ell) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (u : ℝ → E → ℝ) (χ : E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hχ : ContDiff ℝ ∞ χ)
    (hχrange : ∀ x ∈ S, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχboundary : ∀ x ∈ frontier S, χ x = 0)
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ S, |u t x| ≤ M)
    (hA : ∀ t ∈ Ioc a b, ∀ x ∈ interior S, (A t x).PosSemidef)
    (hsquare : ∀ t ∈ Ioc a b, ∀ x ∈ interior S,
      cylinderOperator a b e A drift (fun s y => u s y ^ 2) t x ≤
        -2 * ell * ‖fderiv ℝ (u t) x‖ ^ 2 + C * u t x ^ 2)
    (hcutoff : ∀ t ∈ Ioc a b, ∀ x ∈ interior S,
      cylinderOperator a b e A drift (fun s y => χ y ^ 2 * ‖fderiv ℝ (u s) y‖ ^ 2) t x ≤
        (C + B / r ^ 2) * ‖fderiv ℝ (u t) x‖ ^ 2 + C * u t x ^ 2) :
    ∀ t ∈ Icc a b, ∀ x ∈ S,
      (t - a) * (χ x ^ 2 * ‖fderiv ℝ (u t) x‖ ^ 2) +
        bernsteinSquareWeight ell C B * u t x ^ 2 ≤
          bernsteinComparisonCoefficient ell C B * M ^ 2 := by
  have hab' : a < b := by nlinarith [sq_pos_of_pos hr]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr2le : r ^ 2 ≤ 1 := by nlinarith
  let β := bernsteinSquareWeight ell C B
  let Q := C * (1 + β) * M ^ 2
  let w : ℝ → E → ℝ := fun s y => ‖fderiv ℝ (u s) y‖ ^ 2
  let v : ℝ → E → ℝ := fun s y => χ y ^ 2 * w s y
  let F : ℝ → E → ℝ := fun s y => (s - a) * v s y + β * u s y ^ 2
  have hβ : 1 ≤ β := by
    dsimp [β, bernsteinSquareWeight]
    exact le_add_of_nonneg_right (by positivity)
  have hβ0 : 0 ≤ β := le_trans (by norm_num) hβ
  have hQ : 0 ≤ Q := by positivity
  have hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Icc a b ×ˢ U) :=
    contDiffOn_gradient_energy (uniqueDiffOn_Icc hab') hU e hu
  have hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc a b ×ˢ U) :=
    ((hχ.comp contDiff_snd).contDiffOn.pow 2).mul hw
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc a b ×ˢ U) :=
    ((contDiff_fst.sub contDiff_const).contDiffOn.mul hv).add
      (contDiffOn_const.mul (hu.pow 2))
  have htime {f : ℝ → E → ℝ}
      (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ U))
      (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ U) :
      DifferentiableWithinAt ℝ (fun s => f s x) (Icc a b) t :=
    (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hx⟩)).differentiableOn (by simp) t ht
  have hspace {f : ℝ → E → ℝ}
      (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ U))
      (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ U) :
      ContDiffAt ℝ 2 (f t) x :=
    ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hub (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ S) : u t x ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).2 (hbound t ht x hx)
  have hsource (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior S) :
      cylinderOperator a b e A drift F t x ≤ Q := by
    have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hxS := interior_subset hx
    have hxU := hSU hxS
    have hs0 : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
    have hs1 : t - a ≤ 1 := by linarith [ht.2]
    have hsr : t - a ≤ r ^ 2 := by linarith [ht.2]
    have hχ2 : χ x ^ 2 ≤ 1 := by
      obtain ⟨h₀, h₁⟩ := hχrange x hxS
      nlinarith
    have hvt := htime hv t htc x hxU
    have hvs := hspace hv t htc x hxU
    have hus := hspace (f := fun s y => u s y ^ 2) (hu.pow 2) t htc x hxU
    have hut := htime (f := fun s y => u s y ^ 2) (hu.pow 2) t htc x hxU
    have helapsed : HasDerivWithinAt (fun s : ℝ => s - a) 1 (Icc a b) t :=
      ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
    have hid : cylinderOperator a b e A drift F t x =
        (t - a) * cylinderOperator a b e A drift v t x + v t x +
          β * cylinderOperator a b e A drift (fun s y => u s y ^ 2) t x := by
      unfold F
      rw [cylinderOperator_add a b e A drift
        (fun s y => (s - a) * v s y) (fun s y => β * u s y ^ 2) t x
        (helapsed.differentiableWithinAt.fun_mul hvt)
        (differentiableWithinAt_const β |>.fun_mul hut)
        (contDiffAt_const.mul hvs) (contDiffAt_const.mul hus)]
      rw [cylinderOperator_time_mul a b e A drift (fun s => s - a) v t x
        helapsed.differentiableWithinAt hvt hvs,
        helapsed.derivWithin ((uniqueDiffOn_Icc hab') t htc)]
      rw [cylinderOperator_time_mul a b e A drift (fun _ => β)
        (fun s y => u s y ^ 2) t x (differentiableWithinAt_const _) hut hus]
      simp
    have h₁ := mul_le_mul_of_nonneg_left (hcutoff t ht x hx) hs0
    have h₂ := mul_le_mul_of_nonneg_left (hsquare t ht x hx) hβ0
    have hw0 : 0 ≤ w t x := sq_nonneg _
    have hvle : v t x ≤ w t x := by
      exact mul_le_mul_of_nonneg_right hχ2 hw0 |>.trans_eq (one_mul _)
    have hcoeff : (t - a) * (C + B / r ^ 2) ≤ C + B := by
      have h₃ := mul_le_mul_of_nonneg_right hs1 hC
      have h₄ := mul_le_mul_of_nonneg_right hsr (div_nonneg hB hr2.le)
      have he : r ^ 2 * (B / r ^ 2) = B := by field_simp
      nlinarith
    have hcoeff' := mul_le_mul_of_nonneg_right hcoeff hw0
    have htimeC := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hC (sq_nonneg (u t x)))
    have habsorb : 1 + C + B ≤ 2 * ell * β := by
      dsimp [β, bernsteinSquareWeight]
      field_simp
      nlinarith
    have habsorb' := mul_le_mul_of_nonneg_right habsorb hw0
    have hbound' := mul_le_mul_of_nonneg_left (hub t htc x hxS)
      (show 0 ≤ C * (1 + β) by positivity)
    rw [hid]
    dsimp only [v, w] at hvle hw0 hcoeff' habsorb' ⊢
    dsimp only [Q]
    nlinarith only [h₁, h₂, hvle, hcoeff', htimeC, habsorb', hbound']
  have hmax := compact_cylinder_affine_upper_bound hS e A drift F (β * M ^ 2) Q
    (hF.continuousOn.mono (prod_mono Subset.rfl hSU))
    (fun x hx => by
      have h := mul_le_mul_of_nonneg_left (hub a ⟨le_rfl, hab'.le⟩ x hx) hβ0
      simpa [F] using h)
    (fun t ht x hx => by
      have hxS := hS.isClosed.frontier_subset hx
      have h := mul_le_mul_of_nonneg_left (hub t ht x hxS) hβ0
      have hq := mul_nonneg hQ (sub_nonneg.mpr ht.1)
      dsimp [F, v]
      rw [hχboundary x hx]
      nlinarith)
    (fun t ht x hx => htime hF t ⟨ht.1.le, ht.2⟩ x (hSU (interior_subset hx)))
    (fun t ht x hx => hspace hF t ⟨ht.1.le, ht.2⟩ x (hSU (interior_subset hx))) hA hsource
  intro t ht x hx
  have hm := hmax t ht x hx
  have hs1 : t - a ≤ 1 := by linarith [ht.2]
  have hq := mul_le_mul_of_nonneg_left hs1 hQ
  change F t x ≤ _
  dsimp only [bernsteinComparisonCoefficient]
  change F t x ≤ (β + C * (1 + β)) * M ^ 2
  dsimp only [Q] at hm hq
  nlinarith only [hm, hq]

end RicciFlow.Analysis.Parabolic.LocalCylinder
