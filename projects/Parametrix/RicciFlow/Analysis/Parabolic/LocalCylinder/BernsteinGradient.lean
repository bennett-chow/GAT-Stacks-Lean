/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.CutoffEnergy
import RicciFlow.Analysis.Parabolic.LocalCylinder.BernsteinComparison

/-! # Actual local coordinate Bernstein gradient estimate

The numerical constant is chosen before the cylinder, coefficients and solution.
All differential-energy inputs are discharged from the actual scalar equation.
The conclusion includes the available top time and signed solutions.
-/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus

/-- An explicit uniform gradient constant for the coordinate Bernstein estimate. -/
def bernsteinGradientConstant (n : ℕ) (ell K : ℝ) : ℝ :=
  2 * Real.sqrt (bernsteinComparisonCoefficient ell (bernsteinEnergyCoefficient n ell K)
    (bernsteinCutoffCoefficient n ell K))

/-- The explicit numerical gradient constant is at least one. -/
theorem bernsteinGradientConstant_ge_one (n : ℕ) {ell K : ℝ}
    (hell : 0 < ell) (hK : 0 ≤ K) : 1 ≤ bernsteinGradientConstant n ell K := by
  have hC : 0 ≤ bernsteinEnergyCoefficient n ell K := by
    unfold bernsteinEnergyCoefficient; positivity
  have hB : 0 ≤ bernsteinCutoffCoefficient n ell K := by
    unfold bernsteinCutoffCoefficient; positivity
  have hβ : 1 ≤ bernsteinSquareWeight ell (bernsteinEnergyCoefficient n ell K)
      (bernsteinCutoffCoefficient n ell K) := by
    unfold bernsteinSquareWeight
    exact le_add_of_nonneg_right (by positivity)
  have hH : 1 ≤ bernsteinComparisonCoefficient ell (bernsteinEnergyCoefficient n ell K)
      (bernsteinCutoffCoefficient n ell K) := by
    unfold bernsteinComparisonCoefficient
    nlinarith [mul_nonneg hC (show 0 ≤ 1 + bernsteinSquareWeight ell
      (bernsteinEnergyCoefficient n ell K) (bernsteinCutoffCoefficient n ell K) by linarith)]
  have hs := Real.sqrt_le_sqrt hH
  rw [Real.sqrt_one] at hs
  unfold bernsteinGradientConstant
  linarith

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [Fintype ι]

/-- The actual local gradient bound on the inner half-cylinder. The constant
is the explicit function of dimension, ellipticity and coefficient bound above.
The PDE is required only on the spatial interior; smoothness up to the closed
slab is on an open spatial neighborhood of the comparison ball. -/
theorem coordinate_bernstein_gradient_bound
    {a b r ell K M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hab : b - a = r ^ 2)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ r ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (potential : ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hAdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ i j,
      DifferentiableAt ℝ (fun y => A t y i j) x)
    (hBdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, DifferentiableAt ℝ (drift t) x)
    (hcdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, DifferentiableAt ℝ (potential t) x)
    (hAsymm : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ i j, |A t x i j| ≤ K)
    (hB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ‖drift t x‖ ≤ K)
    (hDA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ i j,
      ‖fderiv ℝ (fun y => A t y i j) x‖ ≤ K)
    (hDB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ‖fderiv ℝ (drift t) x‖ ≤ K)
    (hDc : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ‖fderiv ℝ (potential t) x‖ ≤ K)
    (hc : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, potential t x ≤ K)
    (heq : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r,
      cylinderOperator a b e A drift u t x = potential t x * u t x)
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ r, |u t x| ≤ M) :
    ∀ t ∈ Icc (b - (r / 2) ^ 2) b, ∀ x ∈ closedBall x₀ (r / 2),
      r * ‖fderiv ℝ (u t) x‖ ≤ bernsteinGradientConstant (Fintype.card ι) ell K * M := by
  have hab' : a < b := by nlinarith [sq_pos_of_pos hr]
  let C := bernsteinEnergyCoefficient (Fintype.card ι) ell K
  let B := bernsteinCutoffCoefficient (Fintype.card ι) ell K
  let β := bernsteinSquareWeight ell C B
  let H := bernsteinComparisonCoefficient ell C B
  let χ := quadraticBallCutoff x₀ r
  have hC : 0 ≤ C := by dsimp [C, bernsteinEnergyCoefficient]; positivity
  have hB0 : 0 ≤ B := by dsimp [B, bernsteinCutoffCoefficient]; positivity
  have hβ : 0 ≤ β := by dsimp [β, bernsteinSquareWeight]; positivity
  have hH : 0 ≤ H := by dsimp [H, bernsteinComparisonCoefficient]; positivity
  obtain ⟨hχ, hχbounds, hχsphere, hχhalf, hχH⟩ := quadraticBallCutoff_bounds x₀ hr
  have hu' : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ ball x₀ r) :=
    hu.mono (prod_mono Subset.rfl (ball_subset_closedBall.trans hball))
  have hpos (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ r)
      (z : ι → ℝ) : 0 ≤ ∑ i, ∑ j, A t x i j * z i * z j :=
    le_trans (mul_nonneg hell.le (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
      (helliptic t ht x hx z)
  have hPSD (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior (closedBall x₀ r)) :
      (A t x).PosSemidef := by
    rw [interior_closedBall x₀ hr.ne'] at hx
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hAsymm t ⟨ht.1.le, ht.2⟩ x hx)
    intro z
    simpa only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc,
      mul_left_comm] using hpos t ⟨ht.1.le, ht.2⟩ x hx z
  have henergies (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ r) :=
    bernstein_pointwise_energy_inequalities hab' isOpen_ball e A drift potential u hu' ht hx
      hell hK (hAdiff t ht x hx) (hBdiff t ht x hx) (hcdiff t ht x hx)
      (helliptic t ht x hx) (hDA t ht x hx) (hDB t ht x hx) (hDc t ht x hx)
      (hc t ht x hx) (heq t ht)
  have hcutoff (t : ℝ) (ht : t ∈ Ioc a b)
      (x : E) (hx : x ∈ interior (closedBall x₀ r)) :
      cylinderOperator a b e A drift (fun s y => χ y ^ 2 * ‖fderiv ℝ (u s) y‖ ^ 2) t x ≤
        (C + B / r ^ 2) * ‖fderiv ℝ (u t) x‖ ^ 2 + C * u t x ^ 2 := by
    rw [interior_closedBall x₀ hr.ne'] at hx
    have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hxS := ball_subset_closedBall hx
    have hxs := hball hxS
    have hs : ContDiffAt ℝ 3 (u t) x :=
      ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y hy => ⟨htc, hy⟩)).contDiffAt (hU.mem_nhds hxs)).of_le (by simp)
    have hw := contDiffOn_gradient_energy (uniqueDiffOn_Icc hab') hU e hu
    have hwt : DifferentiableWithinAt ℝ (fun s => ‖fderiv ℝ (u s) x‖ ^ 2) (Icc a b) t :=
      (hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s hs => ⟨hs, hxs⟩)).differentiableOn (by simp) t htc
    exact cylinderOperator_cutoff_gradient_le a b e A drift u χ t x hell hK hr hr1 hC
      (hχ.contDiffAt.of_le (by simp)) hs hwt (hA t htc x hx) (hpos t htc x hx)
      (hB t htc x hx) (hχbounds x hxS).1 (hχbounds x hxS).2.1
      (hχbounds x hxS).2.2 (hχH x) (henergies t htc x hx).2.2
  have hcomparison := bernstein_compact_energy_bound hr hr1 hab hell hC hB0 hM
    (isCompact_closedBall x₀ r) hU hball e A drift u χ hu hχ
    (fun x hx => ⟨(hχbounds x hx).1, (hχbounds x hx).2.1⟩)
    (fun x hx => hχsphere x (by rwa [frontier_closedBall x₀ hr.ne'] at hx))
    hbound hPSD
    (fun t ht x hx => (henergies t ⟨ht.1.le, ht.2⟩ x
      (by rwa [interior_closedBall x₀ hr.ne'] at hx)).2.1) hcutoff
  intro t ht x hx
  have htc : t ∈ Icc a b := ⟨by nlinarith [ht.1, sq_nonneg r], ht.2⟩
  have hxS : x ∈ closedBall x₀ r := closedBall_subset_closedBall (by linarith) hx
  have hs : r ^ 2 / 2 ≤ t - a := by nlinarith [ht.1, sq_nonneg r]
  have hχlower : (3 : ℝ) / 4 ≤ χ x := hχhalf x hx
  have hχ2 : (1 : ℝ) / 2 ≤ χ x ^ 2 := by nlinarith
  have hs0 : 0 ≤ t - a := sub_nonneg.mpr htc.1
  have hm := hcomparison t htc x hxS
  change (t - a) * (χ x ^ 2 * ‖fderiv ℝ (u t) x‖ ^ 2) +
    β * u t x ^ 2 ≤ H * M ^ 2 at hm
  have hcoeff : r ^ 2 ≤ 4 * (t - a) * χ x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hχ2 hs0
    nlinarith
  have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖fderiv ℝ (u t) x‖)
  have hβu := mul_nonneg hβ (sq_nonneg (u t x))
  have hsq : (r * ‖fderiv ℝ (u t) x‖) ^ 2 ≤ (2 * Real.sqrt H * M) ^ 2 := by
    have he : (2 * Real.sqrt H * M) ^ 2 = 4 * H * M ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hH]
      ring
    rw [he]
    nlinarith only [hm, hcoeff', hβu]
  change r * ‖fderiv ℝ (u t) x‖ ≤ 2 * Real.sqrt H * M
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq

/-- The exact terminal-time supremum form of the original local gradient contract.
The supremum is taken over the actual solution on the original closed cylinder. -/
theorem coordinate_bernstein_gradient_sup
    {a b r ell K : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hab : b - a = r ^ 2)
    (hell : 0 < ell) (hK : 0 ≤ K)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ r ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (potential : ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hAdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ i j,
      DifferentiableAt ℝ (fun y => A t y i j) x)
    (hBdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, DifferentiableAt ℝ (drift t) x)
    (hcdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, DifferentiableAt ℝ (potential t) x)
    (hAsymm : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ i j, |A t x i j| ≤ K)
    (hB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ‖drift t x‖ ≤ K)
    (hDA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ i j,
      ‖fderiv ℝ (fun y => A t y i j) x‖ ≤ K)
    (hDB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ‖fderiv ℝ (drift t) x‖ ≤ K)
    (hDc : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ‖fderiv ℝ (potential t) x‖ ≤ K)
    (hc : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, potential t x ≤ K)
    (heq : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r,
      cylinderOperator a b e A drift u t x = potential t x * u t x)
    : r * sSup ((fun x => ‖fderiv ℝ (u b) x‖) '' ball x₀ (r / 2)) ≤
      bernsteinGradientConstant (Fintype.card ι) ell K *
        sSup ((fun p : ℝ × E => |u p.1 p.2|) '' (Icc a b ×ˢ closedBall x₀ r)) := by
  let Q := Icc a b ×ˢ closedBall x₀ r
  let M := sSup ((fun p : ℝ × E => |u p.1 p.2|) '' Q)
  have hab' : a < b := by nlinarith [sq_pos_of_pos hr]
  have hcompact : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hcont : ContinuousOn (fun p : ℝ × E => |u p.1 p.2|) Q :=
    hu.continuousOn.abs.mono (prod_mono Subset.rfl hball)
  have hbounded := hcompact.bddAbove_image hcont
  have hbound (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ closedBall x₀ r) :
      |u t x| ≤ M := le_csSup hbounded ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have hM : 0 ≤ M := le_trans (abs_nonneg (u a x₀))
    (hbound a ⟨le_rfl, hab'.le⟩ x₀ (mem_closedBall_self hr.le))
  have hg := coordinate_bernstein_gradient_bound hr hr1 hab hell hK hM x₀ hU hball
    e A drift potential u hu hAdiff hBdiff hcdiff hAsymm helliptic hA hB hDA hDB hDc hc heq hbound
  have hne : ((fun x => ‖fderiv ℝ (u b) x‖) '' ball x₀ (r / 2)).Nonempty :=
    ⟨_, ⟨x₀, mem_ball_self (by positivity), rfl⟩⟩
  have hs : sSup ((fun x => ‖fderiv ℝ (u b) x‖) '' ball x₀ (r / 2)) ≤
      bernsteinGradientConstant (Fintype.card ι) ell K * M / r := by
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    apply (le_div_iff₀ hr).2
    have h := hg b ⟨by nlinarith [sq_nonneg (r / 2)], le_rfl⟩ x (ball_subset_closedBall hx)
    nlinarith only [h]
  have hm := mul_le_mul_of_nonneg_left hs hr.le
  have he : r * (bernsteinGradientConstant (Fintype.card ι) ell K * M / r) =
      bernsteinGradientConstant (Fintype.card ι) ell K * M := by field_simp
  exact hm.trans_eq he

end RicciFlow.Analysis.Parabolic.LocalCylinder
