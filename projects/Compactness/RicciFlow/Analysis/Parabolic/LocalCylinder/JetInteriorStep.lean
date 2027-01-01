/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetSourceEnergy
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetCutoff
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetComparison

/-! # One-order interior gain for actual scalar parabolic jets -/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus

/-- The explicit coefficient in the actual k-th coercive energy inequality. -/
def jetCoerciveCoefficient (n k : ℕ) (ell K : ℝ) : ℝ :=
  2 * (1 + (1 + jetSourceSquareCoefficient n k K) / ell + ell)

/-- The explicit coefficient for one gain of actual spatial jet order. -/
def jetInteriorStepCoefficient (n k : ℕ) (ell K : ℝ) : ℝ :=
  4 * bernsteinComparisonCoefficient ell
    (max (jetCoerciveCoefficient n k ell K) (jetCoerciveCoefficient n (k + 1) ell K))
    (bernsteinCutoffCoefficient n ell K)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [Fintype ι]

/-- A bound on the sum of actual energies through k on the outer cylinder
implies an explicit next-order bound on the inner half-cylinder. All source
and differential-energy estimates are discharged from the original PDE. -/
theorem coordinate_jet_interior_step
    {a b r ell K M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hab : b - a = r ^ 2)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ r ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (k : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ t ∈ Icc a b, ∀ i j, ContDiffOn ℝ ∞ (fun y => A t y i j) (ball x₀ r))
    (hB : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (drift t) (ball x₀ r))
    (hc : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (c t) (ball x₀ r))
    (hAsymm : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ j ≤ k + 1, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ j ≤ k + 1,
      ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r, ∀ j ≤ k + 1,
      ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ r,
      cylinderOperator a b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ r,
      (∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) ≤ M) :
    ∀ t ∈ Icc (b - (r / 2) ^ 2) b, ∀ x ∈ closedBall x₀ (r / 2),
      r ^ 2 * coordinateJetEnergy e (k + 1) (u t) x ≤
        jetInteriorStepCoefficient (Fintype.card ι) k ell K * M := by
  have hab' : a < b := by nlinarith [sq_pos_of_pos hr]
  let C₀ := jetCoerciveCoefficient (Fintype.card ι) k ell K
  let C₁ := jetCoerciveCoefficient (Fintype.card ι) (k + 1) ell K
  let C := max C₀ C₁
  let B := bernsteinCutoffCoefficient (Fintype.card ι) ell K
  let β := bernsteinSquareWeight ell C B
  let H := bernsteinComparisonCoefficient ell C B
  let χ := quadraticBallCutoff x₀ r
  let w (j : ℕ) : ℝ → E → ℝ := fun s y => coordinateJetEnergy e j (u s) y
  have hQ (j : ℕ) : 0 ≤ jetSourceSquareCoefficient (Fintype.card ι) j K := by
    unfold jetSourceSquareCoefficient
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun l _ => by positivity)
  have hC₀ : 0 ≤ C₀ := by
    have hq := hQ k
    dsimp [C₀, jetCoerciveCoefficient]
    positivity
  have hC₁ : 0 ≤ C₁ := by
    have hq := hQ (k + 1)
    dsimp [C₁, jetCoerciveCoefficient]
    positivity
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := by dsimp [B, bernsteinCutoffCoefficient]; positivity
  have hβ : 0 ≤ β := by dsimp [β, bernsteinSquareWeight]; positivity
  have hw (j : ℕ) (s : ℝ) (y : E) : 0 ≤ w j s y :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hl (s : ℝ) (y : E) : 0 ≤ ∑ j ∈ Finset.range (k + 1), w j s y :=
    Finset.sum_nonneg (fun j _ => hw j s y)
  have hreg (j : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (w j)) (Icc a b ×ˢ U) :=
    contDiffOn_coordinateJetEnergy hU e j hu
  have hu' := hu.mono (prod_mono Subset.rfl (ball_subset_closedBall.trans hball))
  obtain ⟨hχ, hχbounds, hχsphere, hχhalf, hχH⟩ := quadraticBallCutoff_bounds x₀ hr
  have hpos (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ r)
      (z : ι → ℝ) : 0 ≤ ∑ i, ∑ j, A t x i j * z i * z j :=
    (mul_nonneg hell.le (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans
      (helliptic t ht x hx z)
  have hPSD (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior (closedBall x₀ r)) :
      (A t x).PosSemidef := by
    rw [interior_closedBall x₀ hr.ne'] at hx
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hAsymm t ⟨ht.1.le, ht.2⟩ x hx)
    intro z
    simpa only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc,
      mul_left_comm] using hpos t ⟨ht.1.le, ht.2⟩ x hx z
  have hvbound (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ closedBall x₀ r) :
      w k t x ≤ M := by
    have hh := hbound t ht x hx
    rw [Finset.sum_range_succ] at hh
    have hn : 0 ≤ ∑ j ∈ Finset.range k, coordinateJetEnergy e j (u t) x :=
      Finset.sum_nonneg (fun j _ => hw j t x)
    dsimp only [w]
    linarith
  have hlow (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior (closedBall x₀ r)) :
      cylinderOperator a b e A drift (w k) t x ≤ -ell * w (k + 1) t x + C * M := by
    rw [interior_closedBall x₀ hr.ne'] at hx
    have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have h := cylinderOperator_coordinateJetEnergy_le_of_pde hab' isOpen_ball e A drift c u
      hu' hA hB hc hPDE htc hx k hK
      (fun j hj => hAK t htc x hx j (by omega))
      (fun j hj => hBK t htc x hx j (by omega))
      (fun j hj => hcK t htc x hx j (by omega)) hell (helliptic t htc x hx)
    have hmul := mul_le_mul (le_max_left C₀ C₁)
      (hbound t htc x (ball_subset_closedBall hx)) (hl t x) hC
    exact h.trans (add_le_add le_rfl hmul)
  have hcut (t : ℝ) (ht : t ∈ Ioc a b) (x : E) (hx : x ∈ interior (closedBall x₀ r)) :
      cylinderOperator a b e A drift (fun s y => χ y ^ 2 * w (k + 1) s y) t x ≤
        (C + B / r ^ 2) * w (k + 1) t x + C * M := by
    rw [interior_closedBall x₀ hr.ne'] at hx
    have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hxS := ball_subset_closedBall hx
    have hs := cylinderOperator_coordinateJet_source_energy_le hab' isOpen_ball e A drift c u
      hu' hA hB hc hPDE htc hx (k + 1) hK
      (hAK t htc x hx) (hBK t htc x hx) (hcK t htc x hx)
    have hs' : (∑ v : Fin (k + 1) → ι, cylinderOperator a b e A drift
        (fun s y => coordinateJetComponent e (k + 1) (u s) v y) t x ^ 2) ≤
        (Real.sqrt (jetSourceSquareCoefficient (Fintype.card ι) (k + 1) K)) ^ 2 *
          ((∑ j ∈ Finset.range (k + 2), coordinateJetEnergy e j (u t) x) +
            coordinateJetEnergy e (k + 2) (u t) x) := by
      rwa [Real.sq_sqrt (hQ (k + 1))]
    have hAb (i j : ι) : |A t x i j| ≤ K := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hAK t htc x hx 0 (by omega) i j
    have hBb : ‖drift t x‖ ≤ K := by
      simpa only [norm_iteratedFDeriv_zero] using hBK t htc x hx 0 (by omega)
    have h := cylinderOperator_cutoff_coordinateJetEnergy_le isOpen_ball e A drift u χ (k + 1)
      hu' htc hx hell hK hr hr1 (hχ.contDiffAt.of_le (by simp))
      (hχbounds x hxS).1 (hχbounds x hxS).2.1 (hχbounds x hxS).2.2 (hχH x)
      hAb hBb (helliptic t htc x hx) hs'
    simp only [Real.sq_sqrt (hQ (k + 1))] at h
    have h₁ := mul_le_mul_of_nonneg_right
      (add_le_add (le_max_right C₀ C₁) (le_refl (B / r ^ 2))) (hw (k + 1) t x)
    have h₂ := mul_le_mul (le_max_right C₀ C₁) (hbound t htc x hxS) (hl t x) hC
    exact h.trans (add_le_add h₁ h₂)
  have hcomparison := bernstein_energy_pair_bound hr hr1 hab hell hC hB0 hM
    (isCompact_closedBall x₀ r) hU hball e A drift (w k) (w (k + 1)) χ
    (hreg k) (hreg (k + 1)) (fun s _ y _ => hw (k + 1) s y) hχ
    (fun x hx => ⟨(hχbounds x hx).1, (hχbounds x hx).2.1⟩)
    (fun x hx => hχsphere x (by rwa [frontier_closedBall x₀ hr.ne'] at hx))
    hvbound hPSD hlow hcut
  intro t ht x hx
  have htc : t ∈ Icc a b := ⟨by nlinarith [ht.1, sq_nonneg r], ht.2⟩
  have hxS : x ∈ closedBall x₀ r := closedBall_subset_closedBall (by linarith) hx
  have hs : r ^ 2 / 2 ≤ t - a := by nlinarith [ht.1, sq_nonneg r]
  have hχlower : (3 : ℝ) / 4 ≤ χ x := hχhalf x hx
  have hχ2 : (1 : ℝ) / 2 ≤ χ x ^ 2 := by nlinarith
  have hs0 : 0 ≤ t - a := sub_nonneg.mpr htc.1
  have hm := hcomparison t htc x hxS
  have hcoeff : r ^ 2 ≤ 4 * (t - a) * χ x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hχ2 hs0
    nlinarith
  have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (hw (k + 1) t x)
  have hβv := mul_nonneg hβ (hw k t x)
  change r ^ 2 * w (k + 1) t x ≤ 4 * H * M
  change (t - a) * (χ x ^ 2 * w (k + 1) t x) + β * w k t x ≤ H * M at hm
  nlinarith only [hm, hcoeff', hβv]

end RicciFlow.Analysis.Parabolic.LocalCylinder
