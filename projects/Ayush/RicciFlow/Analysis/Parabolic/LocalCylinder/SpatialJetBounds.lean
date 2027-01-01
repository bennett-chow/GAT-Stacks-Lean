/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetInteriorStep
import RicciFlow.Analysis.Parabolic.LocalCylinder.NestedCylinder
import RicciFlow.Analysis.Parabolic.LocalCylinder.TimeRestriction

/-! # Uniform actual spatial jet bounds on every smaller cylinder -/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus

/-- A numerical sum-energy constant defined before choosing the scalar field
or any coefficient family. -/
def jetInteriorSumCoefficient (n : ℕ) (ell K : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, R, r => jetInteriorSumCoefficient n ell K k R (nestedJetRadius R r) *
      (1 + jetInteriorStepCoefficient n k ell K / nestedJetStepRadius R r ^ 2)

/-- The explicit interior sum-energy coefficient is nonnegative. -/
theorem jetInteriorSumCoefficient_nonneg (n k : ℕ) {ell K : ℝ}
    (hell : 0 < ell) (hK : 0 ≤ K) (R r : ℝ) :
    0 ≤ jetInteriorSumCoefficient n ell K k R r := by
  have hQ (j : ℕ) : 0 ≤ jetSourceSquareCoefficient n j K := by
    unfold jetSourceSquareCoefficient
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun l _ => by positivity)
  have hc (j : ℕ) : 0 ≤ jetCoerciveCoefficient n j ell K := by
    have hq := hQ j
    unfold jetCoerciveCoefficient
    positivity
  have hs (j : ℕ) : 0 ≤ jetInteriorStepCoefficient n j ell K := by
    have hC : 0 ≤ max (jetCoerciveCoefficient n j ell K)
        (jetCoerciveCoefficient n (j + 1) ell K) := (hc j).trans (le_max_left _ _)
    have hB : 0 ≤ bernsteinCutoffCoefficient n ell K := by
      unfold bernsteinCutoffCoefficient
      positivity
    unfold jetInteriorStepCoefficient bernsteinComparisonCoefficient bernsteinSquareWeight
    positivity
  induction k generalizing r with
  | zero => norm_num [jetInteriorSumCoefficient]
  | succ k ih =>
    exact mul_nonneg (ih (nestedJetRadius R r))
      (add_nonneg zero_le_one (div_nonneg (hs k) (sq_nonneg _)))

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [Fintype ι]

/-- The actual scalar PDE has uniform spatial jet energies of every finite
order on each smaller closed cylinder. The constant is fixed before the
solution and coefficients; only the indicated finite coefficient jets enter.
No higher-energy or differentiated-source estimate is assumed. -/
theorem coordinate_spatial_jet_sum_bound
    {b R r ell K M : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (k : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (b - R ^ 2) b ×ˢ U))
    (hA : ∀ t ∈ Icc (b - R ^ 2) b, ∀ i j,
      ContDiffOn ℝ ∞ (fun y => A t y i j) (ball x₀ R))
    (hB : ∀ t ∈ Icc (b - R ^ 2) b, ContDiffOn ℝ ∞ (drift t) (ball x₀ R))
    (hc : ∀ t ∈ Icc (b - R ^ 2) b, ContDiffOn ℝ ∞ (c t) (ball x₀ R))
    (hAsymm : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ k, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      cylinderOperator (b - R ^ 2) b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ closedBall x₀ R, u t x ^ 2 ≤ M) :
    ∀ t ∈ Icc (b - r ^ 2) b, ∀ x ∈ closedBall x₀ r,
      (∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) ≤
        jetInteriorSumCoefficient (Fintype.card ι) ell K k R r * M := by
  have hR0 : 0 < R := hr.trans hrR
  have htime {q : ℝ} (hq : 0 < q) (hqR : q ≤ R) :
      Icc (b - q ^ 2) b ⊆ Icc (b - R ^ 2) b := by
    intro t ht
    exact ⟨by nlinarith [ht.1], ht.2⟩
  induction k generalizing r with
  | zero =>
    intro t ht x hx
    simpa only [Nat.zero_add, Finset.sum_range_one, coordinateJetEnergy_zero,
      jetInteriorSumCoefficient, one_mul] using
      hbound t (htime hr hrR.le ht) x (closedBall_subset_closedBall hrR.le hx)
  | succ k ih =>
    obtain ⟨hq0, hqR, hrq, hd0, hd1, hroom⟩ := nestedJetRadii_bounds hr hrR hR
    let q := nestedJetRadius R r
    let d := nestedJetStepRadius R r
    let Cprev := jetInteriorSumCoefficient (Fintype.card ι) ell K k R q
    have hprev0 : 0 ≤ Cprev := jetInteriorSumCoefficient_nonneg _ _ hell hK R q
    have hprev := ih hq0 hqR
      (fun t ht x hx j hj => hAK t ht x hx j (by omega))
      (fun t ht x hx j hj => hBK t ht x hx j (by omega))
      (fun t ht x hx j hj => hcK t ht x hx j (by omega))
    intro t ht x hx
    obtain ⟨hxlocal, htlocal⟩ := nestedJetCylinder_subset hr hrR ht hx
    have hqtime := htime hq0 hqR.le
    have hsubtime : Icc (t - d ^ 2) t ⊆ Icc (b - R ^ 2) b := htlocal.trans hqtime
    have hxlocalR : closedBall x d ⊆ ball x₀ R :=
      hxlocal.trans (ball_subset_ball hqR.le)
    have hxopenR : ball x d ⊆ ball x₀ R := ball_subset_closedBall.trans hxlocalR
    have hxU : closedBall x d ⊆ U := hxlocalR.trans (ball_subset_closedBall.trans hball)
    have hsubsmooth := hu.mono (prod_mono hsubtime Subset.rfl)
    have hlocalPDE (s : ℝ) (hs : s ∈ Icc (t - d ^ 2) t)
        (y : E) (hy : y ∈ ball x d) :
        cylinderOperator (t - d ^ 2) t e A drift u s y = c s y * u s y := by
      have hyU := hxU (ball_subset_closedBall hy)
      have hdt : DifferentiableWithinAt ℝ (fun z => u z y) (Icc (b - R ^ 2) b) s :=
        (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun z hz => ⟨hz, hyU⟩)).differentiableOn (by simp) s (hsubtime hs)
      rw [cylinderOperator_time_restrict (by nlinarith [sq_pos_of_pos hd0])
        hsubtime hs e A drift u y hdt]
      exact hPDE s (hsubtime hs) y (hxopenR hy)
    have hstep := coordinate_jet_interior_step hd0 hd1 (by ring) hell hK
      (mul_nonneg hprev0 hM) x hU hxU e A drift c u k hsubsmooth
      (fun s hs i j => (hA s (hsubtime hs) i j).mono hxopenR)
      (fun s hs => (hB s (hsubtime hs)).mono hxopenR)
      (fun s hs => (hc s (hsubtime hs)).mono hxopenR)
      (fun s hs y hy => hAsymm s (hsubtime hs) y (hxopenR hy))
      (fun s hs y hy => helliptic s (hsubtime hs) y (hxopenR hy))
      (fun s hs y hy => hAK s (hsubtime hs) y (hxopenR hy))
      (fun s hs y hy => hBK s (hsubtime hs) y (hxopenR hy))
      (fun s hs y hy => hcK s (hsubtime hs) y (hxopenR hy)) hlocalPDE
      (fun s hs y hy => hprev s (htlocal hs) y (ball_subset_closedBall (hxlocal hy)))
      t ⟨by nlinarith [sq_nonneg (d / 2)], le_rfl⟩ x (mem_closedBall_self (by positivity))
    have htq : t ∈ Icc (b - q ^ 2) b := by
      exact ⟨by nlinarith [ht.1], ht.2⟩
    have hxq : x ∈ closedBall x₀ q := closedBall_subset_closedBall hrq.le hx
    have hlow := hprev t htq x hxq
    have hnext : coordinateJetEnergy e (k + 1) (u t) x ≤
        jetInteriorStepCoefficient (Fintype.card ι) k ell K * (Cprev * M) / d ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hd0)).2
      nlinarith only [hstep]
    rw [Finset.sum_range_succ]
    have hsum := add_le_add hlow hnext
    exact hsum.trans_eq (by dsimp [jetInteriorSumCoefficient, Cprev, d, q]; ring)

/-- The actual derivative operator norm is uniformly controlled at every
finite spatial order on each smaller closed cylinder. The numerical constant
is independent of the scalar field and any family index. -/
theorem coordinate_spatial_jet_bound
    {b R r ell K M : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (k : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (b - R ^ 2) b ×ˢ U))
    (hA : ∀ t ∈ Icc (b - R ^ 2) b, ∀ i j,
      ContDiffOn ℝ ∞ (fun y => A t y i j) (ball x₀ R))
    (hB : ∀ t ∈ Icc (b - R ^ 2) b, ContDiffOn ℝ ∞ (drift t) (ball x₀ R))
    (hc : ∀ t ∈ Icc (b - R ^ 2) b, ContDiffOn ℝ ∞ (c t) (ball x₀ R))
    (hAsymm : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ k, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      cylinderOperator (b - R ^ 2) b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ closedBall x₀ R, |u t x| ≤ M) :
    ∀ t ∈ Icc (b - r ^ 2) b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ k (u t) x‖ ≤
        Real.sqrt ((Fintype.card ι : ℝ) ^ k *
          jetInteriorSumCoefficient (Fintype.card ι) ell K k R r) * M := by
  have hsum := coordinate_spatial_jet_sum_bound hr hrR hR hell hK (sq_nonneg M)
    x₀ hU hball e A drift c u k hu hA hB hc hAsymm helliptic hAK hBK hcK hPDE
    (fun t ht x hx => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).2 (hbound t ht x hx))
  have hC : 0 ≤ (Fintype.card ι : ℝ) ^ k *
      jetInteriorSumCoefficient (Fintype.card ι) ell K k R r :=
    mul_nonneg (by positivity) (jetInteriorSumCoefficient_nonneg _ _ hell hK R r)
  intro t ht x hx
  have hw : coordinateJetEnergy e k (u t) x ≤
      ∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x :=
    Finset.single_le_sum (s := Finset.range (k + 1))
      (f := fun j => coordinateJetEnergy e j (u t) x)
      (fun j _ => Finset.sum_nonneg (fun v _ => sq_nonneg _)) (Finset.mem_range.mpr (by omega))
  have hn := (norm_iteratedFDeriv_sq_le_coordinateJetEnergy e k (u t) x).trans
    (mul_le_mul_of_nonneg_left (hw.trans (hsum t ht x hx)) (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).1
  rw [mul_pow, Real.sq_sqrt hC]
  exact hn.trans_eq (by ring)

end RicciFlow.Analysis.Parabolic.LocalCylinder
