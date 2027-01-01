/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ComparisonSequence
import RicciFlow.CheegerNaber2015.PoissonHessian.DyadicOscillation

/-! # Summed Hessian oscillations of the coarser harmonic comparisons -/

noncomputable section
open Set Manifold Filter Metric
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius

theorem comparisonRadius_ratio {R : ℝ} (hR : 0 < R) {i j : ℕ} (hij : i ≤ j) :
    comparisonRadius R j / comparisonRadius R i = (1/2:ℝ) ^ (j-i) := by
  rw [div_eq_iff (comparisonRadius_pos hR i).ne']
  conv_lhs => rw [show j = i+(j-i) by omega]
  simp only [comparisonRadius,pow_add]
  ring

theorem comparisonRadius_anti {R : ℝ} (hR : 0 ≤ R) : Antitone (comparisonRadius R) :=
  antitone_nat_of_succ_le (comparisonRadius_succ_le hR)

def summedOscillationBound (n : ℕ) (K α : ℝ) :=
  let J := K * modelBasisBound n ^ 2
  2 * J + J / (1 - (1/2:ℝ) ^ α)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle (𝓡 n) M)] {g : SmoothRiemannianMetric (𝓡 n) M}
    {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M} {a : Coordinates n} {m L : ℝ}
    {f : M → ℝ} {R : ℝ}
local notation "Xn" => Coordinates n
local notation "Ib" => ModelIndex n

omit [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)] in
theorem ComparisonSequence.secondEntry_oscillation (h : ComparisonSequence g (φ a) f R)
    (he : IsEllipticChart g m L o 1 φ) (hR : 0 < R) (ha : ‖a‖ ≤ 1 / 2)
    {K : ℝ≥0} {t s α : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hα : 0 < α) {j : ℕ}
    (hs : s ≤ t * comparisonRadius R j)
    (hbase : ∀ z ∈ closedBall a (t * R), ‖fderiv ℝ (fderiv ℝ (h.scalar 0 ∘ φ)) z‖ ≤ K)
    (hinc : ∀ i : ℕ, ∀ z ∈ closedBall a (t * comparisonRadius R (i+1)),
      let v := (fun w => h.scalar (i+1) w - h.scalar i w) ∘ φ
      ‖fderiv ℝ (fderiv ℝ v) z - fderiv ℝ (fderiv ℝ v) a‖ ≤
        K * (‖z-a‖ / comparisonRadius R (i+1)) ^ α)
    {x : Xn} (hx : x ∈ closedBall a s) (hxU : x ∈ ball 0 1) (p q : Ib) :
    |secondEntry (h.scalar j ∘ φ) p q x - secondEntry (h.scalar j ∘ φ) p q a| ≤
      summedOscillationBound n K α := by
  let b (i : ℕ) := secondEntry (h.scalar i ∘ φ) p q
  let B := modelBasisBound n ^ 2
  let J := (K : ℝ)*B
  let θ := (1/2:ℝ)^α
  have hB : 0 ≤ B := sq_nonneg _
  have hJ : 0 ≤ J := mul_nonneg K.coe_nonneg hB
  have hθ : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hac : a ∈ ball 0 1 := mem_ball_zero_iff.mpr (by linarith)
  have hxt (i : ℕ) (hi : i ≤ j) : x ∈ closedBall a (t*comparisonRadius R i) :=
    closedBall_subset_closedBall (hs.trans (mul_le_mul_of_nonneg_left
      (comparisonRadius_anti hR.le hi) ht.le)) hx
  have hc (i : ℕ) : ContDiffOn ℝ ∞ (h.scalar i ∘ φ) (ball 0 1) :=
    he.chart.contDiffOn_scalar_comp (h.smooth i).contMDiffOn
  apply oscillation_telescope_le b j hJ hθ hθ1
  · have hbx := (hbase x (by simpa only [comparisonRadius_zero] using hxt 0 (Nat.zero_le j)))
    have hba := (hbase a (mem_closedBall_self (mul_nonneg ht.le hR.le)))
    have H0 (y : Xn) : |b 0 y| ≤ ‖fderiv ℝ (fderiv ℝ (h.scalar 0 ∘ φ)) y‖ * B :=
      abs_bilinear_entry_le _ p q
    exact (abs_sub _ _).trans ((add_le_add ((H0 x).trans (mul_le_mul_of_nonneg_right hbx hB))
      ((H0 a).trans (mul_le_mul_of_nonneg_right hba hB))).trans_eq (by ring))
  · intro i hi
    let v := (fun w => h.scalar (i+1) w - h.scalar i w) ∘ φ
    have heq (y : Xn) (hy : y ∈ ball 0 1) : b (i+1) y - b i y = secondEntry v p q y :=
      (secondEntry_sub_on isOpen_ball (hc _) (hc _) hy p q).symm
    rw [heq x hxU,heq a hac]
    have H := hinc i x (hxt (i+1) (by omega))
    have hrat : ‖x-a‖ / comparisonRadius R (i+1) ≤ (1/2:ℝ)^(j-(i+1)) := by
      rw [← comparisonRadius_ratio hR (show i+1 ≤ j by omega)]
      apply div_le_div_of_nonneg_right _ (comparisonRadius_pos hR _).le
      exact (mem_closedBall_iff_norm.mp hx).trans (hs.trans (mul_le_of_le_one_left
        (comparisonRadius_pos hR j).le ht1))
    have hp := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (comparisonRadius_pos hR _).le) hrat
      hα.le
    have hp' : ((1/2:ℝ)^(j-(i+1)))^α = θ^(j-1-i) := by
      rw [show j-1-i = j-(i+1) by omega,← Real.rpow_natCast (1/2:ℝ) (j-(i+1)),
        ← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]
    have H' := (abs_secondEntry_difference_le v p q x a).trans (mul_le_mul_of_nonneg_right
      (H.trans (mul_le_mul_of_nonneg_left (hp.trans_eq hp') K.coe_nonneg)) hB)
    exact H'.trans_eq (by dsimp only [J,B]; ring)

end DifferentialGeometry.PoissonHessian
