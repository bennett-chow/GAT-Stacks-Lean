/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.SquashDistortion
import HarmonicMaps.Geometry.Reifenberg.LimitCoherence
import HarmonicMaps.Analysis.SpecialFunctions.ExpInequalities

/-!
# Distance distortion along actual paired trajectories

The uniform tail puts two nearby terminal trajectories in one actual finite
chart selected from either active endpoint. The original center and the first
terminal point both lie in the unit ball, so local coherence transports there.
No chart or cutoff-admissibility hypothesis is imposed on the finite endpoints.
The additive estimate uses the original graph budget. An additional quadratic
budget gives exponential factors; Dini integration remains separate.
-/
open Set Metric Filter EuclideanGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The zeroth transition fixes the seed, independently of the graph budget
or total cutoff coverage. Its extended planes are all the seed itself. -/
theorem finiteMap_one_eq_self (a : L 0 ((c 0 + 2) / 2)) :
    d.finiteMap hF 1 a = (a : E) := by
  classical
  have hm (b : ↥(d.centers 0)) : (a : E) ∈
      extendedPlane c L (partitionScale d.cutoff 0) b (2 * (1 / 1000 : ℝ) ^ 0) := by
    rw [extendedPlane_eq_seed c L _ _ (by norm_num)]
    exact a.property
  change d.squash hF 0 (a : E) = (a : E)
  unfold squash
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro b _hb
  let : Nonempty (extendedPlane c L (partitionScale d.cutoff 0) b
      (2 * (1 / 1000 : ℝ) ^ 0)) := ⟨⟨a, hm b⟩⟩
  rw [orthogonalProjection_eq_self_iff.mpr (hm b), sub_self, smul_zero]

private theorem dist_finiteMap_limitMap_lt_scale
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    (a : L 0 ((c 0 + 2) / 2)) :
    dist (d.finiteMap hF n a) (d.limitMap hF a) <
      (2 * (1 / 1000 : ℝ) ^ n) / 1000 := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have htail : dist (d.finiteMap hF n a) (d.limitMap hF a) ≤
      e * t / (1 - (1 / 1000 : ℝ)) := by
    simpa only [e, t, mul_left_comm, mul_assoc] using
      d.dist_finiteMap_limitMap_le hF hsmall n a
  apply htail.trans_lt
  apply (div_lt_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
  nlinarith [mul_le_mul_of_nonneg_right he ht.le]

private theorem exists_pair_center
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hnear : dist (d.limitMap hF a) (d.limitMap hF a') ≤
      (2 * (1 / 1000 : ℝ) ^ n) / 80)
    (hactive : d.cutoff n (d.finiteMap hF n a) ≠ 0 ∨
      d.cutoff n (d.finiteMap hF n a') ≠ 0) :
    ∃ b ∈ d.centers n,
      d.finiteMap hF n a ∈ ball b ((2 * (1 / 1000 : ℝ) ^ n) / 50) ∧
      d.finiteMap hF n a' ∈ ball b ((2 * (1 / 1000 : ℝ) ^ n) / 50) ∧
      dist b (d.limitMap hF a) < (2 * (1 / 1000 : ℝ) ^ n) / 50 ∧
      c (d.limitMap hF a) < (6 / 5 : ℝ) * (2 * (1 / 1000 : ℝ) ^ n) := by
  classical
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let z := d.finiteMap hF n a
  let w := d.finiteMap hF n a'
  let X := d.limitMap hF a
  let Y := d.limitMap hF a'
  have ht : 0 < t := by dsimp [t]; positivity
  have hzX : dist z X < t / 1000 := d.dist_finiteMap_limitMap_lt_scale hF hsmall n a
  have hwY : dist w Y < t / 1000 := d.dist_finiteMap_limitMap_lt_scale hF hsmall n a'
  change dist X Y ≤ t / 80 at hnear
  have hzw : dist z w < t / 80 + 2 * (t / 1000) := by
    have h := dist_triangle4 z X Y w
    rw [dist_comm Y w] at h
    linarith
  have hchoose (p : E) (hp : d.cutoff n p ≠ 0) :
      ∃ b ∈ d.centers n, dist p b ≤ 4 * (t / 1000) := by
    obtain ⟨b, hb, hnonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ b ∈ d.centers n, d.weight n b p) ≠ 0 by rwa [d.sum_weight])
    exact ⟨b, hb, d.weight_support n b hb (subset_tsupport (d.weight n b) hnonzero)⟩
  have hcenter : ∃ b ∈ d.centers n,
      dist z b < t / 50 ∧ dist w b < t / 50 ∧ dist b X < t / 50 := by
    rcases hactive with hz | hw
    · obtain ⟨b, hb, hzb⟩ := hchoose z hz
      have hwb := dist_triangle w z b
      rw [dist_comm w z] at hwb
      have hbX := dist_triangle b z X
      rw [dist_comm b z] at hbX
      exact ⟨b, hb, by linarith, by linarith, by linarith⟩
    · obtain ⟨b, hb, hwb⟩ := hchoose w hw
      have hzb := dist_triangle z w b
      have hbX := dist_triangle4 b w Y X
      rw [dist_comm b w, dist_comm Y X] at hbX
      exact ⟨b, hb, by linarith, by linarith, by linarith⟩
  obtain ⟨b, hb, hzb, hwb, hbX⟩ := hcenter
  have hcb : c b ≤ t := (d.center_mem n b hb).2
  have hLip := hF.cutoff_lipschitz.dist_le_mul X hx b (d.center_mem n b hb).1
  rw [Real.dist_eq, dist_comm X b] at hLip
  norm_num only [NNReal.coe_ofNat] at hLip
  exact ⟨b, hb, hzb, hwb, hbX,
    by linarith [le_abs_self (c X - c b)]⟩

private theorem exists_pair_error_of_active
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (n : ℕ) (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hnear : dist (d.limitMap hF a) (d.limitMap hF a') ≤
      (2 * (1 / 1000 : ℝ) ^ n) / 80)
    {s : ℝ} (hslo : 2 * (2 * (1 / 1000 : ℝ) ^ n) ≤ s)
    (hshi : s ≤ 3 * (2 * (1 / 1000 : ℝ) ^ n))
    (hactive : d.cutoff n (d.finiteMap hF n a) ≠ 0 ∨
      d.cutoff n (d.finiteMap hF n a') ≠ 0) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 4 * (δ : ℝ) ∧
      e ≤ 8 * (coherenceError (ball 0 1) c L (d.limitMap hF a) s
        ((10 : ℝ) ^ 8)).toReal ∧
      |dist (d.finiteMap hF (n + 1) a) (d.finiteMap hF (n + 1) a') -
          dist (d.finiteMap hF n a) (d.finiteMap hF n a')| ≤
        (squashDistortionBound M₁ M₂ : ℝ) * e ^ 2 *
          dist (d.finiteMap hF n a) (d.finiteMap hF n a') := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  have hA : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
    unfold graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (show 0 ≤ δ from zero_le)
    have hd' : (δ : ℝ) ≤ ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) := by exact_mod_cast hd
    have hs' : ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast hsmall
    linarith
  obtain ⟨b, hb, hzb, hwb, hbX, hcX⟩ :=
    d.exists_pair_center hF hsmall n a a' hx hnear hactive
  have hcb : c b ≤ t := (d.center_mem n b hb).2
  have hlocal := d.abs_dist_squash_sub_dist_le_coherence_sq hF hsmall n
    (d.center_mem n b hb).1 (d.center_mem n b hb).2
    ⟨mem_image_of_mem (d.finiteMap hF n) a.property, hzb⟩
    ⟨mem_image_of_mem (d.finiteMap hF n) a'.property, hwb⟩
  change 2 * t ≤ s at hslo
  change s ≤ 3 * t at hshi
  change dist b (d.limitMap hF a) < t / 50 at hbX
  change c (d.limitMap hF a) < (6 / 5 : ℝ) * t at hcX
  have hcomp := hF.coherenceError_le_of_nearby hδ (d.center_mem n b hb).1 hx
    (r := 2 * t) (s := s) (A := (10 : ℝ) ^ 7)
    (by positivity) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hfinite := hF.coherenceError_le (by linarith : (δ : ℝ) ≤ 1 / 4)
    hx (by linarith : 0 < s) (by linarith : c (d.limitMap hF a) ≤ s)
    (by norm_num : (10 : ℝ) ≤ 10 ^ 8) (by norm_num : (10 : ℝ) ^ 8 ≤ 10 ^ 13)
  have hefin : coherenceError (ball 0 1) c L (d.limitMap hF a) s
      ((10 : ℝ) ^ 8) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfinite
  simp only [show (10 : ℝ) * 10 ^ 7 = 10 ^ 8 by norm_num] at hcomp
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hefin) hcomp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  have hbound := hF.coherenceError_le (by linarith : (δ : ℝ) ≤ 1 / 4)
    (d.center_mem n b hb).1 (by positivity : 0 < 2 * t) (by linarith : c b ≤ 2 * t)
    (by norm_num : (10 : ℝ) ≤ 10 ^ 7) (by norm_num : (10 : ℝ) ^ 7 ≤ 10 ^ 13)
  have heδ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at heδ
  refine ⟨(coherenceError (ball 0 1) c L b (2 * t) ((10 : ℝ) ^ 7)).toReal,
    ENNReal.toReal_nonneg, heδ, hreal, ?_⟩
  exact hlocal

private theorem exists_pair_error
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (n : ℕ) (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hnear : dist (d.limitMap hF a) (d.limitMap hF a') ≤
      (2 * (1 / 1000 : ℝ) ^ n) / 80)
    {s : ℝ} (hslo : 2 * (2 * (1 / 1000 : ℝ) ^ n) ≤ s)
    (hshi : s ≤ 3 * (2 * (1 / 1000 : ℝ) ^ n)) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 4 * (δ : ℝ) ∧
      e ≤ 8 * (coherenceError (ball 0 1) c L (d.limitMap hF a) s
        ((10 : ℝ) ^ 8)).toReal ∧
      |dist (d.finiteMap hF (n + 1) a) (d.finiteMap hF (n + 1) a') -
          dist (d.finiteMap hF n a) (d.finiteMap hF n a')| ≤
        (squashDistortionBound M₁ M₂ : ℝ) * e ^ 2 *
          dist (d.finiteMap hF n a) (d.finiteMap hF n a') := by
  classical
  by_cases hz : d.cutoff n (d.finiteMap hF n a) = 0
  · by_cases hw : d.cutoff n (d.finiteMap hF n a') = 0
    · refine ⟨0, le_rfl, by positivity, by positivity, ?_⟩
      change |dist (d.squash hF n (d.finiteMap hF n a))
        (d.squash hF n (d.finiteMap hF n a')) - _| ≤ _
      rw [d.squash_eq_self_of_cutoff_eq_zero hF n hz,
        d.squash_eq_self_of_cutoff_eq_zero hF n hw, sub_self, abs_zero]
      positivity
    · exact d.exists_pair_error_of_active hF hsmall n a a' hx hnear hslo hshi (Or.inr hw)
  · exact d.exists_pair_error_of_active hF hsmall n a a' hx hnear hslo hshi (Or.inl hz)

/-- Nearby actual terminal images force a common finite chart whenever either
endpoint is active. The resulting additive square-error bound is based at the
first terminal image; the second terminal image need not lie in the unit ball. -/
theorem abs_dist_finiteMap_succ_sub_dist_le_terminal_coherence_sq
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (n : ℕ) (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hnear : dist (d.limitMap hF a) (d.limitMap hF a') ≤
      (2 * (1 / 1000 : ℝ) ^ n) / 80)
    {s : ℝ} (hslo : 2 * (2 * (1 / 1000 : ℝ) ^ n) ≤ s)
    (hshi : s ≤ 3 * (2 * (1 / 1000 : ℝ) ^ n)) :
    |dist (d.finiteMap hF (n + 1) a) (d.finiteMap hF (n + 1) a') -
        dist (d.finiteMap hF n a) (d.finiteMap hF n a')| ≤
      64 * (squashDistortionBound M₁ M₂ : ℝ) *
        (coherenceError (ball 0 1) c L (d.limitMap hF a) s
          ((10 : ℝ) ^ 8)).toReal ^ 2 *
        dist (d.finiteMap hF n a) (d.finiteMap hF n a') := by
  obtain ⟨e, he0, _heδ, he, hdist⟩ :=
    d.exists_pair_error hF hsmall n a a' hx hnear hslo hshi
  have hsq : e ^ 2 ≤ 64 * (coherenceError (ball 0 1) c L (d.limitMap hF a) s
      ((10 : ℝ) ^ 8)).toReal ^ 2 := by
    have hh := (sq_le_sq₀ he0
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ENNReal.toReal_nonneg)).mpr he
    nlinarith
  apply hdist.trans
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (squashDistortionBound M₁ M₂).coe_nonneg)
    (dist_nonneg (x := d.finiteMap hF n a) (y := d.finiteMap hF n a'))
  simpa only [mul_assoc, mul_left_comm] using hmul

/-- The selected local center gives a positive lower factor under an explicit
additional quadratic budget. Error transport is applied only after that step. -/
theorem dist_finiteMap_succ_exp_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (n : ℕ) (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hnear : dist (d.limitMap hF a) (d.limitMap hF a') ≤
      (2 * (1 / 1000 : ℝ) ^ n) / 80)
    {s : ℝ} (hslo : 2 * (2 * (1 / 1000 : ℝ) ^ n) ≤ s)
    (hshi : s ≤ 3 * (2 * (1 / 1000 : ℝ) ^ n)) :
    let e := (coherenceError (ball 0 1) c L (d.limitMap hF a) s ((10 : ℝ) ^ 8)).toReal
    Real.exp (-128 * (squashDistortionBound M₁ M₂ : ℝ) * e ^ 2) *
        dist (d.finiteMap hF n a) (d.finiteMap hF n a') ≤
      dist (d.finiteMap hF (n + 1) a) (d.finiteMap hF (n + 1) a') ∧
    dist (d.finiteMap hF (n + 1) a) (d.finiteMap hF (n + 1) a') ≤
      Real.exp (64 * (squashDistortionBound M₁ M₂ : ℝ) * e ^ 2) *
        dist (d.finiteMap hF n a) (d.finiteMap hF n a') := by
  obtain ⟨e, he0, heδ, he, hdist⟩ :=
    d.exists_pair_error hF hsmall n a a' hx hnear hslo hshi
  let K : ℝ := squashDistortionBound M₁ M₂
  let q := (coherenceError (ball 0 1) c L (d.limitMap hF a) s ((10 : ℝ) ^ 8)).toReal
  have hK : 0 ≤ K := (squashDistortionBound M₁ M₂).coe_nonneg
  have heδ2 : e ^ 2 ≤ 16 * (δ : ℝ) ^ 2 := by
    have hh := (sq_le_sq₀ he0 (by positivity : 0 ≤ 4 * (δ : ℝ))).mpr heδ
    nlinarith
  have hquadR : 32 * K * (δ : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hquad
  have hhalf : K * e ^ 2 ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left heδ2 hK]
  have htrans : K * e ^ 2 ≤ 64 * K * q ^ 2 := by
    have hh := (sq_le_sq₀ he0
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ENNReal.toReal_nonneg)).mpr he
    have hs : e ^ 2 ≤ 64 * q ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs hK]
  have hb := Real.exp_bounds_of_abs_sub_le_mul dist_nonneg (mul_nonneg hK (sq_nonneg e)) hhalf hdist
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg) hb.1
    change -128 * K * q ^ 2 ≤ -2 * (K * e ^ 2)
    nlinarith
  · apply hb.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg)
    exact htrans

/-- Once the stage scale is small compared with the cutoff at the actual
terminal image, this actual trajectory has already reached its limit. -/
theorem limitMap_eq_finiteMap_of_scale_le_terminal_cutoff
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (n : ℕ) (a : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (ht : 2 * (1 / 1000 : ℝ) ^ n ≤ (20 / 21 : ℝ) * c (d.limitMap hF a)) :
    d.limitMap hF a = d.finiteMap hF n a := by
  classical
  have hscale (m : ℕ) (hnm : n ≤ m) :
      2 * (1 / 1000 : ℝ) ^ m ≤ 2 * (1 / 1000 : ℝ) ^ n := by
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) m]
  have hcut (m : ℕ) (hnm : n ≤ m) : d.cutoff m (d.finiteMap hF m a) = 0 := by
    by_contra hnonzero
    obtain ⟨b, hb, hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ b ∈ d.centers m, d.weight m b (d.finiteMap hF m a)) ≠ 0 by
        rwa [d.sum_weight])
    have hc := (d.active_center_bounds_at_limitMap hF hsmall m a hx hb
      (subset_tsupport (d.weight m b) hweight)).2
    have hmn := hscale m hnm
    linarith
  have hfix (m : ℕ) (hnm : n ≤ m) : d.finiteMap hF m a = d.finiteMap hF n a := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      change d.squash hF m (d.finiteMap hF m a) = d.finiteMap hF n a
      rw [d.squash_eq_self_of_cutoff_eq_zero hF m (hcut m hnm)]
      exact ih
  have hevent : (fun m => d.finiteMap hF m a) =ᶠ[atTop]
      (fun _ : ℕ => d.finiteMap hF n a) :=
    (eventually_ge_atTop n).mono fun m hm => hfix m hm
  have hlim : Tendsto (fun m => d.finiteMap hF m a) atTop
      (𝓝 (d.finiteMap hF n a)) := tendsto_const_nhds.congr' hevent.symm
  exact hlim.limUnder_eq

end Reifenberg.CutoffData

/-!
# The first canonical finite image is exactly the seed

Both initial transition radii are in the large-scale
extended-plane branch. The first identity is already proved in production;
the second uses the same actual projection formula. No smallness, stationarity,
cutoff-floor equality or constant-family assumption is needed.
-/

open Set Metric EuclideanGeometry
open scoped NNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The second transition also fixes the actual seed: its radius 2/1000
still lies in the seed branch of the extended-plane definition. -/
theorem finiteMap_two_eq_self (a : L 0 ((c 0 + 2) / 2)) :
    d.finiteMap hF 2 a = (a : E) := by
  classical
  change d.squash hF 1 (d.finiteMap hF 1 a) = (a : E)
  rw [d.finiteMap_one_eq_self hF a]
  have hm (b : ↥(d.centers 1)) : (a : E) ∈
      extendedPlane c L (partitionScale d.cutoff 1) b (2 * (1 / 1000 : ℝ) ^ 1) := by
    rw [extendedPlane_eq_seed c L _ _ (by norm_num)]
    exact a.property
  unfold squash
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro b _hb
  let : Nonempty (extendedPlane c L (partitionScale d.cutoff 1) b
      (2 * (1 / 1000 : ℝ) ^ 1)) := ⟨⟨a, hm b⟩⟩
  rw [orthogonalProjection_eq_self_iff.mpr (hm b), sub_self, smul_zero]

/-- The finite image at stage two, corresponding to the first permitted
canonical prefix N=1, is precisely its original affine seed. -/
theorem finiteImage_two :
    d.finiteImage hF 2 = (L 0 ((c 0 + 2) / 2) : Set E) := by
  change d.finiteMap hF 2 '' (L 0 ((c 0 + 2) / 2) : Set E) = _
  apply Subset.antisymm
  · rintro y ⟨a, ha, rfl⟩
    simpa only [d.finiteMap_two_eq_self hF ⟨a, ha⟩] using ha
  · intro y hy
    exact ⟨y, hy, d.finiteMap_two_eq_self hF ⟨y, hy⟩⟩

end Reifenberg.CutoffData
end
