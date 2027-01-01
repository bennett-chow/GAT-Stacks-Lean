/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Geometry.Reifenberg.Coherence

/-!
# Active-center coherence transported to the actual limit

The finite trajectory point need not lie in the original unit ball.
Both coherence bases do: an actual cutoff center
and the actual terminal image. Their proximity and cutoff admissibility are
derived from support and the uniform tail, not imposed as extra assumptions.
-/
open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- An active original center is close to the actual terminal image, whose
cutoff is consequently admissible at comparable scales. -/
theorem active_center_bounds_at_limitMap
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    (a : L 0 ((c 0 + 2) / 2)) (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    {b : E} (hb : b ∈ d.centers n)
    (hactive : d.finiteMap hF n a ∈ tsupport (d.weight n b)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    dist b (d.limitMap hF a) < t / 200 ∧ c (d.limitMap hF a) < (21 / 20 : ℝ) * t := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have htail : dist (d.finiteMap hF n a) (d.limitMap hF a) ≤
      e * t / (1 - (1 / 1000 : ℝ)) := by
    simpa only [e, t, mul_left_comm, mul_assoc] using
      d.dist_finiteMap_limitMap_le hF hsmall n a
  have htail' : dist (d.finiteMap hF n a) (d.limitMap hF a) < t / 1000 := by
    apply htail.trans_lt
    apply (div_lt_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_right he ht.le]
  have hs : dist (d.finiteMap hF n a) b ≤ 4 * (t / 1000) :=
    d.weight_support n b hb hactive
  have hdist : dist b (d.limitMap hF a) < t / 200 := by
    have htri := dist_triangle b (d.finiteMap hF n a) (d.limitMap hF a)
    rw [dist_comm b (d.finiteMap hF n a)] at htri
    linarith
  have hcb : c b ≤ t := (d.center_mem n b hb).2
  have hLip := hF.cutoff_lipschitz.dist_le_mul (d.limitMap hF a) hx b
    (d.center_mem n b hb).1
  rw [Real.dist_eq, dist_comm (d.limitMap hF a) b] at hLip
  norm_num only [NNReal.coe_ofNat] at hLip
  exact ⟨hdist, by linarith [le_abs_self (c (d.limitMap hF a) - c b)]⟩

/-- Local coherence at an active cutoff center is controlled throughout a
terminal scale interval, even if the finite image point is outside the unit ball.
This is an error-transport estimate, not yet a Dini or length-distortion bound. -/
theorem coherenceError_active_center_le_limitMap
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    (a : L 0 ((c 0 + 2) / 2)) (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    {b : E} (hb : b ∈ d.centers n)
    (hactive : d.finiteMap hF n a ∈ tsupport (d.weight n b))
    {s : ℝ} (hslo : 2 * (2 * (1 / 1000 : ℝ) ^ n) ≤ s)
    (hshi : s ≤ 3 * (2 * (1 / 1000 : ℝ) ^ n)) :
    coherenceError (ball 0 1) c L b (2 * (2 * (1 / 1000 : ℝ) ^ n)) ((10 : ℝ) ^ 7) ≤
      8 * coherenceError (ball 0 1) c L (d.limitMap hF a) s ((10 : ℝ) ^ 8) := by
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
  obtain ⟨hbx, hcx⟩ := d.active_center_bounds_at_limitMap hF hsmall n a hx hb hactive
  have hcb : c b ≤ t := (d.center_mem n b hb).2
  change 2 * t ≤ s at hslo
  change s ≤ 3 * t at hshi
  change dist b (d.limitMap hF a) < t / 200 at hbx
  change c (d.limitMap hF a) < (21 / 20 : ℝ) * t at hcx
  have h := hF.coherenceError_le_of_nearby hδ (d.center_mem n b hb).1 hx
    (r := 2 * t) (s := s) (A := (10 : ℝ) ^ 7)
    (by positivity) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  simpa only [t, show (10 : ℝ) * 10 ^ 7 = 10 ^ 8 by norm_num] using h

end Reifenberg.CutoffData
