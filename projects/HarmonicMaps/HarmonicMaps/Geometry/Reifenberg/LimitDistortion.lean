/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.CoherenceDini
import HarmonicMaps.Geometry.Reifenberg.TrajectoryAccumulation
import Mathlib.Data.Nat.Find

/-!
# Dini distance bounds for the actual Reifenberg limit

The finite quadratic distortion is summed over disjoint geometric shells and
compared with the original ordinary coherence integral. A terminal stage is
chosen from the actual limiting pair: large separation makes the remaining
geometric tail relatively small, while small separation forces both cutoffs
positive and gives exact stopping. The original window thirteen, upper endpoint
two and maximum lower endpoint are retained.

This proves Chapter6 `eq: 6pt22 05042025` on the justified domain where both
actual terminal images lie in the original unit ball. A parameter unit-ball
condition alone does not imply that ambient condition. The provisional
fixed-set/projection construction is not used.
-/
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

omit [FiniteDimensional ℝ E] in
private theorem terminal_scale_pos_lt_two {X Y : E}
    (hx : X ∈ ball (0 : E) 1) (hy : Y ∈ ball (0 : E) 1)
    (hsep : 0 < dist X Y) :
    0 < max (dist X Y) (max (c X) (c Y)) ∧
      max (dist X Y) (max (c X) (c Y)) < 2 := by
  have hdist : dist X Y < 2 := by
    have h := dist_triangle X 0 Y
    rw [dist_comm 0 Y] at h
    have hx' : dist X 0 < 1 := hx
    have hy' : dist Y 0 < 1 := hy
    linarith
  exact ⟨hsep.trans_le (le_max_left _ _),
    max_lt hdist (max_lt (hF.cutoff_bounds X hx).2 (hF.cutoff_bounds Y hy).2)⟩

omit [FiniteDimensional ℝ E] in
private theorem terminal_cutoffs_lower_of_small_separation {X Y : E}
    (hx : X ∈ ball (0 : E) 1) (hy : Y ∈ ball (0 : E) 1)
    (hsep : 0 < dist X Y)
    (hsmallsep : dist X Y ≤ max (dist X Y) (max (c X) (c Y)) / 100) :
    (9 / 10 : ℝ) * max (dist X Y) (max (c X) (c Y)) ≤ c X ∧
      (9 / 10 : ℝ) * max (dist X Y) (max (c X) (c Y)) ≤ c Y := by
  have hmax : dist X Y ≤ max (c X) (c Y) := by
    by_contra h
    have hlt : max (c X) (c Y) < dist X Y := lt_of_not_ge h
    rw [max_eq_left hlt.le] at hsmallsep
    linarith
  rw [max_eq_right hmax] at hsmallsep ⊢
  have hLip := hF.cutoff_lipschitz.dist_le_mul X hx Y hy
  rw [Real.dist_eq] at hLip
  norm_num only [NNReal.coe_ofNat] at hLip
  have hXY : c X - c Y ≤ 10 * dist X Y := (le_abs_self _).trans hLip
  have hYX : c Y - c X ≤ 10 * dist X Y := by
    have h := (neg_le_abs (c X - c Y)).trans hLip
    linarith
  have hX : max (c X) (c Y) ≤ c X + 10 * dist X Y :=
    max_le (by linarith [dist_nonneg (x := X) (y := Y)]) (by linarith)
  have hY : max (c X) (c Y) ≤ c Y + 10 * dist X Y :=
    max_le (by linarith) (by linarith [dist_nonneg (x := X) (y := Y)])
  constructor <;> linarith

private theorem abs_dist_finiteMap_sub_terminal_dist_le
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (n : ℕ) (a a' : L 0 ((c 0 + 2) / 2)) :
    |dist (d.finiteMap hF n a) (d.finiteMap hF n a') -
        dist (d.limitMap hF a) (d.limitMap hF a')| ≤
      2 * (((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ))) *
        (2 * (1 / 1000 : ℝ) ^ n) := by
  let τ : ℝ := ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ))
  let t := 2 * (1 / 1000 : ℝ) ^ n
  have ha : dist (d.finiteMap hF n a) (d.limitMap hF a) ≤ τ * t := by
    convert d.dist_finiteMap_limitMap_le hF hsmall n a using 1
    dsimp [τ, t]
    ring_nf
  have ha' : dist (d.finiteMap hF n a') (d.limitMap hF a') ≤ τ * t := by
    convert d.dist_finiteMap_limitMap_le hF hsmall n a' using 1
    dsimp [τ, t]
    ring_nf
  have hupper := dist_triangle4 (d.finiteMap hF n a) (d.limitMap hF a)
    (d.limitMap hF a') (d.finiteMap hF n a')
  rw [dist_comm (d.limitMap hF a') (d.finiteMap hF n a')] at hupper
  have hlower := dist_triangle4 (d.limitMap hF a) (d.finiteMap hF n a)
    (d.finiteMap hF n a') (d.limitMap hF a')
  rw [dist_comm (d.limitMap hF a) (d.finiteMap hF n a)] at hlower
  change |dist (d.finiteMap hF n a) (d.finiteMap hF n a') -
    dist (d.limitMap hF a) (d.limitMap hF a')| ≤ 2 * τ * t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_terminal_stage_of_large_separation
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (a a' : L 0 ((c 0 + 2) / 2))
    (hsep : 0 < dist (d.limitMap hF a) (d.limitMap hF a'))
    (hlarge : max (dist (d.limitMap hF a) (d.limitMap hF a'))
      (max (c (d.limitMap hF a)) (c (d.limitMap hF a'))) / 100 <
        dist (d.limitMap hF a) (d.limitMap hF a')) :
    let ell := dist (d.limitMap hF a) (d.limitMap hF a')
    let d₀ := max ell (max (c (d.limitMap hF a)) (c (d.limitMap hF a')))
    ∃ N : ℕ,
      2 * (1 / 1000 : ℝ) ^ N < 100 * ell ∧
      (∀ j < N, ell ≤ (2 * (1 / 1000 : ℝ) ^ j) / 100 ∧
        d₀ ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j)) ∧
      |dist (d.finiteMap hF N a) (d.finiteMap hF N a') - ell| ≤
        200 * (((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) /
          (1 - (1 / 1000 : ℝ))) * ell := by
  classical
  let ell := dist (d.limitMap hF a) (d.limitMap hF a')
  let d₀ := max ell (max (c (d.limitMap hF a)) (c (d.limitMap hF a')))
  let τ : ℝ := ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ))
  change 0 < ell at hsep
  change d₀ / 100 < ell at hlarge
  have htend : Tendsto (fun n : ℕ => 2 * (1 / 1000 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1)).const_mul 2
  have hex : ∃ n : ℕ, 2 * (1 / 1000 : ℝ) ^ n < 100 * ell :=
    ((tendsto_order.1 htend).2 (100 * ell) (by positivity)).exists
  let N := Nat.find hex
  have hN : 2 * (1 / 1000 : ℝ) ^ N < 100 * ell := Nat.find_spec hex
  refine ⟨N, hN, ?_, ?_⟩
  · intro j hj
    have hprev : 100 * ell ≤ 2 * (1 / 1000 : ℝ) ^ j :=
      le_of_not_gt (Nat.find_min hex hj)
    constructor <;> linarith
  · have htail := d.abs_dist_finiteMap_sub_terminal_dist_le hF hsmall N a a'
    change |dist (d.finiteMap hF N a) (d.finiteMap hF N a') - ell| ≤
      2 * τ * (2 * (1 / 1000 : ℝ) ^ N) at htail
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have hm := mul_le_mul_of_nonneg_left hN.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hτ)
    change |dist (d.finiteMap hF N a) (d.finiteMap hF N a') - ell| ≤ 200 * τ * ell
    nlinarith

private theorem exists_terminal_stage_of_small_separation
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hy : d.limitMap hF a' ∈ ball (0 : E) 1)
    (hsep : 0 < dist (d.limitMap hF a) (d.limitMap hF a'))
    (hsmallsep : dist (d.limitMap hF a) (d.limitMap hF a') ≤
      max (dist (d.limitMap hF a) (d.limitMap hF a'))
        (max (c (d.limitMap hF a)) (c (d.limitMap hF a'))) / 100) :
    let ell := dist (d.limitMap hF a) (d.limitMap hF a')
    let d₀ := max ell (max (c (d.limitMap hF a)) (c (d.limitMap hF a')))
    ∃ N : ℕ,
      2 * (1 / 1000 : ℝ) ^ N ≤ (6 / 7 : ℝ) * d₀ ∧
      (∀ j < N, ell ≤ (2 * (1 / 1000 : ℝ) ^ j) / 80 ∧
        d₀ ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j)) ∧
      d.limitMap hF a = d.finiteMap hF N a ∧
      d.limitMap hF a' = d.finiteMap hF N a' := by
  classical
  let ell := dist (d.limitMap hF a) (d.limitMap hF a')
  let d₀ := max ell (max (c (d.limitMap hF a)) (c (d.limitMap hF a')))
  have hc := terminal_cutoffs_lower_of_small_separation hF hx hy hsep hsmallsep
  change (9 / 10 : ℝ) * d₀ ≤ c (d.limitMap hF a) ∧
    (9 / 10 : ℝ) * d₀ ≤ c (d.limitMap hF a') at hc
  change 0 < ell at hsep
  change ell ≤ d₀ / 100 at hsmallsep
  have hd : 0 < d₀ := hsep.trans_le (le_max_left _ _)
  have htend : Tendsto (fun n : ℕ => 2 * (1 / 1000 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1)).const_mul 2
  have hexlt : ∃ n : ℕ, 2 * (1 / 1000 : ℝ) ^ n < (6 / 7 : ℝ) * d₀ :=
    ((tendsto_order.1 htend).2 ((6 / 7 : ℝ) * d₀) (by positivity)).exists
  have hex : ∃ n : ℕ, 2 * (1 / 1000 : ℝ) ^ n ≤ (6 / 7 : ℝ) * d₀ :=
    hexlt.imp fun _ hn => hn.le
  let N := Nat.find hex
  have hN : 2 * (1 / 1000 : ℝ) ^ N ≤ (6 / 7 : ℝ) * d₀ := Nat.find_spec hex
  refine ⟨N, hN, ?_, ?_, ?_⟩
  · intro j hj
    have hprev : (6 / 7 : ℝ) * d₀ < 2 * (1 / 1000 : ℝ) ^ j :=
      lt_of_not_ge (Nat.find_min hex hj)
    constructor <;> linarith
  · exact d.limitMap_eq_finiteMap_of_scale_le_terminal_cutoff hF hsmall N a hx
      (by linarith [hc.1])
  · exact d.limitMap_eq_finiteMap_of_scale_le_terminal_cutoff hF hsmall N a' hy
      (by linarith [hc.2])

/-- The actual limit satisfies an ordinary square-error Dini distance estimate
for distinct seed inputs whose actual terminal images lie in the original ball.
The integral has the original window thirteen and exact lower/upper endpoints. -/
theorem dist_limitMap_exp_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hy : d.limitMap hF a' ∈ ball (0 : E) 1) (hne : a ≠ a') :
    let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let r := max (dist (d.limitMap hF a) (d.limitMap hF a'))
      (max (c (d.limitMap hF a)) (c (d.limitMap hF a')))
    let D := ∫ s in Icc r 2,
      (coherenceError (ball 0 1) c L (d.limitMap hF a) s ((10 : ℝ) ^ 13)).toReal ^ 2 / s
    Real.exp (-C * ((δ : ℝ) + D)) * dist (a : E) (a' : E) ≤
        dist (d.limitMap hF a) (d.limitMap hF a') ∧
      dist (d.limitMap hF a) (d.limitMap hF a') ≤
        Real.exp (C * ((δ : ℝ) + D)) * dist (a : E) (a' : E) := by
  let X := d.limitMap hF a
  let Y := d.limitMap hF a'
  let ell := dist X Y
  let r := max ell (max (c X) (c Y))
  let A : ℝ := graphBound M₁ M₂
  let K : ℝ := squashDistortionBound M₁ M₂
  let S : ℝ := 8 ^ 10 / Real.log (3 / 2 : ℝ)
  let D := ∫ s in Icc r 2,
    (coherenceError (ball 0 1) c L X s ((10 : ℝ) ^ 13)).toReal ^ 2 / s
  let θ := 200 * (A * (δ : ℝ) / (1 - (1 / 1000 : ℝ)))
  let C := 400 * A / (1 - (1 / 1000 : ℝ)) + 128 * K * S
  have hell : 0 < ell := dist_pos.mpr ((d.limitMap_injective hF hsmall).ne hne)
  have hrange := terminal_scale_pos_lt_two hF hx hy hell
  have hr : 0 < r := hrange.1
  have hcr : c X ≤ r := (le_max_left _ _).trans (le_max_right _ _)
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
  have hK : 0 ≤ K := (squashDistortionBound M₁ M₂).coe_nonneg
  have hS : 0 ≤ S := div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have hD : 0 ≤ D := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun s hs =>
    div_nonneg (sq_nonneg _) (hr.le.trans hs.1)
  have hθ : 0 ≤ θ := by dsimp [θ, A]; positivity
  have hθhalf : θ ≤ 1 / 2 := by
    have hs : A * (δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hsmall
    dsimp only [θ]
    norm_num
    nlinarith
  have hfinite (N : ℕ)
      (hnear : ∀ j < N, ell ≤ (2 * (1 / 1000 : ℝ) ^ j) / 80)
      (hscale : ∀ j < N, r ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j)) :
      Real.exp (-128 * K * S * D) * dist (a : E) (a' : E) ≤
          dist (d.finiteMap hF N a) (d.finiteMap hF N a') ∧
        dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤
          Real.exp (64 * K * S * D) * dist (a : E) (a' : E) := by
    let ρ (j : ℕ) := 2 * (2 * (1 / 1000 : ℝ) ^ j)
    have hshell (j : ℕ) (_hj : j ∈ Finset.Ico 1 N) :
        ρ j ∈ Icc (2 * (2 * (1 / 1000 : ℝ) ^ j))
          (3 * (2 * (1 / 1000 : ℝ) ^ j)) := by
      refine ⟨le_rfl, ?_⟩
      dsimp only [ρ]
      have ht : 0 < 2 * (1 / 1000 : ℝ) ^ j := by positivity
      linarith
    have hs := hF.sum_sq_coherenceError_le_integral hδ hx hr hcr (Finset.Ico 1 N) ρ
      (fun _ hj => (Finset.mem_Ico.mp hj).1)
      (fun j hj => hscale j (Finset.mem_Ico.mp hj).2) hshell
    have hp := d.dist_finiteMap_exp_bounds hF hsmall hquad N a a' hx ρ
      (fun j hj => hnear j (Finset.mem_Ico.mp hj).2) hshell
    let Q := ∑ j ∈ Finset.Ico 1 N,
      (coherenceError (ball 0 1) c L X (ρ j) ((10 : ℝ) ^ 8)).toReal ^ 2
    change Q ≤ S * D at hs
    change Real.exp (-128 * K * Q) * dist (a : E) (a' : E) ≤ _ ∧
      _ ≤ Real.exp (64 * K * Q) * dist (a : E) (a' : E) at hp
    constructor
    · apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg) hp.1
      nlinarith [mul_le_mul_of_nonneg_left hs hK]
    · apply hp.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg)
      nlinarith [mul_le_mul_of_nonneg_left hs hK]
  have hstage : ∃ N : ℕ,
      (∀ j < N, ell ≤ (2 * (1 / 1000 : ℝ) ^ j) / 80 ∧
        r ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j)) ∧
      Real.exp (-2 * θ) * ell ≤ dist (d.finiteMap hF N a) (d.finiteMap hF N a') ∧
      dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤ Real.exp (2 * θ) * ell := by
    by_cases hlarge : r / 100 < ell
    · obtain ⟨N, _hN, hprev, htail⟩ :=
        d.exists_terminal_stage_of_large_separation hF hsmall a a' hell hlarge
      change |dist (d.finiteMap hF N a) (d.finiteMap hF N a') - ell| ≤ θ * ell at htail
      have hb := Real.exp_bounds_of_abs_sub_le_mul hell.le hθ hθhalf htail
      refine ⟨N, ?_, hb.1, ?_⟩
      · intro j hj
        have hp := hprev j hj
        exact ⟨by linarith [hp.1], hp.2⟩
      · exact hb.2.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith)) hell.le)
    · obtain ⟨N, _hN, hprev, hf, hf'⟩ :=
        d.exists_terminal_stage_of_small_separation hF hsmall a a' hx hy hell
          (le_of_not_gt hlarge)
      refine ⟨N, hprev, ?_, ?_⟩
      · rw [← hf, ← hf']
        change Real.exp (-2 * θ) * ell ≤ ell
        simpa using mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (show -2 * θ ≤ 0 by linarith)) hell.le
      · rw [← hf, ← hf']
        change ell ≤ Real.exp (2 * θ) * ell
        simpa using mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (show 0 ≤ 2 * θ by linarith)) hell.le
  obtain ⟨N, hprev, htlo, hthi⟩ := hstage
  obtain ⟨hflo, hfhi⟩ := hfinite N (fun j hj => (hprev j hj).1)
    (fun j hj => (hprev j hj).2)
  have hlow : Real.exp (-2 * θ - 128 * K * S * D) * dist (a : E) (a' : E) ≤ ell := by
    calc
      _ = Real.exp (-2 * θ) *
          (Real.exp (-128 * K * S * D) * dist (a : E) (a' : E)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2 * θ) * dist (d.finiteMap hF N a) (d.finiteMap hF N a') :=
        mul_le_mul_of_nonneg_left hflo (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * θ) * (Real.exp (2 * θ) * ell) :=
        mul_le_mul_of_nonneg_left hthi (Real.exp_pos _).le
      _ = ell := by rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hhigh : ell ≤ Real.exp (2 * θ + 64 * K * S * D) * dist (a : E) (a' : E) := by
    calc
      ell = Real.exp (2 * θ) * (Real.exp (-2 * θ) * ell) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (2 * θ) * dist (d.finiteMap hF N a) (d.finiteMap hF N a') :=
        mul_le_mul_of_nonneg_left htlo (Real.exp_pos _).le
      _ ≤ Real.exp (2 * θ) *
          (Real.exp (64 * K * S * D) * dist (a : E) (a' : E)) :=
        mul_le_mul_of_nonneg_left hfhi (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring_nf
  have hcoeff : 2 * θ + 128 * K * S * D ≤ C * ((δ : ℝ) + D) := by
    have hA0 : 0 ≤ A := (graphBound M₁ M₂).coe_nonneg
    have hKS : 0 ≤ K * S := mul_nonneg hK hS
    have hAD : 0 ≤ A * D := mul_nonneg hA0 hD
    have hKSδ : 0 ≤ K * S * (δ : ℝ) := mul_nonneg hKS δ.coe_nonneg
    dsimp only [θ, C]
    norm_num
    nlinarith
  change Real.exp (-C * ((δ : ℝ) + D)) * dist (a : E) (a' : E) ≤ ell ∧
    ell ≤ Real.exp (C * ((δ : ℝ) + D)) * dist (a : E) (a' : E)
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg) hlow
    linarith
  · apply hhigh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg)
    nlinarith [mul_nonneg (mul_nonneg hK hS) hD]


end Reifenberg.CutoffData
end

open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem exists_terminal_stage_after_restart
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (m : ℕ) (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hy : d.limitMap hF a' ∈ ball (0 : E) 1)
    (hsep : 0 < dist (d.limitMap hF a) (d.limitMap hF a'))
    (hnear : 100 * dist (d.limitMap hF a) (d.limitMap hF a') <
      2 * (1 / 1000 : ℝ) ^ m)
    (hcut : (6 / 7 : ℝ) * max (dist (d.limitMap hF a) (d.limitMap hF a'))
      (max (c (d.limitMap hF a)) (c (d.limitMap hF a'))) <
        2 * (1 / 1000 : ℝ) ^ m) :
    let ell := dist (d.limitMap hF a) (d.limitMap hF a')
    let R := max ell (max (c (d.limitMap hF a)) (c (d.limitMap hF a')))
    let θ := 200 * ((graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)))
    ∃ N : ℕ, m < N ∧
      (∀ j < N, ell ≤ (2 * (1 / 1000 : ℝ) ^ j) / 80 ∧
        R ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j)) ∧
      Real.exp (-2 * θ) * ell ≤ dist (d.finiteMap hF N a) (d.finiteMap hF N a') ∧
      dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤ Real.exp (2 * θ) * ell := by
  let ell := dist (d.limitMap hF a) (d.limitMap hF a')
  let R := max ell (max (c (d.limitMap hF a)) (c (d.limitMap hF a')))
  let θ := 200 * ((graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)))
  change 0 < ell at hsep
  change 100 * ell < 2 * (1 / 1000 : ℝ) ^ m at hnear
  change (6 / 7 : ℝ) * R < 2 * (1 / 1000 : ℝ) ^ m at hcut
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθhalf : θ ≤ 1 / 2 := by
    have hs : (graphBound M₁ M₂ : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hsmall
    dsimp only [θ]
    norm_num
    nlinarith only [hs]
  have hscale {N : ℕ} (hN : N ≤ m) :
      2 * (1 / 1000 : ℝ) ^ m ≤ 2 * (1 / 1000 : ℝ) ^ N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num) hN) (by norm_num)
  dsimp only
  by_cases hlarge : R / 100 < ell
  · obtain ⟨N, hN, hprev, htail⟩ :=
      d.exists_terminal_stage_of_large_separation hF hsmall a a' hsep hlarge
    have hmN : m < N := by
      by_contra h
      have hs := hscale (le_of_not_gt h)
      exact (hnear.trans_le hs).not_ge hN.le
    change |dist (d.finiteMap hF N a) (d.finiteMap hF N a') - ell| ≤ θ * ell at htail
    have hb := Real.exp_bounds_of_abs_sub_le_mul hsep.le hθ hθhalf htail
    refine ⟨N, hmN, ?_, hb.1, ?_⟩
    · intro j hj
      have hp := hprev j hj
      exact ⟨by linarith only [hp.1, hsep], hp.2⟩
    · exact hb.2.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (show θ ≤ 2 * θ by linarith only [hθ])) hsep.le)
  · obtain ⟨N, hN, hprev, hf, hf'⟩ :=
      d.exists_terminal_stage_of_small_separation hF hsmall a a' hx hy hsep
        (le_of_not_gt hlarge)
    have hmN : m < N := by
      by_contra h
      have hs := hscale (le_of_not_gt h)
      exact (hcut.trans_le hs).not_ge hN
    refine ⟨N, hmN, hprev, ?_, ?_⟩
    · rw [← hf, ← hf']
      change Real.exp (-2 * θ) * ell ≤ ell
      simpa using mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (show -2 * θ ≤ 0 by linarith only [hθ])) hsep.le
    · rw [← hf, ← hf']
      change ell ≤ Real.exp (2 * θ) * ell
      simpa using mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (show 0 ≤ 2 * θ by linarith only [hθ])) hsep.le

/-- Local extended Dini control compares the SAME actual coarse-stage and limit
pairs. The coarse scale and cutoff margins are explicit. The two first shell
errors are paid uniformly; only subsequent shells use the local integral. -/
theorem dist_limitMap_finiteMap_local_dini_exp_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (m : ℕ) {r : ℝ} (hr : 0 < r)
    (hcoarse : 200 * r ≤ 2 * (1 / 1000 : ℝ) ^ m)
    (hcoarse_upper : 2 * (1 / 1000 : ℝ) ^ m < 200000 * r)
    (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1)
    (hy : d.limitMap hF a' ∈ ball (0 : E) 1)
    (hnear : dist (d.limitMap hF a) (d.limitMap hF a') < 2 * r)
    (hcut : c (d.limitMap hF a) ≤ 2 * (1 / 1000 : ℝ) ^ m + 20 * r)
    (hcut' : c (d.limitMap hF a') ≤ 2 * (1 / 1000 : ℝ) ^ m + 20 * r)
    (B : ℝ≥0)
    (hlevel : (∫⁻ s in Icc (c (d.limitMap hF a)) (2 * r),
      coherenceError (ball 0 1) c L (d.limitMap hF a) s ((10 : ℝ) ^ 13) ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B) :
    let E := 400 * (graphBound M₁ M₂ : ℝ) * δ / (1 - (1 / 1000 : ℝ)) +
      4096 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 +
      128 * (squashDistortionBound M₁ M₂ : ℝ) *
        (8 ^ 10 / Real.log (3 / 2 : ℝ)) * B
    Real.exp (-E) * dist (d.finiteMap hF m a) (d.finiteMap hF m a') ≤
        dist (d.limitMap hF a) (d.limitMap hF a') ∧
      dist (d.limitMap hF a) (d.limitMap hF a') ≤
        Real.exp E * dist (d.finiteMap hF m a) (d.finiteMap hF m a') := by
  by_cases haa : a = a'
  · subst a'
    simp only [dist_self, mul_zero, le_refl, and_self]
  let X := d.limitMap hF a
  let Y := d.limitMap hF a'
  let ell := dist X Y
  let R := max ell (max (c X) (c Y))
  let A : ℝ := graphBound M₁ M₂
  let K : ℝ := squashDistortionBound M₁ M₂
  let S : ℝ := 8 ^ 10 / Real.log (3 / 2 : ℝ)
  let θ := 200 * (A * (δ : ℝ) / (1 - (1 / 1000 : ℝ)))
  let Qmax := 32 * (δ : ℝ) ^ 2 + S * B
  let exponent := 400 * A * δ / (1 - (1 / 1000 : ℝ)) +
    4096 * K * (δ : ℝ) ^ 2 + 128 * K * S * B
  have hell : 0 < ell := dist_pos.mpr ((d.limitMap_injective hF hsmall).ne haa)
  have hR : R ≤ 2 * (1 / 1000 : ℝ) ^ m + 20 * r := by
    exact max_le (by change ell < 2 * r at hnear; linarith only [hnear, hcoarse, hr])
      (max_le hcut hcut')
  have hfirst : 100 * ell < 2 * (1 / 1000 : ℝ) ^ m := by
    change ell < 2 * r at hnear
    linarith only [hnear, hcoarse]
  have hsecond : (6 / 7 : ℝ) * R < 2 * (1 / 1000 : ℝ) ^ m := by
    linarith only [hR, hcoarse, hr]
  have hA : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
    unfold graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (show 0 ≤ δ from zero_le)
    have hs : (δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hd.trans hsmall
    exact hs.trans (by norm_num)
  have hK : 0 ≤ K := (squashDistortionBound M₁ M₂).coe_nonneg
  have hS : 0 ≤ S := div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have hQmax : 0 ≤ Qmax := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg hS B.coe_nonneg)
  obtain ⟨N, hmN, hprev, htlo, hthi⟩ :=
    d.exists_terminal_stage_after_restart hF hsmall m a a' hx hy hell hfirst hsecond
  have hshell_upper : 3 * (2 * (1 / 1000 : ℝ) ^ (m + 2)) ≤ 2 * r := by
    rw [pow_add]
    norm_num
    nlinarith only [hcoarse_upper, hr]
  have hcutoff (j : ℕ) (hj : j ∈ Finset.Ico m N) :
      c X ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (hprev j (Finset.mem_Ico.mp hj).2).2
  have hQ := hF.sum_sq_coherenceError_samples_le_of_lintegral_le hδ hx m N
    B hcutoff hshell_upper hlevel
  let ρ (j : ℕ) := 2 * (2 * (1 / 1000 : ℝ) ^ j)
  let Q := ∑ j ∈ Finset.Ico m N,
    (coherenceError (ball 0 1) c L X (ρ j) ((10 : ℝ) ^ 8)).toReal ^ 2
  change Q ≤ Qmax at hQ
  have hadd : m + (N - m) = N := Nat.add_sub_of_le hmN.le
  have hp := d.dist_finiteMap_segment_exp_bounds hF hsmall hquad m (N - m)
    a a' hx ρ (by
      intro j hj
      rw [hadd] at hj
      exact (hprev j (Finset.mem_Ico.mp hj).2).1) (by
      intro j _hj
      refine ⟨le_rfl, ?_⟩
      dsimp only [ρ]
      have ht : 0 < 2 * (1 / 1000 : ℝ) ^ j := by positivity
      linarith only [ht])
  dsimp only at hp
  rw [hadd] at hp
  change Real.exp (-128 * K * Q) * dist (d.finiteMap hF m a) (d.finiteMap hF m a') ≤
      dist (d.finiteMap hF N a) (d.finiteMap hF N a') ∧
    dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤
      Real.exp (64 * K * Q) * dist (d.finiteMap hF m a) (d.finiteMap hF m a') at hp
  have hflo : Real.exp (-128 * K * Qmax) *
      dist (d.finiteMap hF m a) (d.finiteMap hF m a') ≤
        dist (d.finiteMap hF N a) (d.finiteMap hF N a') := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg) hp.1
    nlinarith only [mul_le_mul_of_nonneg_left hQ hK]
  have hfhi : dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤
      Real.exp (128 * K * Qmax) * dist (d.finiteMap hF m a) (d.finiteMap hF m a') := by
    apply hp.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg)
    nlinarith only [mul_le_mul_of_nonneg_left hQ hK, mul_nonneg hK hQmax]
  have hexponent : exponent = 2 * θ + 128 * K * Qmax := by
    dsimp only [exponent, θ, Qmax]
    ring
  change Real.exp (-exponent) * dist (d.finiteMap hF m a) (d.finiteMap hF m a') ≤ ell ∧
    ell ≤ Real.exp exponent * dist (d.finiteMap hF m a) (d.finiteMap hF m a')
  change Real.exp (-2 * θ) * ell ≤ dist (d.finiteMap hF N a) (d.finiteMap hF N a') at htlo
  change dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤ Real.exp (2 * θ) * ell at hthi
  rw [hexponent]
  constructor
  · calc
      _ = Real.exp (-2 * θ) * (Real.exp (-128 * K * Qmax) *
          dist (d.finiteMap hF m a) (d.finiteMap hF m a')) := by
        rw [neg_add, Real.exp_add]
        ring_nf
      _ ≤ Real.exp (-2 * θ) * dist (d.finiteMap hF N a) (d.finiteMap hF N a') :=
        mul_le_mul_of_nonneg_left hflo (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * θ) * (Real.exp (2 * θ) * ell) :=
        mul_le_mul_of_nonneg_left hthi (Real.exp_pos _).le
      _ = ell := by rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  · calc
      ell = Real.exp (2 * θ) * (Real.exp (-2 * θ) * ell) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (2 * θ) * dist (d.finiteMap hF N a) (d.finiteMap hF N a') :=
        mul_le_mul_of_nonneg_left htlo (Real.exp_pos _).le
      _ ≤ Real.exp (2 * θ) * (Real.exp (128 * K * Qmax) *
          dist (d.finiteMap hF m a) (d.finiteMap hF m a')) :=
        mul_le_mul_of_nonneg_left hfhi (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring_nf

end Reifenberg.CutoffData
end
