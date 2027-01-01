/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian entropy and the sequence of round values

The analytic identification of the sequence by polar coordinates, the
recurrence from integration by parts and the limit by dominated convergence
are in the text. The strict decrease from the recurrence and a positive
limit is a theorem about real sequences. A second proof establishes
strict decrease directly for the explicit exponential of the logarithmic
Gamma expression, without any limit hypothesis. Further checks concern the
Gaussian path on a self-shrinker and the radial integral. We also
verify the translation of a measure test and deduce vanishing of the
curvature coefficient from the assumed local expansion at entropy one.
-/

open Filter Real Set
open scoped Topology

namespace RicciFlow.MeanCurvature

/-- Derivative of the difference between a logarithm and its
rational lower bound. -/
-- BEGIN READER ent_deriv
theorem ent_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ log u - 2 * (u - 1) / (u + 1))
      ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
  have ha : x + 1 ≠ 0 := by linarith
  have h := (Real.hasDerivAt_log hx.ne').sub
    ((((hasDerivAt_id' x).sub_const 1).const_mul 2).div
      ((hasDerivAt_id' x).add_const 1) ha)
  convert h using 1
  field_simp
  ring
-- END READER ent_deriv

/-- Strictness only requires a positive derivative in the interior
of the ray, even though the derivative at 1 is zero. -/
-- BEGIN READER ent_log
theorem ent_log {x : ℝ} (hx : 1 < x) : 2 * (x - 1) / (x + 1) < log x := by
  have hm : StrictMonoOn (fun u : ℝ ↦ log u - 2 * (u - 1) / (u + 1)) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro u hu
      have h : 0 < u := zero_lt_one.trans_le hu
      exact (ent_deriv h).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      rw [(ent_deriv (zero_lt_one.trans hu)).deriv]
      exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  exact sub_pos.mp (by simpa using h)
-- END READER ent_log

/-- Apply the logarithm bound with the ratio of two dimensions
two units apart. -/
-- BEGIN READER ent_positive
theorem ent_positive {x : ℝ} (hx : 0 < x) :
    0 < (log (x + 2) - log x) / 2 - 1 / (x + 1) := by
  have ha : 1 < (x + 2) / x := (lt_div_iff₀ hx).mpr (by linarith)
  have h := ent_log ha
  rw [Real.log_div (by linarith : x + 2 ≠ 0) hx.ne'] at h
  have he : 2 * ((x + 2) / x - 1) / ((x + 2) / x + 1) = 2 / (x + 1) := by
    field_simp
    ring
  rw [he, show (2 : ℝ) / (x + 1) = 2 * (1 / (x + 1)) by ring] at h
  linarith
-- END READER ent_positive

/-- Differentiate the logarithm of the quotient of the round
values in dimensions x+2 and x. -/
-- BEGIN READER ent_step
theorem ent_step {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ u / 2 * (log (u + 2) - log u) +
      log (u + 2) - log (u + 1) - 1)
      ((log (x + 2) - log x) / 2 - 1 / (x + 1)) x := by
  have h₁ := ((hasDerivAt_id' x).add_const 1).log (by linarith : x + 1 ≠ 0)
  have h₂ := ((hasDerivAt_id' x).add_const 2).log (by linarith : x + 2 ≠ 0)
  have h := (((((hasDerivAt_id' x).div_const 2).mul
    (h₂.sub (Real.hasDerivAt_log hx.ne'))).add h₂).sub h₁).sub_const 1
  convert h using 1
  simp only [Pi.sub_apply]
  field_simp
  ring
-- END READER ent_step

/-- The logarithmic two-step ratio is strictly increasing. -/
-- BEGIN READER ent_mono
theorem ent_mono :
    StrictMonoOn (fun u : ℝ ↦ u / 2 * (log (u + 2) - log u) +
      log (u + 2) - log (u + 1) - 1) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (ent_step hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi, mem_Ioi] at hx
    rw [(ent_step hx).deriv]
    exact ent_positive hx
-- END READER ent_mono

/-- Cross multiplication changes a comparison of two-step ratios
into a comparison of one-step ratios of the same parity. -/
-- BEGIN READER ent_switch
theorem ent_switch (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c / a < d / b) : b / a < d / c := by
  rw [div_lt_div_iff₀ ha hb] at h
  rw [div_lt_div_iff₀ ha hc]
  rwa [mul_comm b]
-- END READER ent_switch

/-- If each parity subsequence is strictly increasing and the
two share a limit, every term is strictly below the limit. -/
-- BEGIN READER ent_parity
theorem ent_parity (r : ℕ → ℝ) (L : ℝ) (hr : Tendsto r atTop (𝓝 L))
    (h : ∀ n, r n < r (n + 2)) (n : ℕ) : r n < L := by
  have hseq : Tendsto (fun j : ℕ ↦ n + 2 + 2 * j) atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ ↦ j) (fun _ ↦ by omega) tendsto_id
  apply (h n).trans_le
  apply ge_of_tendsto (hr.comp hseq)
  apply Eventually.of_forall
  intro j
  change r (n + 2) ≤ r (n + 2 + 2 * j)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + 2 + 2 * (j + 1) = n + 2 + 2 * j + 2 by omega]
    exact ih.trans (h _).le
-- END READER ent_parity

/-- F n represents the round value in dimension n+1. Given the
two-step polar recurrence and a positive limit, the entire sequence
is strictly decreasing, without a separate initial parity comparison. -/
-- BEGIN READER ent_decrease
theorem ent_decrease (F : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (hp : ∀ n, 0 < F n)
    (ht : Tendsto F atTop (𝓝 L))
    (he : ∀ n : ℕ, let u := (n : ℝ) + 1
      log (F (n + 2) / F n) =
        u / 2 * (log (u + 2) - log u) + log (u + 2) - log (u + 1) - 1) :
    StrictAnti F := by
  let r (n : ℕ) := F (n + 1) / F n
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := (ht.comp (tendsto_add_atTop_nat 1)).div ht hL.ne'
    rw [div_self hL.ne'] at h
    exact h
  have hi : ∀ n, r n < r (n + 2) := by
    intro n
    have h : F (n + 2) / F n < F (n + 1 + 2) / F (n + 1) := by
      apply lt_of_not_ge
      intro hbad
      have hx := Real.log_le_log (div_pos (hp _) (hp _)) hbad
      rw [he n, he (n+1)] at hx
      have h₁ : (n : ℝ) + 1 ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; positivity
      have h₂ : ((n+1 : ℕ) : ℝ) + 1 ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; positivity
      exact (not_le.mpr (ent_mono h₁ h₂ (by push_cast; linarith))) hx
    exact ent_switch _ _ _ _ (hp n) (hp (n + 1)) (hp (n + 2)) h
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (div_lt_one (hp n)).mp (ent_parity r 1 hr hi n)
-- END READER ent_decrease

/-- Once the sequence is strictly decreasing, its common limit
is strictly below every term. -/
-- BEGIN READER ent_floor
theorem ent_floor (F : ℕ → ℝ) (L : ℝ) (ht : Tendsto F atTop (𝓝 L))
    (ha : StrictAnti F) (n : ℕ) : L < F n := by
  apply lt_of_le_of_lt _ (ha (Nat.lt_succ_self n))
  exact le_of_tendsto ht ((eventually_ge_atTop (n + 1)).mono fun _ h ↦ ha.antitone h)
-- END READER ent_floor

/-- Equal pole densities force equal dimensions once the labels
are known to be strictly ordered. -/
-- BEGIN READER ent_dimension
theorem ent_dimension (F : ℕ → ℝ) (ha : StrictAnti F) (k l : ℕ) (d : ℝ)
    (hk : F k = d) (hl : F l = d) : k + 1 = l + 1 := by
  rw [ha.injective (hk.trans hl.symm)]
-- END READER ent_dimension

/-- Take the logarithmic difference of the normalizing factors.
Here A and B are the logs of the radial integrals in dimensions
k and k+2. The given relation comes from integration by parts. -/
-- BEGIN READER ent_recur
theorem ent_recur (k A B C : ℝ)
    (h : B = A + log 2 + log (k + 1)) :
    (C + (k + 2) / 2 * (log 2 + log (k + 2) - 1) - B) -
    (C + k / 2 * (log 2 + log k - 1) - A) =
    k / 2 * (log (k + 2) - log k) + log (k + 2) - log (k + 1) - 1 := by
  rw [h]
  ring
-- END READER ent_recur

/-- Shift the radial variable by the radius of the round model.
The quadratic penalty has one part independent of dimension. -/
-- BEGIN READER ent_shift
theorem ent_shift (R u : ℝ) (hR : 0 < R) :
    R ^ 2 / 2 * log ((R + u) / R) - ((R + u) ^ 2 - R ^ 2) / 4 =
      R ^ 2 / 2 * (log (1 + u / R) - u / R) - u ^ 2 / 4 := by
  rw [add_div, div_self hR.ne']
  field_simp
  ring
-- END READER ent_shift

/-- A common integrable envelope for all the translated profiles
in their nonzero region. -/
-- BEGIN READER ent_profile
theorem ent_profile (R u : ℝ) (hR : 0 < R) (hu : -R < u) :
    exp (R ^ 2 / 2 * (log (1 + u / R) - u / R) - u ^ 2 / 4) ≤
      exp (-(u ^ 2) / 4) := by
  have h : 0 < 1 + u / R := by
    have hi : -1 < u / R := (lt_div_iff₀ hR).mpr (by linarith)
    linarith
  have hb := Real.log_le_sub_one_of_pos h
  have hl : log (1 + u / R) - u / R ≤ 0 := by linarith
  apply Real.exp_le_exp.mpr
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ R ^ 2 / 2 by positivity) hl]
-- END READER ent_profile

/-- The normal component of the shrinker defect along a path of
shifted centers and positive variances. -/
-- BEGIN READER ent_defect
theorem ent_defect (x y a s : ℝ) (ht : 0 < 1 + a * s ^ 2) :
    -s * x / 2 + (s * x - s ^ 2 * y) / (2 * (1 + a * s ^ 2)) =
      -(s ^ 2) * (y + a * s * x) / (2 * (1 + a * s ^ 2)) := by
  have hn : 2 * (1 + a * s ^ 2) ≠ 0 := mul_ne_zero (by norm_num) ht.ne'
  apply (eq_div_iff hn).2
  rw [add_mul, div_mul_cancel₀ _ hn]
  ring
-- END READER ent_defect

/-- Two parameters suffice to distinguish the translation and
dilation contributions to equality. -/
-- BEGIN READER ent_separate
theorem ent_separate (y b s t : ℝ) (hst : s ≠ t)
    (hs : y + s * b = 0) (ht : y + t * b = 0) : y = 0 ∧ b = 0 := by
  have h : (s - t) * b = 0 := by linarith
  have hb := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hst)
  exact ⟨by simpa [hb] using hs, hb⟩
-- END READER ent_separate

/-- Taking a supremum preserves a comparison even if the
earlier test corresponding to a later one has a different scale. -/
-- BEGIN READER ent_sup
theorem ent_sup {ι : Type*} [Nonempty ι] (F G : ι → ℝ) (p : ι → ι)
    (h : ∀ i, F i ≤ G (p i)) (hg : BddAbove (Set.range G)) :
    (⨆ i, F i) ≤ ⨆ i, G i := by
  exact ciSup_le fun i ↦ (h i).trans (le_ciSup hg (p i))
-- END READER ent_sup

open MeasureTheory
open scoped ENNReal

/-- Translating a measure by minus the displacement is equivalent to adding
the displacement to the testing center. This includes Gaussian kernels. -/
-- BEGIN READER ent_translate
theorem ent_translate {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (μ : Measure E) (K : E → ℝ≥0∞) (p v : E) :
    (∫⁻ x, K (x - p) ∂μ.map (fun x => x - v)) =
      ∫⁻ x, K (x - (p + v)) ∂μ := by
  rw [(measurableEmbedding_subRight v).lintegral_map]
  apply lintegral_congr
  intro x
  rw [sub_sub, add_comm v p]
-- END READER ent_translate

/-- A measure dominates a patch measure. Suppose all normalized tests of
the full measure are bounded by one. If translating the patch by minus
the squared scale times H gives linear coefficient A/2 at the fixed center,
then nonnegative A vanishes. The expansion is a hypothesis. -/
-- BEGIN READER ent_flat
theorem ent_flat {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd E] (μ ν : Measure E)
    (K : ℝ → E → ℝ≥0∞) (p H : E) (A : ℝ) (ha : 0 ≤ A) (hpatch : ν ≤ μ)
    (hbound : ∀ s : ℝ, 0 < s → ∀ y : E, (∫⁻ x, K s (x - y) ∂μ) ≤ 1)
    (hexp : Tendsto (fun s : ℝ =>
      ((∫⁻ x, K s (x - p) ∂ν.map (fun x => x - s • H)).toReal - 1) / s)
      (𝓝[>] 0) (𝓝 (A / 2))) : A = 0 := by
  have hle : A / 2 ≤ 0 := by
    apply le_of_tendsto hexp
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [ent_translate]
    have h : (∫⁻ x, K s (x - (p + s • H)) ∂ν) ≤ 1 :=
      (lintegral_mono' hpatch (le_refl _)).trans (hbound s hs' _)
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top h
    rw [ENNReal.toReal_one] at hreal
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hreal) hs'.le
  linarith
-- END READER ent_flat

/-- The upper bound on one step needs only midpoint convexity
of log Gamma, the Gamma recurrence and log t ≤ t - 1. -/
-- BEGIN READER ent_cap
theorem ent_cap (C x : ℝ) (hx : 0 < x) :
    (C + (x + 1) / 2 * (log ((x + 1) / 2) - 1) - log (Gamma ((x + 1 + 1) / 2))) -
    (C + x / 2 * (log (x / 2) - 1) - log (Gamma ((x + 1) / 2))) ≤ 1 / (2 * x) := by
  have h : 0 < x / 2 := by positivity
  have h' : 0 < x / 2 + 1 := by positivity
  have hm := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr h) (mem_Ioi.mpr h')
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at hm
  rw [show 1/2 * (x/2) + 1/2 * (x/2 + 1) = (x + 1)/2 by ring] at hm
  have he : log (Gamma (x / 2 + 1)) = log (x / 2) + log (Gamma (x / 2)) := by
    rw [Gamma_add_one h.ne', log_mul h.ne' (Gamma_pos_of_pos h).ne']
  have hp : 0 < (x + 1) / 2 := by positivity
  have hl := log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div hp.ne' h.ne', show (x + 1) / 2 / (x / 2) - 1 = 1 / x by
    field_simp
    ring] at hl
  have hb := mul_le_mul_of_nonneg_left hl hp.le
  rw [show (x + 1) / 2 * (1 / x) = 1 / 2 + 1 / (2 * x) by
    field_simp] at hb
  rw [show (x + 1 + 1) / 2 = x / 2 + 1 by ring]
  linarith only [hm, he, hb]
-- END READER ent_cap

/-- Two steps in the dimension give one full Gamma step. -/
-- BEGIN READER ent_gamma
theorem ent_gamma (C x : ℝ) (hx : 0 < x) :
    (C + (x + 2) / 2 * (log ((x + 2) / 2) - 1) - log (Gamma ((x + 2 + 1) / 2))) -
    (C + x / 2 * (log (x / 2) - 1) - log (Gamma ((x + 1) / 2))) =
    x / 2 * (log (x + 2) - log x) + log (x + 2) - log (x + 1) - 1 := by
  have hp : 0 < (x + 1) / 2 := by positivity
  rw [show (x + 2 + 1) / 2 = (x + 1) / 2 + 1 by ring, Gamma_add_one hp.ne',
    log_mul hp.ne' (Gamma_pos_of_pos hp).ne', log_div (by positivity : x + 1 ≠ 0) two_ne_zero,
    log_div (by positivity : x + 2 ≠ 0) two_ne_zero, log_div hx.ne' two_ne_zero]
  ring
-- END READER ent_gamma

/-- Increasing two-step differences and a vanishing upper bound
for the one-step differences suffice. No limit of the values is assumed. -/
-- BEGIN READER ent_barrier
theorem ent_barrier (f : ℝ → ℝ)
    (hs : ∀ x : ℝ, 0 < x → f (x + 2) - f x =
      x / 2 * (log (x + 2) - log x) + log (x + 2) - log (x + 1) - 1)
    (hu : ∀ x : ℝ, 0 < x → f (x + 1) - f x ≤ 1 / (2 * x))
    (x : ℝ) (hx : 0 < x) : f (x + 1) < f x := by
  let D (t : ℝ) := f (t + 1) - f t
  have hm : ∀ t : ℝ, 0 < t → D t < D (t + 2) := by
    intro t ht
    have ht' : 0 < t + 1 := by positivity
    have h : f (t + 2) - f t < f (t + 1 + 2) - f (t + 1) := by
      rw [hs t ht, hs (t + 1) ht']
      exact ent_mono (mem_Ioi.mpr ht) (mem_Ioi.mpr ht') (by linarith)
    dsimp [D]
    rw [show t + 2 + 1 = t + 1 + 2 by ring]
    linarith only [h]
  have hle (y : ℝ) (hy : 0 < y) : D y ≤ 0 := by
    by_contra! hy'
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / D y)
    have hseq (k : ℕ) : D y ≤ D (y + 2 * k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show y + 2 * (↑(k + 1) : ℝ) = y + 2 * k + 2 by push_cast; ring]
        exact ih.trans (hm _ (by positivity)).le
    have hb := (hseq n).trans (hu _ (by positivity))
    have hlt : 1 / D y < 2 * (y + 2 * n) := hn.trans (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
    have h₁ := (div_lt_iff₀ hy').mp hlt
    have h₂ := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (y + 2 * n))).mp hb
    rw [mul_comm (2 * (y + 2 * (n : ℝ)))] at h₁
    exact (not_lt.mpr h₂) h₁
  exact sub_neg.mp ((hm x hx).trans_le (hle _ (by positivity)))
-- END READER ent_barrier

/-- Strict ordering of the explicit Gamma expression for round
entropy, from dimension one onward. No integral or limit is a hypothesis. -/
-- BEGIN READER ent_round
theorem ent_round :
    StrictAnti (fun n : ℕ ↦
      let x := (n : ℝ) + 1
      exp (log (2 * √π) + x / 2 * (log (x / 2) - 1) - log (Gamma ((x + 1) / 2)))) := by
  let C := log (2 * √π)
  let f (x : ℝ) := C + x / 2 * (log (x / 2) - 1) - log (Gamma ((x + 1) / 2))
  apply strictAnti_nat_of_succ_lt
  intro n
  apply Real.exp_lt_exp.mpr
  change f ((↑(n + 1) : ℝ) + 1) < f ((n : ℝ) + 1)
  rw [Nat.cast_add, Nat.cast_one]
  exact ent_barrier f (ent_gamma C) (ent_cap C) _ (by positivity)
-- END READER ent_round

end RicciFlow.MeanCurvature
