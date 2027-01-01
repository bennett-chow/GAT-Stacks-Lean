/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fubini for weighted integrals of sublevel sets

Integrating the mass of `{x | q x < t}` over `s < t ≤ r` is equivalent to
integrating each point's contribution over `max s (q x) < t ≤ r`.
The product is genuinely integrable; signed integrands are allowed.
-/
open Set Filter
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- A weighted sublevel-set integral, with the exact clipped lower endpoint. -/
theorem integral_mul_integral_sublevel {f q : α → ℝ} {g : ℝ → ℝ} {s r : ℝ}
    (hf : Integrable f μ) (hq : Measurable q) (hg : IntegrableOn g (Ioc s r)) :
    (∫ t in Ioc s r, g t * ∫ x in {x | q x < t}, f x ∂μ) =
      ∫ x, f x * (∫ t in Ioc (max s (q x)) r, g t) ∂μ := by
  let S : Set (ℝ × α) := {z | q z.2 < z.1}
  have hS : MeasurableSet S := measurableSet_lt (hq.comp measurable_snd) measurable_fst
  let F : ℝ × α → ℝ := S.indicator (fun z => g z.1 * f z.2)
  have hF : Integrable F ((volume.restrict (Ioc s r)).prod μ) :=
    (hg.mul_prod hf).indicator hS
  have ht (t : ℝ) : (fun x => F (t, x)) =
      fun x => g t * {x | q x < t}.indicator f x := by
    funext x
    by_cases hx : q x < t <;> simp [F, S, hx]
  have hx (x : α) : (fun t => F (t, x)) = fun t => f x * (Ioi (q x)).indicator g t := by
    funext t
    by_cases ht : q x < t <;> simp [F, S, ht, mul_comm]
  have hswap := integral_integral_swap (f := fun t x => F (t, x)) hF
  have hleft (t : ℝ) : (∫ x, F (t, x) ∂μ) = g t * ∫ x in {x | q x < t}, f x ∂μ := by
    rw [ht, integral_const_mul, integral_indicator (measurableSet_lt hq measurable_const)]
  simp_rw [hleft] at hswap
  rw [hswap]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (∫ t in Ioc s r, F (t, x)) = f x * ∫ t in Ioc (max s (q x)) r, g t
    rw [hx, integral_const_mul, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi (q x) ∩ Ioc s r = Ioc (max s (q x)) r := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]
      tauto
    rw [hset]

/-- Integration by parts for a power-weighted cumulative sublevel integral. -/
theorem integral_rpow_mul_integral_sublevel {f q : α → ℝ} {p s r : ℝ}
    (hf : Integrable f μ) (hq : Measurable q) (hp : 0 < p) (hs : 0 < s)
    (hsr : s ≤ r) (hqr : ∀ᵐ x ∂μ, q x ≤ r) :
    p * (∫ t in Ioc s r, t ^ (-p - 1) * ∫ x in {x | q x < t}, f x ∂μ) =
      s ^ (-p) * (∫ x in {x | q x < s}, f x ∂μ) - r ^ (-p) * (∫ x, f x ∂μ) +
        ∫ x in {x | s ≤ q x}, q x ^ (-p) * f x ∂μ := by
  let w : α → ℝ := fun x => (max s (q x)) ^ (-p)
  have hwm : Measurable w := (measurable_const.max hq).pow_const _
  have hwb (x : α) : ‖w x‖ ≤ s ^ (-p) := by
    dsimp only [w]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hs.le.trans (le_max_left _ _)) _)]
    exact Real.rpow_le_rpow_of_nonpos hs (le_max_left _ _) (by linarith)
  have hwi : Integrable (fun x => w x * f x) μ :=
    hf.bdd_mul hwm.aestronglyMeasurable (Eventually.of_forall hwb)
  have hg : IntegrableOn (fun t : ℝ => t ^ (-p - 1)) (Ioc s r) :=
    ((continuousOn_id.rpow_const (fun t (ht : t ∈ Icc s r) =>
      Or.inl (hs.trans_le ht.1).ne')).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have heval (x : α) (hx : q x ≤ r) :
      (∫ t in Ioc (max s (q x)) r, t ^ (-p - 1)) = (w x - r ^ (-p)) / p := by
    have hmax : max s (q x) ≤ r := max_le hsr hx
    have hpos : 0 < max s (q x) := hs.trans_le (le_max_left _ _)
    rw [← intervalIntegral.integral_of_le hmax, integral_rpow]
    · rw [show -p - 1 + 1 = -p by ring]
      dsimp only [w]
      ring
    · right
      refine ⟨by linarith, ?_⟩
      rw [uIcc_of_le hmax]
      exact fun hmem => (not_le_of_gt hpos) hmem.1
  have hF := integral_mul_integral_sublevel hf hq hg
  have heq : p * (∫ t in Ioc s r, t ^ (-p - 1) * ∫ x in {x | q x < t}, f x ∂μ) =
      ∫ x, w x * f x - r ^ (-p) * f x ∂μ := by
    rw [hF, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hqr] with x hx
    rw [heval x hx]
    field_simp [hp.ne']
  rw [integral_sub hwi (hf.const_mul _), integral_const_mul] at heq
  have hQ : MeasurableSet {x | q x < s} := measurableSet_lt hq measurable_const
  have hlow : (∫ x in {x | q x < s}, w x * f x ∂μ) =
      s ^ (-p) * ∫ x in {x | q x < s}, f x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hQ
    intro x hx
    dsimp only [w]
    rw [max_eq_left hx.le]
  have hupp : (∫ x in {x | q x < s}ᶜ, w x * f x ∂μ) =
      ∫ x in {x | s ≤ q x}, q x ^ (-p) * f x ∂μ := by
    have hset : {x | q x < s}ᶜ = {x | s ≤ q x} := by ext x; simp
    rw [hset]
    apply setIntegral_congr_fun (measurableSet_le measurable_const hq)
    intro x hx
    dsimp only [w]
    rw [max_eq_right hx]
  have hparts := integral_add_compl hQ hwi
  rw [hlow, hupp] at hparts
  linarith

end MeasureTheory
