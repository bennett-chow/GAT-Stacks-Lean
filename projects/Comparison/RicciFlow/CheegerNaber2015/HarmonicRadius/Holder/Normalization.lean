/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.Quotient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Selection and normalization of diverging first-jet Hölder seminorms -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure FirstJetNormalization (u : ℕ → E → ℝ) (S : Set E) (α : ℝ≥0) where
  index : ℕ → ℕ
  center : ℕ → E
  direction : ℕ → E
  radius : ℕ → ℝ
  factor : ℕ → ℝ
  center_mem : ∀ s, center s ∈ S
  direction_norm : ∀ s, ‖direction s‖ = 1
  radius_pos : ∀ s, 0 < radius s
  radius_zero : Tendsto radius atTop (𝓝 0)
  factor_pos : ∀ s, 0 < factor s
  source_zero : Tendsto (fun s => factor s * radius s) atTop (𝓝 0)
  normalized : ∀ s, HolderWith 1 α (fderiv ℝ (firstJetBlowup (u (index s))
    (center s) (radius s) (factor s)))
  oscillation : ∀ s, 1 / 2 < ‖fderiv ℝ (firstJetBlowup (u (index s))
    (center s) (radius s) (factor s)) (direction s)‖

theorem exists_firstJetNormalization {u : ℕ → E → ℝ} {S : Set E} (hS : IsCompact S)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (hs : ∀ s, tsupport (u s) ⊆ S)
    {J : ℝ} (hJ : ∀ s x, ‖fderiv ℝ (u s) x‖ ≤ J) {α : ℝ≥0} (hα : α < 1)
    (hM : ¬ BddAbove (range fun s => holderSeminorm (fderiv ℝ (u s)) α)) :
    Nonempty (FirstJetNormalization u S α) := by
  let M (s : ℕ) := holderSeminorm (fderiv ℝ (u s)) α
  have hchoose (s : ℕ) : ∃ j, (s : ℝ) + 1 < M j := by
    by_contra! h
    exact hM ⟨(s : ℝ) + 1, fun _ ⟨j, hj⟩ => hj ▸ h j⟩
  choose j hj using hchoose
  have hMpos (s) : 0 < M (j s) := (by positivity : 0 < (s : ℝ) + 1).trans (hj s)
  have hMt : Tendsto (M ∘ j) atTop atTop :=
    tendsto_atTop_mono (fun s => (by linarith [hj s] : (s : ℝ) ≤ M (j s)))
      tendsto_natCast_atTop_atTop
  choose x hx y hne hpair using fun s => exists_half_holderQuotient (hMpos s)
  let r s := dist (x s) (y s)
  have hr s : 0 < r s := dist_pos.mpr (hne s)
  have hH s := exists_holder_fderiv_of_smooth_compact (hu s)
    (hS.of_isClosed_subset (isClosed_tsupport _) (hs s)) hα.le
  have hp s := Real.rpow_pos_of_pos (hr s) (α : ℝ)
  have hn s : M (j s) / 2 * (r s) ^ (α : ℝ) <
      dist (fderiv ℝ (u (j s)) (x s)) (fderiv ℝ (u (j s)) (y s)) :=
    (lt_div_iff₀ (hp s)).1 (hpair s)
  have hb s : M (j s) * (r s) ^ (α : ℝ) ≤ 4 * J := by
    have hdist := dist_le_norm_add_norm (fderiv ℝ (u (j s)) (x s)) (fderiv ℝ (u (j s)) (y s))
    linarith [hn s, hJ (j s) (x s), hJ (j s) (y s)]
  have hrt : Tendsto r atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' := Real.rpow_pos_of_pos hε (α : ℝ)
    filter_upwards [hMt.eventually_gt_atTop (4 * J / ε ^ (α : ℝ))] with s hs'
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr s)]
    by_contra! hge
    have H := Real.rpow_le_rpow hε.le hge α.coe_nonneg
    have hh := (div_lt_iff₀ hε').1 hs'
    exact (not_lt_of_ge (hb s)) (hh.trans_le (mul_le_mul_of_nonneg_left H (hMpos s).le))
  let q s := (M (j s) * (r s) ^ (α : ℝ))⁻¹
  have hq s : 0 < q s := inv_pos.mpr (mul_pos (hMpos s) (hp s))
  have hqt : Tendsto (fun s => q s * r s) atTop (𝓝 0) := by
    have hex : 0 < 1 - (α : ℝ) := sub_pos.mpr (by exact_mod_cast hα)
    have hpow := hrt.rpow_const (p := 1 - (α : ℝ)) (Or.inr hex.le)
    rw [Real.zero_rpow hex.ne'] at hpow
    have hm := hMt.inv_tendsto_atTop.mul hpow
    rw [zero_mul] at hm
    apply hm.congr' (Eventually.of_forall fun s => ?_)
    change (M (j s))⁻¹ * r s ^ (1 - (α : ℝ)) = _
    rw [Real.rpow_sub (hr s), Real.rpow_one]
    simp only [q, mul_inv_rev]
    ring
  let z s := (r s)⁻¹ • (y s - x s)
  have hz s : ‖z s‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr s), ← dist_eq_norm, dist_comm]
    exact inv_mul_cancel₀ (hr s).ne'
  have hzy s : zoom (x s) (r s) (z s) = y s := by simp [zoom, z, smul_smul, (hr s).ne']
  let w s := firstJetBlowup (u (j s)) (x s) (r s) (q s)
  have hD s v : fderiv ℝ (w s) v =
      q s • (fderiv ℝ (u (j s)) (zoom (x s) (r s) v) - fderiv ℝ (u (j s)) (x s)) :=
    fderiv_firstJetBlowup _ (hr s).ne' _ _ ((hu _).differentiable (by simp) _)
  refine ⟨⟨j, x, z, r, q, fun s => hs _ (tsupport_fderiv_subset ℝ (hx s)), hz, hr, hrt,
    hq, hqt, ?_, ?_⟩⟩
  · intro s
    obtain ⟨C, hC⟩ := hH (j s)
    apply holderWith_iff_dist_bound.mpr
    intro v v'
    change dist (fderiv ℝ (w s) v) (fderiv ℝ (w s) v') ≤ _
    rw [hD, hD, dist_smul₀, Real.norm_eq_abs, abs_of_pos (hq s), dist_sub_right]
    have hh := dist_le_holderSeminorm_mul hC (zoom (x s) (r s) v) (zoom (x s) (r s) v')
    change _ ≤ M (j s) * _ at hh
    simp only [zoom, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos (hr s),
      Real.mul_rpow (hr s).le dist_nonneg] at hh
    refine (mul_le_mul_of_nonneg_left hh (hq s).le).trans ?_
    simp only [NNReal.coe_one, one_mul, q, ← mul_assoc, inv_mul_cancel_left₀
      (mul_pos (hMpos s) (hp s)).ne', le_refl]
  · intro s
    change 1 / 2 < ‖fderiv ℝ (w s) (z s)‖
    rw [hD, hzy, norm_smul, Real.norm_eq_abs, abs_of_pos (hq s), ← dist_eq_norm, dist_comm]
    rw [show q s = (M (j s) * r s ^ (α : ℝ))⁻¹ from rfl, inv_mul_eq_div]
    apply (lt_div_iff₀ (mul_pos (hMpos s) (hp s))).2
    linarith [hn s]

end DifferentialGeometry.HarmonicRadius
