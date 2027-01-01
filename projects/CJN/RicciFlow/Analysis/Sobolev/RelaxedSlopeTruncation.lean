/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeLevelSets

/-!
# Truncation and lattice calculus for canonical relaxed slopes

Strong locality identifies the actual canonical slopes of absolute values,
positive parts, maxima and minima. The finite-energy domain is closed under
these operations. The pointwise max/min formulas give the exact lattice energy
identity; this does not assert the parallelogram law or quadraticity.
No finite total measure assumption is used.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

private theorem abs_lipschitz : LipschitzWith 1 (abs : ℝ → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y

omit [ProperSpace X] [Nonempty X] in
theorem minimalRelaxedSlope_neg {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    minimalRelaxedSlope (-u) (by simpa using cheegerEnergy_smul_ne_top hu (-1)) =
      minimalRelaxedSlope u hu := by
  simpa only [neg_smul, one_smul, abs_neg, abs_one] using
    minimalRelaxedSlope_const_smul u hu (-1)

omit [MetricSpace X] [ProperSpace X] [Nonempty X] [BorelSpace X] in
private theorem compLp_abs_eq {μ : Measure X} (u : Lp ℝ 2 μ) :
    abs_lipschitz.compLp (abs_zero : |(0 : ℝ)| = 0) u = |u| := by
  apply Lp.ext
  exact (abs_lipschitz.coeFn_compLp (abs_zero : |(0 : ℝ)| = 0) u).trans (Lp.coeFn_abs u).symm

omit [ProperSpace X] [Nonempty X] in
theorem cheegerEnergy_abs_ne_top {μ : Measure X} {u : Lp ℝ 2 μ}
    (hu : cheegerEnergy μ u ≠ ∞) : cheegerEnergy μ |u| ≠ ∞ := by
  have h := ((minimalRelaxedSlope_spec u hu).1.compLp abs_lipschitz abs_zero).cheegerEnergy_ne_top
  rwa [compLp_abs_eq] at h

theorem minimalRelaxedSlope_abs {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    minimalRelaxedSlope |u| (cheegerEnergy_abs_ne_top hu) = minimalRelaxedSlope u hu := by
  have hv := cheegerEnergy_abs_ne_top hu
  have hn : cheegerEnergy μ (-u) ≠ ∞ := by simpa using cheegerEnergy_smul_ne_top hu (-1)
  apply Lp.ext
  filter_upwards [minimalRelaxedSlope_locality |u| u hv hu,
    minimalRelaxedSlope_locality |u| (-u) hv hn, Lp.coeFn_abs u, Lp.coeFn_neg u]
      with x hp hn' hvx hnx
  by_cases hx : 0 ≤ u x
  · exact hp (hvx.trans (abs_of_nonneg hx))
  · have he : |u| x = (-u) x := by rw [hvx, hnx, Pi.neg_apply, abs_of_neg (lt_of_not_ge hx)]
    have hh := hn' he
    rw [minimalRelaxedSlope_neg u hu] at hh
    exact hh

omit [ProperSpace X] [Nonempty X] in
theorem cheegerEnergy_posPart_ne_top {μ : Measure X} {u : Lp ℝ 2 μ}
    (hu : cheegerEnergy μ u ≠ ∞) : cheegerEnergy μ (Lp.posPart u) ≠ ∞ :=
  ((minimalRelaxedSlope_spec u hu).1.compLp
    Lp.lipschitzWith_pos_part (max_self 0)).cheegerEnergy_ne_top


theorem minimalRelaxedSlope_posPart {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    ∀ᵐ x ∂μ, minimalRelaxedSlope (Lp.posPart u) (cheegerEnergy_posPart_ne_top hu) x =
      if 0 < u x then minimalRelaxedSlope u hu x else 0 := by
  classical
  have hv := cheegerEnergy_posPart_ne_top hu
  filter_upwards [minimalRelaxedSlope_locality (Lp.posPart u) u hv hu,
    minimalRelaxedSlope_eq_zero_on_level (Lp.posPart u) hv 0, Lp.coeFn_posPart u]
      with x hx hz he
  by_cases hp : 0 < u x
  · simp only [hp, ↓reduceIte]
    exact hx (he.trans (max_eq_left hp.le))
  · simp only [hp, ↓reduceIte]
    exact hz (he.trans (max_eq_right (le_of_not_gt hp)))


omit [ProperSpace X] [Nonempty X] in
theorem cheegerEnergy_sup_ne_top {μ : Measure X} {u v : Lp ℝ 2 μ}
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    cheegerEnergy μ (u ⊔ v) ≠ ∞ := by
  have hd := ((minimalRelaxedSlope_spec v hv).1.sub
    (minimalRelaxedSlope_spec u hu).1).cheegerEnergy_ne_top
  have hh := cheegerEnergy_add_ne_top hu (cheegerEnergy_posPart_ne_top hd)
  have he : u + Lp.posPart (v-u) = u ⊔ v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u (Lp.posPart (v-u)), Lp.coeFn_posPart (v-u),
      Lp.coeFn_sub v u, Lp.coeFn_sup u v] with x ha hp hd hs
    rw [ha, Pi.add_apply, hp, hd, Pi.sub_apply, hs, Pi.sup_apply]
    change u x + max (v x - u x) 0 = max (u x) (v x)
    by_cases h : u x ≤ v x
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), max_eq_left (le_of_not_ge h), add_zero]
  rwa [he] at hh

omit [ProperSpace X] [Nonempty X] in
theorem cheegerEnergy_inf_ne_top {μ : Measure X} {u v : Lp ℝ 2 μ}
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    cheegerEnergy μ (u ⊓ v) ≠ ∞ := by
  have hs := cheegerEnergy_sup_ne_top hu hv
  have hh := ((minimalRelaxedSlope_spec (u+v) (cheegerEnergy_add_ne_top hu hv)).1.sub
    (minimalRelaxedSlope_spec (u ⊔ v) hs).1).cheegerEnergy_ne_top
  have he : u + v - (u ⊔ v) = u ⊓ v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (u+v) (u ⊔ v), Lp.coeFn_add u v,
      Lp.coeFn_sup u v, Lp.coeFn_inf u v] with x hd ha hs hi
    rw [hd, Pi.sub_apply, ha, Pi.add_apply, hs, Pi.sup_apply, hi, Pi.inf_apply]
    change u x + v x - max (u x) (v x) = min (u x) (v x)
    by_cases h : u x ≤ v x
    · rw [max_eq_right h, min_eq_left h, add_sub_cancel_right]
    · rw [max_eq_left (le_of_not_ge h), min_eq_right (le_of_not_ge h), add_sub_cancel_left]
  rwa [he] at hh

theorem minimalRelaxedSlope_sup {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    ∀ᵐ x ∂μ, minimalRelaxedSlope (u ⊔ v) (cheegerEnergy_sup_ne_top hu hv) x =
      if u x ≤ v x then minimalRelaxedSlope v hv x else minimalRelaxedSlope u hu x := by
  classical
  have hs := cheegerEnergy_sup_ne_top hu hv
  filter_upwards [minimalRelaxedSlope_locality (u ⊔ v) u hs hu,
    minimalRelaxedSlope_locality (u ⊔ v) v hs hv, Lp.coeFn_sup u v] with x ha hb he
  change (u ⊔ v) x = max (u x) (v x) at he
  split_ifs with h
  · exact hb (he.trans (max_eq_right h))
  · exact ha (he.trans (max_eq_left (le_of_not_ge h)))

theorem minimalRelaxedSlope_inf {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    ∀ᵐ x ∂μ, minimalRelaxedSlope (u ⊓ v) (cheegerEnergy_inf_ne_top hu hv) x =
      if u x ≤ v x then minimalRelaxedSlope u hu x else minimalRelaxedSlope v hv x := by
  classical
  have hs := cheegerEnergy_inf_ne_top hu hv
  filter_upwards [minimalRelaxedSlope_locality (u ⊓ v) u hs hu,
    minimalRelaxedSlope_locality (u ⊓ v) v hs hv, Lp.coeFn_inf u v] with x ha hb he
  change (u ⊓ v) x = min (u x) (v x) at he
  split_ifs with h
  · exact ha (he.trans (min_eq_left h))
  · exact hb (he.trans (min_eq_right (le_of_not_ge h)))


omit [MetricSpace X] [ProperSpace X] [Nonempty X] [BorelSpace X] in
private theorem L2_norm_sq_eq_integral_sq {μ : Measure X} (u : Lp ℝ 2 μ) :
    ‖u‖^2 = ∫ x, u x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem minimalRelaxedSlope_sup_inf_norm_sq {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    ‖minimalRelaxedSlope (u ⊔ v) (cheegerEnergy_sup_ne_top hu hv)‖^2 +
      ‖minimalRelaxedSlope (u ⊓ v) (cheegerEnergy_inf_ne_top hu hv)‖^2 =
        ‖minimalRelaxedSlope u hu‖^2 + ‖minimalRelaxedSlope v hv‖^2 := by
  let A := minimalRelaxedSlope (u ⊔ v) (cheegerEnergy_sup_ne_top hu hv)
  let B := minimalRelaxedSlope (u ⊓ v) (cheegerEnergy_inf_ne_top hu hv)
  let G := minimalRelaxedSlope u hu
  let H := minimalRelaxedSlope v hv
  rw [L2_norm_sq_eq_integral_sq, L2_norm_sq_eq_integral_sq,
    L2_norm_sq_eq_integral_sq, L2_norm_sq_eq_integral_sq,
    ← integral_add (Lp.memLp A).integrable_sq (Lp.memLp B).integrable_sq,
    ← integral_add (Lp.memLp G).integrable_sq (Lp.memLp H).integrable_sq]
  apply integral_congr_ae
  filter_upwards [minimalRelaxedSlope_sup u v hu hv, minimalRelaxedSlope_inf u v hu hv]
    with x hsup hinf
  rw [hsup, hinf]
  split_ifs <;> ring

theorem cheegerEnergy_sup_add_inf {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    cheegerEnergy μ (u ⊔ v) + cheegerEnergy μ (u ⊓ v) =
      cheegerEnergy μ u + cheegerEnergy μ v := by
  rw [(minimalRelaxedSlope_spec (u ⊔ v) (cheegerEnergy_sup_ne_top hu hv)).2,
    (minimalRelaxedSlope_spec (u ⊓ v) (cheegerEnergy_inf_ne_top hu hv)).2,
    (minimalRelaxedSlope_spec u hu).2, (minimalRelaxedSlope_spec v hv).2,
    ← mul_add, ← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), minimalRelaxedSlope_sup_inf_norm_sq u v hu hv]

end MeasureTheory
