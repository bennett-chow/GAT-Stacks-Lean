/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.HyperbolicMinimization
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Strict weighted moments of a nonconstant sphere-valued map

A positive continuous weight and a continuous nonconstant unit-vector-valued
map on a compact space with a finite measure positive on nonempty open sets
give a vector moment whose norm is strictly smaller than the scalar mass.
This supplies the strict coefficient inequality for hyperbolic minimization
and identifies its objective with the actual weighted integral.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace WeightedSphereMoments

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scalar mass of a continuous weight. -/
noncomputable def mass (μ : Measure X) (w : C(X, ℝ)) : ℝ :=
  ∫ x, w x ∂μ

/-- The vector moment of a weighted continuous map. -/
noncomputable def moment (μ : Measure X) (w : C(X, ℝ)) (f : C(X, V)) : V :=
  ∫ x, w x • f x ∂μ

/-- The integrated objective whose coefficients are the mass and moment. -/
noncomputable def objective (μ : Measure X) (w : C(X, ℝ)) (f : C(X, V)) (c : V) : ℝ :=
  ∫ x, w x * (Real.sqrt (1 + ‖c‖ ^ 2) - ⟪f x, c⟫_ℝ) ∂μ

variable [BorelSpace X] [CompactSpace X] [CompleteSpace V]
  (μ : Measure X) [IsFiniteMeasure μ]

private theorem integrable_weight (w : C(X, ℝ)) : Integrable w μ :=
  w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace V] in
private theorem integrable_weighted_map (w : C(X, ℝ)) (f : C(X, V)) :
    Integrable (fun x => w x • f x) μ :=
  (w.continuous.smul f.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The integral objective is exactly the numerical objective of its mass and moment. -/
theorem objective_eq (w : C(X, ℝ)) (f : C(X, V)) (c : V) :
    objective μ w f c = HyperbolicMinimization.objective (mass μ w) (moment μ w f) c := by
  have hi := integrable_weighted_map μ w f
  have he : (∫ x, w x * ⟪f x, c⟫_ℝ ∂μ) = ⟪moment μ w f, c⟫_ℝ := by
    calc
      _ = ∫ x, ⟪c, w x • f x⟫_ℝ ∂μ := integral_congr_ae
        (Filter.Eventually.of_forall fun x => by
          change w x * ⟪f x, c⟫_ℝ = ⟪c, w x • f x⟫_ℝ
          rw [real_inner_smul_right, real_inner_comm])
      _ = ⟪c, moment μ w f⟫_ℝ := integral_inner hi c
      _ = _ := real_inner_comm _ _
  have hi' : Integrable (fun x => ⟪w x • f x, c⟫_ℝ) μ := hi.inner_const c
  unfold objective HyperbolicMinimization.objective
  simp_rw [mul_sub]
  rw [integral_sub ((integrable_weight μ w).mul_const _) (by
    simpa only [real_inner_smul_left] using hi'), integral_mul_const, he]
  rfl

/-- A positive weight and a nonconstant unit-vector map have moment norm strictly
smaller than their mass, when every nonempty open set has positive measure. -/
theorem norm_moment_lt_mass [μ.IsOpenPosMeasure] (w : C(X, ℝ)) (f : C(X, V))
    (hw : ∀ x, 0 < w x) (hf : ∀ x, ‖f x‖ = 1)
    (hspread : ∃ x y, f x ≠ f y) : ‖moment μ w f‖ < mass μ w := by
  obtain ⟨x, y, hxy⟩ := hspread
  have hmass : 0 < mass μ w :=
    integral_pos_of_integrable_nonneg_nonzero w.continuous (integrable_weight μ w)
      (fun z => (hw z).le) (hw x).ne'
  by_cases hB : moment μ w f = 0
  · simpa only [hB, norm_zero] using hmass
  let v : V := ‖moment μ w f‖⁻¹ • moment μ w f
  have hnorm : ‖moment μ w f‖ ≠ 0 := norm_ne_zero_iff.2 hB
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  have hvB : ⟪v, moment μ w f⟫_ℝ = ‖moment μ w f‖ := by
    dsimp [v]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]
  have hne : ∃ z, v ≠ f z := by
    by_cases hx : v = f x
    · exact ⟨y, fun hy => hxy (hx.symm.trans hy)⟩
    · exact ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hne
  let deficit : X → ℝ := fun t => w t * (1 - ⟪v, f t⟫_ℝ)
  have hcont : Continuous deficit :=
    w.continuous.mul (continuous_const.sub (continuous_const.inner f.continuous))
  have hnonneg : 0 ≤ deficit := fun t =>
    mul_nonneg (hw t).le (sub_nonneg.2 (real_inner_le_one_of_norm_eq_one hv (hf t)))
  have hpos : 0 < deficit z :=
    mul_pos (hw z) (sub_pos.2 ((inner_lt_one_iff_real_of_norm_eq_one hv (hf z)).2 hz))
  have hdef := integral_pos_of_integrable_nonneg_nonzero (μ := μ) hcont
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hnonneg hpos.ne'
  have hi := integrable_weighted_map μ w f
  have he : (∫ t, deficit t ∂μ) = mass μ w - ‖moment μ w f‖ := by
    calc
      _ = ∫ t, w t - ⟪v, w t • f t⟫_ℝ ∂μ := integral_congr_ae
        (Filter.Eventually.of_forall fun t => by dsimp [deficit]; rw [real_inner_smul_right]; ring)
      _ = mass μ w - ⟪v, moment μ w f⟫_ℝ := by
        rw [integral_sub (integrable_weight μ w) (hi.const_inner v), integral_inner hi v]
        rfl
      _ = _ := by rw [hvB]
  rw [he] at hdef
  exact sub_pos.mp hdef

/-- The explicit minimizing parameter gives the minimum of the weighted integral. -/
theorem objective_minimizer [μ.IsOpenPosMeasure] (w : C(X, ℝ)) (f : C(X, V))
    (hw : ∀ x, 0 < w x) (hf : ∀ x, ‖f x‖ = 1)
    (hspread : ∃ x y, f x ≠ f y) :
    objective μ w f (HyperbolicMinimization.minimizer (mass μ w) (moment μ w f)) =
      Real.sqrt ((mass μ w) ^ 2 - ‖moment μ w f‖ ^ 2) := by
  rw [objective_eq]
  exact HyperbolicMinimization.objective_minimizer (norm_moment_lt_mass μ w f hw hf hspread)

/-- The weighted integral has precisely the unique global minimizer supplied by
its mass and moment. -/
theorem isMinOn_iff [μ.IsOpenPosMeasure] (w : C(X, ℝ)) (f : C(X, V))
    (hw : ∀ x, 0 < w x) (hf : ∀ x, ‖f x‖ = 1)
    (hspread : ∃ x y, f x ≠ f y) (c : V) :
    IsMinOn (objective μ w f) Set.univ c ↔
      c = HyperbolicMinimization.minimizer (mass μ w) (moment μ w f) := by
  have he : objective μ w f =
      HyperbolicMinimization.objective (mass μ w) (moment μ w f) :=
    funext (objective_eq μ w f)
  rw [he]
  exact HyperbolicMinimization.isMinOn_iff (norm_moment_lt_mass μ w f hw hf hspread)

end WeightedSphereMoments
