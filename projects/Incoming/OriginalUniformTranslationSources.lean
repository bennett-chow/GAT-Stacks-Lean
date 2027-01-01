/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeUniformTranslation
import OriginalDiscInputsSources

/-! # An inverse radius bound for the same chart law -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

universe uE uV uW

/-- Preserve all three estimates and choose a constant before
every observable and every positive radius. -/
def nativeLipschitzLawContract : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    ∃ (π : Measure E) (C L : ℝ), nativeDiscLaw ρ π C ∧
      nativeChartEstimates.{uE, uV, uW} ρ π ∧ 0 < L ∧
      ∀ (u : E → ℝ) (M t : ℝ), Measurable u → 0 ≤ M → (∀ x, |u x| ≤ M) → 0 < t →
        let P := fun x => ∫ w, u (x + t • w) ∂π
        (∀ x, |P x| ≤ M) ∧
        ∀ x y, |P x - P y| ≤ L * M / t * dist x y

open Metric

private theorem translate_integral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (π : Measure E) (x : E) {g : E → ℝ} (hg : Measurable g) :
    (∫ w, g w ∂π.map (fun a => x + a)) = ∫ w, g (x + w) ∂π :=
  integral_map (continuous_const.add continuous_id).measurable.aemeasurable hg.aestronglyMeasurable

private theorem unit_translations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (ρ π : Measure E) (C : ℝ) (hπ : nativeDiscLaw ρ π C) :
    let μ := ρ.restrict (Metric.ball 0 3)
    ∃ L : ℝ, 0 < L ∧ ∀ g : E → ℝ, Measurable g → Integrable g μ →
      ∀ d : E, ‖d‖ ≤ 1 →
        |(∫ w, g (d + w) ∂π) - ∫ w, g w ∂π| ≤ L * (∫ w, |g w| ∂μ) * ‖d‖ := by
  intro μ
  let T := fun d : E => π.map (fun w => d + w)
  let K := closedBall (0 : E) 1
  have hdom (d) (hd : d ∈ K) : T d ≤ ENNReal.ofReal C • μ := by
    have h := hπ.2.2.2.2.2.1 d 1 one_ne_zero
    simp only [one_smul, norm_one, one_pow, inv_one, one_mul] at h
    apply h.trans
    have hsub : Metric.ball d 1 ⊆ Metric.ball (0 : E) 3 := by
      intro z hz
      exact mem_ball.mpr ((dist_triangle z d 0).trans_lt
        (by linarith only [mem_ball.mp hz, mem_closedBall.mp hd]))
    intro X
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_right (Measure.restrict_mono hsub le_rfl X) _
  have htest (g : E → ℝ) (hg : Measurable g) (hi : Integrable g μ) :
      ∃ L : ℝ≥0, LipschitzOnWith L (fun x => ∫ w, g w ∂T x) K := by
    have hs := (hπ.2.2.2.2.2.2 0 3 (fun _ => 1) analyticOnNhd_const
      ⟨0, mem_ball_self (by norm_num), one_ne_zero⟩).1 g hg hi
    have hc : ContDiffOn ℝ ∞ (fun d => ∫ w, g w ∂T d) K := by
      have he : (fun d => ∫ w, g w ∂T d) = fun d => ∫ w, g (d + (1 : ℂ) • w) ∂π := by
        funext d
        simpa only [one_smul] using translate_integral π d hg
      rw [he]
      apply hs.comp (f := fun d => (d, (1 : ℂ))) (by fun_prop)
      intro d hd
      refine ⟨one_ne_zero, ?_⟩
      change dist d 0 + ‖(1 : ℂ)‖ < 3
      rw [norm_one]
      linarith only [mem_closedBall.mp hd]
    exact hc.exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨L, hL, hl⟩ := native_uniform_translation μ T K C hdom htest
  refine ⟨L, hL, fun g hg hi d hd => ?_⟩
  have h := hl g hi d (mem_closedBall_zero_iff.mpr hd) 0 (mem_closedBall_self zero_le_one)
  unfold T at h
  rw [translate_integral π d hg, translate_integral π 0 hg] at h
  simpa only [zero_add, dist_zero_right] using h

/-- Rescale the observable, leaving the operators fixed. For
larger separations just use the two probability bounds. -/
theorem native_lipschitz_law : nativeLipschitzLawContract.{uE, uV, uW} := by
  intro E _ _ _ _ _ ρ _
  obtain ⟨π, C, hπ, he⟩ := native_chart_estimates.{uE, uV, uW} ρ
  have hp : IsProbabilityMeasure π := hπ.2.1
  let μ := ρ.restrict (Metric.ball 0 3)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨L, hL, hl⟩ := unit_translations ρ π C hπ
  let B := max 2 (L * μ.real univ)
  have hB : 2 ≤ B := le_max_left _ _
  refine ⟨π, C, B, hπ, he, by linarith, ?_⟩
  intro u M t hu hM hm ht P
  have hb (x) : |P x| ≤ M := by
    have h := norm_integral_le_of_norm_le_const (μ := π) (f := fun w => u (x + t • w))
      (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (hm _))
    simpa [Real.norm_eq_abs, P] using h
  refine ⟨hb, ?_⟩
  intro x y
  by_cases hxy : dist x y ≤ t
  · let d := t⁻¹ • (x - y)
    let g := fun w : E => u (y + t • w)
    have hd : ‖d‖ = dist x y / t := by
      unfold d
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
        ← dist_eq_norm, div_eq_inv_mul]
    have hg : Measurable g := by unfold g; fun_prop
    have hgM : ∀ᵐ w ∂μ, ‖g w‖ ≤ M := ae_of_all _ fun w =>
      (Real.norm_eq_abs _).trans_le (hm _)
    have hi := Integrable.of_bound hg.aestronglyMeasurable M hgM
    have ha : (∫ w, |g w| ∂μ) ≤ M * μ.real univ := by
      apply (le_abs_self _).trans
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le_const (f := fun w => |g w|)
          (hgM.mono fun w hw => by simpa [Real.norm_eq_abs] using hw)
    have h := hl g hg hi d (hd.trans_le ((div_le_one ht).mpr hxy))
    have hf (w : E) : g (d + w) = u (x + t • w) := by
      unfold g d
      rw [smul_add, smul_inv_smul₀ ht.ne']
      congr 1
      abel
    simp only [hf, hd] at h
    refine h.trans ?_
    calc
      _ ≤ L * (M * μ.real univ) * (dist x y / t) := by gcongr
      _ = L * μ.real univ * M / t * dist x y := by ring
      _ ≤ B * M / t * dist x y := by gcongr; exact le_max_right _ _
  · calc
      _ ≤ |P x| + |P y| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hb x, hb y]
      _ ≤ B * M := mul_le_mul_of_nonneg_right hB hM
      _ = B * M / t * t := (div_mul_cancel₀ _ ht.ne').symm
      _ ≤ B * M / t * dist x y :=
        mul_le_mul_of_nonneg_left (not_le.mp hxy).le
          (div_nonneg (mul_nonneg (by linarith) hM) ht.le)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_lipschitz_law))

end DifferentialGeometry.PDE.RicciFlow
end
