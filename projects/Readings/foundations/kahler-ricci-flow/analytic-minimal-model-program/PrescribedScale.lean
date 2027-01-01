/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The volume constraint fixes the multiplier -/

open Set Filter Real
open scoped Topology

namespace MeasureTheory

variable {Z : Type*} [MeasurableSpace Z] {V μ : Measure Z} {f : Z → ℝ} {D c : ℝ}

/-- The total mass is positive, so the constant in the measure equation
is positive even if this was not given. -/
theorem prescribed_scale (pos : ∀ x, 0 < f x) (mf : Measurable f)
    (hd : 0 < D) (vol : μ.real univ = D)
    (eq : μ = (V.withDensity (fun x => ENNReal.ofReal (f x))).withDensity
      (fun _ => ENNReal.ofReal c)) :
    0 < (∫ x, f x ∂V) ∧ 0 < c ∧ c = D / (∫ x, f x ∂V) ∧
      ∀ x, c * f x / D = f x / ∫ y, f y ∂V := by
  have hm := integral_eq_lintegral_of_nonneg_ae (μ := V) (f := f)
    (Eventually.of_forall fun x => (pos x).le) mf.aestronglyMeasurable
  rw [eq, Measure.real_def, withDensity_const, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.toReal_mul,
    ← hm] at vol
  have hc : 0 < c := by
    by_contra! h
    rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, zero_mul] at vol
    exact hd.ne vol
  rw [ENNReal.toReal_ofReal hc.le] at vol
  have mass := pos_of_mul_pos_right (vol.symm ▸ hd : 0 < c * ∫ x, f x ∂V) hc.le
  refine ⟨mass, hc, (eq_div_iff mass.ne').mpr vol, fun x => ?_⟩
  rw [← vol, mul_div_mul_left _ _ hc.ne']

/-- The eigenvalues of the pulled-back form relative to the reference
metric may vanish on the exceptional divisor. Their product agrees
almost everywhere with the Jacobian. Stokes supplies the two integral
formulas for the class numbers after adding δ times the reference. -/
theorem reference_class_limits [TopologicalSpace Z] [CompactSpace Z] [OpensMeasurableSpace Z]
    [IsFiniteMeasure V] {d : ℕ} {δ D I : ℕ → ℝ} {J : Z → ℝ} {S : Z → Fin d → ℝ}
    (nz : V ≠ 0) (pos : ∀ᵐ x ∂V, 0 < J x) (jac : ∀ᵐ x ∂V, ∏ i, S x i = J x)
    (cs : Continuous S) (semi : ∀ x i, 0 ≤ S x i)
    (hp : ∀ j, 0 < δ j) (lim : Tendsto δ atTop (𝓝 0))
    (vol : ∀ j, D j = ∫ x, ∏ i, (S x i + δ j) ∂V)
    (mix : ∀ j, I j = ∫ x, (∑ i, (S x i + δ j)) / d ∂V) :
    (∀ j, 0 < D j) ∧ 0 < ∫ x, J x ∂V ∧ Tendsto D atTop (𝓝 (∫ x, J x ∂V)) ∧
      Tendsto I atTop (𝓝 (∫ x, (∑ i, S x i) / d ∂V)) := by
  let F (t : ℝ) (x : Z) := ∏ i, (S x i + t)
  let G (t : ℝ) (x : Z) := (∑ i, (S x i + t)) / d
  have cf : Continuous (Function.uncurry F) := by
    exact continuous_finsetProd _ fun i _ =>
      ((continuous_apply i).comp (cs.comp continuous_snd)).add continuous_fst
  have cg : Continuous (Function.uncurry G) := by
    exact (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (cs.comp continuous_snd)).add continuous_fst).div_const _
  have varying {f : ℝ → Z → ℝ} (c : Continuous (Function.uncurry f)) :
      Continuous (fun t => ∫ x, f t x ∂V) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := V) c isCompact_univ
  have positive (t : ℝ) (good : ∀ᵐ x ∂V, 0 < F t x) : 0 < ∫ x, F t x ∂V := by
    have ct : Continuous (F t) := cf.comp (continuous_const.prodMk continuous_id)
    have int := ct.integrable_of_hasCompactSupport (μ := V) (HasCompactSupport.of_compactSpace _)
    rw [integral_pos_iff_support_of_nonneg_ae (good.mono fun _ a => a.le) int]
    refine (Measure.measure_univ_pos.mpr nz).trans_le (measure_mono_ae ?_)
    filter_upwards [good] with x hx
    exact fun _ => hx.ne'
  have zero : F 0 =ᵐ[V] J := jac.mono fun _ eq => by simpa only [F, add_zero] using eq
  rw [← integral_congr_ae zero, show D = (fun j => ∫ x, F (δ j) x ∂V) from funext vol,
    show I = (fun j => ∫ x, G (δ j) x ∂V) from funext mix]
  refine ⟨fun j => positive _ (Eventually.of_forall fun x =>
    Finset.prod_pos fun i _ => add_pos_of_nonneg_of_pos (semi x i) (hp j)),
    positive _ ?_, ((varying cf).tendsto 0).comp lim, ?_⟩
  · filter_upwards [zero, pos] with x eq hx
    exact hx.trans_eq eq.symm
  simpa only [Function.comp_def, G, add_zero] using ((varying cg).tendsto 0).comp lim

/-- Class volumes and mixed intersections evaluated along a converging
sequence admit a common constant in the two numerical class bounds. -/
theorem reference_class_bounds {D I : ℕ → ℝ} {v i : ℝ}
    (vol : Tendsto D atTop (𝓝 v)) (hv : 0 < v) (hd : ∀ j, 0 < D j)
    (mix : Tendsto I atTop (𝓝 i)) :
    ∃ A : ℝ, 0 < A ∧ ∀ j, I j ≤ A ∧ A⁻¹ ≤ D j := by
  obtain ⟨B, hb⟩ := (vol.inv₀ hv.ne').bddAbove_range
  obtain ⟨C, hc⟩ := mix.bddAbove_range
  have ha : 0 < max B C := (inv_pos.mpr (hd 0)).trans_le
    ((hb (mem_range_self 0)).trans (le_max_left _ _))
  refine ⟨max B C, ha, fun j => ⟨(hc (mem_range_self j)).trans (le_max_right _ _),
    (inv_le_comm₀ ha (hd j)).mpr ?_⟩⟩
  exact (hb (mem_range_self j)).trans (le_max_left _ _)

end MeasureTheory
