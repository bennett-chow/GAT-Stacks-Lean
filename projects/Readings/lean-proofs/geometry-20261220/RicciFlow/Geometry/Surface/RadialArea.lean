/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Area of a union of equal disks in polar form: `B′ = L` through collisions

Fix finitely many centres `i`. Around each centre, write the area in polar coordinates
`(r, θ)` with a polar area density `J i r θ`. Here `θ` ranges over a finite measure space of
directions `μ`. Let `ρ i θ` be the radius at which the ray from centre `i` in direction `θ`
leaves the set of points for which `i` is the nearest centre. The part of the union of the open
`s`-disks that lies in the cell of `i` is `{(r, θ) : r < min s (ρ i θ)}`, so its area is

`B s = Σ_i ∫ θ, ∫ r in 0..min s (ρ i θ), J i r θ ∂μ`.

The exposed perimeter is the length of the part of the `s`-circles that lies inside the cells:

`L s = Σ_i ∫ θ, (if s < ρ i θ then J i s θ else 0) ∂μ`.

**Theorem.** Assume each `J i` is continuous and bounded and each `ρ i` is nonnegative and
measurable. Assume also that for every radius `s` in `[a, b]` the set of directions with `ρ i θ = s`
is `μ`-null, so that no arc of a cell boundary lies on an `s`-circle. Then `L` is continuous on
`[a, b]`, and `B′ = L` on `(a, b)`.

No condition on collisions (tangencies, triple points) is needed. The only input is the null
condition, which says that `min s (ρ i θ)` is differentiable in `s` for almost every `θ`. This
is the measure-theoretic half of the polar argument for disk unions in the Cohn–Vossen lesson.
Identifying `J` with the Riemannian polar density and `ρ` with the cell exit radius is
geometry. It is not done here.
-/

namespace RicciFlow.Geometry.Surface

open MeasureTheory Set

/-- Continuity of one centre's exposed perimeter at a radius where the tie set is null. -/
private lemma radialPerimeter_continuousAt (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℝ) (hρ : Measurable ρ) (J : ℝ → ℝ → ℝ) (hJ : Continuous (Function.uncurry J))
    (M : ℝ) (hM : ∀ r θ, |J r θ| ≤ M) (s₀ : ℝ) (hs₀ : μ {θ | ρ θ = s₀} = 0) :
    ContinuousAt (fun s => ∫ θ, (if s < ρ θ then J s θ else 0) ∂μ) s₀ := by
  have hJs : ∀ θ, Continuous fun s => J s θ := fun θ =>
    hJ.comp (continuous_id.prodMk continuous_const)
  refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · refine Filter.Eventually.of_forall fun s => ?_
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite (measurableSet_lt measurable_const hρ) ?_ measurable_const
    exact hJ.measurable.comp (measurable_const.prodMk measurable_id)
  · refine Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun θ => ?_
    split_ifs
    · simpa [Real.norm_eq_abs] using hM s θ
    · simpa using (abs_nonneg _).trans (hM s θ)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs₀] with θ hθ
    rcases lt_or_gt_of_ne (show ρ θ ≠ s₀ from hθ) with h | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [lt_mem_nhds h] with s hs
      simp [not_lt.2 hs.le]
    · refine ((hJs θ).continuousAt).congr ?_
      filter_upwards [gt_mem_nhds h] with s hs
      simp [hs]

/-- Derivative of one centre's polar area at a radius where the tie set is null. -/
private lemma radialArea_hasDerivAt_one (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ θ, 0 ≤ ρ θ)
    (J : ℝ → ℝ → ℝ) (hJ : Continuous (Function.uncurry J))
    (M : ℝ) (hM : ∀ r θ, |J r θ| ≤ M) (s₀ : ℝ) (hs₀ : μ {θ | ρ θ = s₀} = 0) :
    HasDerivAt (fun s => ∫ θ, (∫ r in (0 : ℝ)..min s (ρ θ), J r θ) ∂μ)
      (∫ θ, (if s₀ < ρ θ then J s₀ θ else 0) ∂μ) s₀ := by
  have hJr : ∀ θ, Continuous fun r => J r θ := fun θ =>
    hJ.comp (continuous_id.prodMk continuous_const)
  -- joint continuity of the primitive
  have hG : Continuous fun p : ℝ × ℝ => ∫ r in (0 : ℝ)..p.1, J r p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) r => J r p.2)
      (hJ.comp ((continuous_snd).prodMk (continuous_snd.comp continuous_fst))) continuous_fst
  have hmeas : ∀ s, Measurable fun θ => ∫ r in (0 : ℝ)..min s (ρ θ), J r θ := fun s =>
    hG.measurable.comp ((measurable_const.min hρ).prodMk measurable_id)
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hFint : ∀ s, Integrable (fun θ => ∫ r in (0 : ℝ)..min s (ρ θ), J r θ) μ := by
    intro s
    refine Integrable.of_bound (C := M * |s|) (hmeas s).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun r => J r θ) fun r _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]; exact hM r θ
    · rw [sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ hMnn
      rcases le_total s (ρ θ) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_of_nonneg (hρ0 θ), abs_of_nonneg ((hρ0 θ).trans h)]
        exact h
  have hlip : ∀ θ, LipschitzWith (Real.nnabs M)
      (fun s => ∫ r in (0 : ℝ)..min s (ρ θ), J r θ) := by
    intro θ
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
    have hii : ∀ x y : ℝ, IntervalIntegrable (fun r => J r θ) volume x y := fun x y =>
      (hJr θ).intervalIntegrable x y
    rw [Real.dist_eq, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _),
      Real.coe_nnabs, abs_of_nonneg hMnn]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := fun r => J r θ)
      fun r _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]; exact hM r θ
    · refine mul_le_mul_of_nonneg_left ?_ hMnn
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => M)
    (F' := fun θ => if s₀ < ρ θ then J s₀ θ else 0) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hmeas s).aestronglyMeasurable) (hFint s₀) ?_
    (Filter.Eventually.of_forall fun θ => (hlip θ).lipschitzOnWith) (integrable_const M) ?_).2
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite (measurableSet_lt measurable_const hρ) ?_ measurable_const
    exact hJ.measurable.comp (measurable_const.prodMk measurable_id)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs₀] with θ hθ
    rcases lt_or_gt_of_ne (show ρ θ ≠ s₀ from hθ) with h | h
    · simp only [not_lt.2 h.le, ↓reduceIte]
      refine (hasDerivAt_const s₀ (∫ r in (0 : ℝ)..ρ θ, J r θ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with s hs
      simp [min_eq_right hs.le]
    · simp only [h, ↓reduceIte]
      refine ((hJr θ).integral_hasStrictDerivAt 0 s₀).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with s hs
      simp [min_eq_left hs.le]

/-- **`B′ = L` for a union of disks in polar form.** -/
theorem radialArea_hasDerivAt {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ι → ℝ → ℝ) (hρ : ∀ i, Measurable (ρ i)) (hρ0 : ∀ i θ, 0 ≤ ρ i θ)
    (J : ι → ℝ → ℝ → ℝ) (hJ : ∀ i, Continuous (Function.uncurry (J i)))
    (M : ℝ) (hM : ∀ i r θ, |J i r θ| ≤ M) {a b : ℝ}
    (ties : ∀ i, ∀ s ∈ Icc a b, μ {θ | ρ i θ = s} = 0) :
    ContinuousOn (fun s => ∑ i, ∫ θ, (if s < ρ i θ then J i s θ else 0) ∂μ) (Icc a b) ∧
      ∀ s ∈ Ioo a b, HasDerivAt
        (fun s => ∑ i, ∫ θ, (∫ r in (0 : ℝ)..min s (ρ i θ), J i r θ) ∂μ)
        (∑ i, ∫ θ, (if s < ρ i θ then J i s θ else 0) ∂μ) s := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    exact tendsto_finsetSum _ fun i _ =>
      radialPerimeter_continuousAt μ (ρ i) (hρ i) (J i) (hJ i) M (hM i) s (ties i s hs)
  · exact HasDerivAt.fun_sum fun i _ =>
      radialArea_hasDerivAt_one μ (ρ i) (hρ i) (hρ0 i) (J i) (hJ i) M (hM i) s
        (ties i s (Ioo_subset_Icc_self hs))

/-- **The three analytic conclusions of a disk-union window.** With the same `B` and `L` as in
`radialArea_hasDerivAt`: `B` and `L` are continuous on the closed interval `[a, b]`, and
`B′ = L` on `(a, b)`. These are the first three conjuncts of `SurfaceArea.Window` in the
Cohn–Vossen lesson; the exceptional set and the regular-radius clause are not addressed. -/
theorem radialArea_window {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ι → ℝ → ℝ) (hρ : ∀ i, Measurable (ρ i)) (hρ0 : ∀ i θ, 0 ≤ ρ i θ)
    (J : ι → ℝ → ℝ → ℝ) (hJ : ∀ i, Continuous (Function.uncurry (J i)))
    (M : ℝ) (hM : ∀ i r θ, |J i r θ| ≤ M) {a b : ℝ}
    (ties : ∀ i, ∀ s ∈ Icc a b, μ {θ | ρ i θ = s} = 0) :
    ContinuousOn (fun s => ∑ i, ∫ θ, (∫ r in (0 : ℝ)..min s (ρ i θ), J i r θ) ∂μ) (Icc a b) ∧
      ContinuousOn (fun s => ∑ i, ∫ θ, (if s < ρ i θ then J i s θ else 0) ∂μ) (Icc a b) ∧
      ∀ s ∈ Ioo a b, HasDerivAt
        (fun s => ∑ i, ∫ θ, (∫ r in (0 : ℝ)..min s (ρ i θ), J i r θ) ∂μ)
        (∑ i, ∫ θ, (if s < ρ i θ then J i s θ else 0) ∂μ) s := by
  obtain ⟨hL, hB'⟩ := radialArea_hasDerivAt μ ρ hρ hρ0 J hJ M hM ties
  refine ⟨fun s hs => ?_, hL, hB'⟩
  -- the primitive is defined on all of `ℝ`, so differentiability at each `s ∈ [a, b]` gives
  -- continuity there, endpoints included
  exact (HasDerivAt.fun_sum fun i _ =>
    radialArea_hasDerivAt_one μ (ρ i) (hρ i) (hρ0 i) (J i) (hJ i) M (hM i) s
      (ties i s hs)).continuousAt.continuousWithinAt

end RicciFlow.Geometry.Surface
