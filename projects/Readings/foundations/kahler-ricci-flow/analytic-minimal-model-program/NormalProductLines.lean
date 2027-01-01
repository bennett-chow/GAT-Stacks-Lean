/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalProductChart
import RicciFlow.Analysis.Elliptic.HolomorphicPole

/-! # Lengths and logarithmic poles on the normal lines -/

open Filter InnerProductSpace Laplacian
open scoped Topology ContDiff InnerProductSpace

namespace MeasureTheory

open RegularMassChart

variable {X H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {n : ℕ}
  {A : X → H ≃L[ℂ] W × ℂ} {y : X}
  {χ : (Fin n → ℂ) → X} {V : (Fin n → ℂ) → Fin n → H}
  {G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {F : (Fin n → ℂ) → ℝ}
  {φ : (Fin n → ℂ) → ℂ}

private theorem line_axes (i : Fin n) (t : ℝ) :
    (t • (1 : ℂ)) • realAxis i = t • realAxis i ∧
    (t • Complex.I) • realAxis i = t • imagAxis i := by
  rw [← axisMap_eq_smul, ← axisMap_eq_smul]
  simp [Real.axisMap, Complex.real_smul]

/-- Lengths on the whole complex line determine both real restrictions.
Smoothness concerns the scalar length, with no regularity requirement
on the pointwise frame. -/
theorem IsNormalProductChart.rescaled_length (chart : IsNormalProductChart A y χ V G F φ)
    (i k : Fin n) (r : ℝ) :
    let L := fun z : ℂ => ‖r • V (z • realAxis i) k‖ ^ 2
    ContDiffAt ℝ 2 L 0 ∧
      ((fun t : ℝ => L (t • (1 : ℂ))) =ᶠ[𝓝 0] fun t => r ^ 2 * (G (t • realAxis i) k k).re) ∧
      ((fun t : ℝ => L (t • Complex.I)) =ᶠ[𝓝 0] fun t => r ^ 2 * (G (t • imagAxis i) k k).re) := by
  let L := fun z : ℂ => ‖r • V (z • realAxis i) k‖ ^ 2
  have axis : ContDiff ℝ ∞ (fun z : ℂ => z • realAxis i) := by fun_prop
  have pull : Tendsto (fun z : ℂ => z • realAxis i) (𝓝 0) (𝓝 0) := by
    simpa using axis.continuous.tendsto 0
  have eq : L =ᶠ[𝓝 0] fun z => r ^ 2 * (G (z • realAxis i) k k).re := by
    filter_upwards [pull.eventually (chart.length_sq k)] with z hz
    dsimp only [L]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz]
  have sm : ContDiff ℝ ∞ (fun z : ℂ => r ^ 2 * (G (z • realAxis i) k k).re) :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp ((chart.normal.smooth k k).comp axis))
  have realLine (v : ℂ) : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0
  refine ⟨(sm.contDiffAt.of_le (by simp)).congr_of_eventuallyEq eq, ?_, ?_⟩
  · filter_upwards [(realLine 1).eventually eq] with t ht
    exact ht.trans (by rw [(line_axes i t).1])
  filter_upwards [(realLine Complex.I).eventually eq] with t ht
  exact ht.trans (by rw [(line_axes i t).2])

/-- A local norm formula for defining equations, with an explicit upper
bound for the curvature of the smooth weight in the reference form. -/
def HasWeightedEquations (ρ : X → ℝ) (χ : (Fin n → ℂ) → X) (T : Fin n → ℝ) (D : ℝ) :
    Prop :=
  ∃ (m : ℕ) (s : (Fin n → ℂ) → EuclideanSpace ℂ (Fin m)) (P : (Fin n → ℂ) → ℝ),
    AnalyticAt ℂ s 0 ∧ ContDiff ℝ ∞ P ∧
    (∀ᶠ z in 𝓝 0, ρ (χ z) = ‖s z‖ ^ 2 * Real.exp (-P z)) ∧
    ∀ i, Real.planeLaplacian (realAxis i) (imagAxis i) P 0 ≤ 4 * D * T i

/-- A nonzero vector of equations gives the pole estimate in each
direction. No individual equation has to be nowhere zero. -/
theorem HasWeightedEquations.line {ρ : X → ℝ} {T : Fin n → ℝ} {D : ℝ}
    (h : HasWeightedEquations ρ χ T D) (pos : 0 < ρ (χ 0)) (i : Fin n) :
    let g := fun z : ℂ => Real.log (ρ (χ (z • realAxis i)))
    ContDiffAt ℝ 2 g 0 ∧ -(4 * D) * T i ≤ Δ g 0 := by
  obtain ⟨m, s, P, hs, hp, he, bound⟩ := h
  let L := ContinuousLinearMap.toSpanSingleton ℂ (realAxis i)
  have hz : L 0 = 0 := map_zero L
  have hn : s (L 0) ≠ 0 := by
    rw [hz]
    intro h0
    rw [he.self_of_nhds, h0] at pos
    simp at pos
  have ha : AnalyticAt ℂ (s ∘ L) 0 :=
    (show AnalyticAt ℂ s (L 0) by rwa [hz]).comp (L.analyticAt _)
  have cp : ContDiffAt ℝ 2 (P ∘ L) 0 :=
    (hp.comp (L.restrictScalars ℝ).contDiff).contDiffAt.of_le (by simp)
  have pull : Tendsto L (𝓝 0) (𝓝 0) := hz ▸ L.continuous.tendsto 0
  have eq : ∀ᶠ z in 𝓝 0, Real.log (ρ (χ (L z))) =
      Real.log (‖(s ∘ L) z‖ ^ 2) - (P ∘ L) z := by
    filter_upwards [pull.eventually he, ha.continuousAt.eventually_ne hn] with z h₁ h₂
    change s (L z) ≠ 0 at h₂
    rw [h₁, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr h₂)) (Real.exp_pos _).ne',
      Real.log_exp, sub_eq_add_neg]
    rfl
  obtain ⟨cg, lap⟩ := Complex.laplacian_log_section_ge ha hn cp eq
  refine ⟨cg, le_trans ?_ lap⟩
  have tr : Δ (P ∘ L) 0 = Real.planeLaplacian (realAxis i) (imagAxis i) P 0 := by
    rw [← Real.axisSum_complex cp, ← Real.axisSum_smooth hp]
    apply Real.axisSum_congr
    · filter_upwards with t using congrArg P (line_axes i t).1
    filter_upwards with t using congrArg P (line_axes i t).2
  rw [tr, neg_mul]
  exact neg_le_neg (bound i)

end MeasureTheory
