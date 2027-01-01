/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.CenteredSymmetry
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ConeChartLimit
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.PrescribedTangents

/-! Positive quantitative tolerances obstruct symmetry at points of the classical stratum. -/
noncomputable section
open Set Metric Filter
open scoped NNReal Topology
universe u
namespace Metric

/-- On a space admitting subsequential tangents for prescribed shrinking units,
a classically singular point has one positive tolerance obstructing symmetry
on every test ball of radius at most one. -/
theorem exists_quantitativeStratum_of_mem_singularStratum
    {X : Type u} [MetricSpace X] [ProperSpace X] {k : ℕ} {x : X}
    (hcompact : ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), (∀ i, r i ≤ 1) → Tendsto r atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (z : T),
        TendstoPointedGromovHausdorff (fun i => RescaledSpace ⟨_, inv_pos.mpr (hr (φ i))⟩ X)
          (fun _ => x) z)
    (hx : x ∈ singularStratum k X) : ∃ ε > 0, x ∈ quantitativeStratum k ε 0 X := by
  by_contra! h
  let J (i : ℕ) : ℝ≥0 := (i : ℝ≥0) + 1
  let a (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have ha i : 0 < a i := by dsimp [a]; positivity
  have ha₁ i : a i ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hJ i : 0 < J i := by dsimp [J]; positivity
  have haJ i : a i * (J i : ℝ) = 1 := by
    simp [a, J, ne_of_gt (by positivity : (0 : ℝ) < i + 1)]
  have hgood i : ∃ s : ℝ≥0, s ≤ 1 ∧
      IsQuantitativelySymmetric (k + 1) ((a i ^ 2) ^ 2 / 100) s x := by
    have H := h ((a i ^ 2) ^ 2 / 100) (by positivity)
    change ¬ ∀ s ∈ Icc (0 : ℝ≥0) 1, ¬ _ at H
    push Not at H
    obtain ⟨s, hs, hS⟩ := H
    exact ⟨s, hs.2, hS⟩
  choose s hs₁ hS using hgood
  have hs i : 0 < s i := by
    by_contra! h₁
    have he : s i = 0 := le_antisymm h₁ (bot_le : (0 : ℝ≥0) ≤ s i)
    obtain ⟨Z, mZ, cZ, H⟩ := hS i
    rw [he, NNReal.coe_zero, mul_zero] at H
    exact (not_lt_of_ge (show 0 ≤ ghDistClosedBalls x (SplitCone.vertex : SplitCone (k + 1) Z) 0
      from dist_nonneg)) H
  let r i : ℝ := (s i : ℝ) * a i
  have hr i : 0 < r i := mul_pos (hs i) (ha i)
  have hra i : r i ≤ a i := mul_le_of_le_one_left (ha i).le (hs₁ i)
  have hzero : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrzero : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun i => (hr i).le) hra hzero
  obtain ⟨φ, hφ, T, mT, pT, z, hT⟩ := hcompact r hr (fun i => (hra i).trans (ha₁ i)) hrzero
  have hcharts i : HasBasedConeChart (k + 1) (a i ^ 2) (J i)
      (RescaledSpace.ofOriginal ⟨_, inv_pos.mpr (hr i)⟩ x) := by
    have h₁ := (hS i).hasBasedConeChart (sq_pos_of_pos (ha i)) (pow_le_one₀ (ha i).le (ha₁ i))
    have hd : (J i : ℝ) = (r i)⁻¹ * (s i : ℝ) := by
      apply (mul_left_cancel₀ (hr i).ne')
      rw [mul_inv_cancel_left₀ (hr i).ne']
      dsimp only [r]; rw [mul_assoc, haJ, mul_one]
    exact h₁.map_similarity (inv_pos.mpr (hr i))
      (RescaledSpace.equiv ⟨_, inv_pos.mpr (hr i)⟩ X) (fun _ _ => rfl) hd
  have htop : Tendsto (fun i => (J i : ℝ)) atTop atTop := by
    simpa [J] using (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hsmall : Tendsto (fun i => a i ^ 2 * (J i : ℝ)) atTop (𝓝 0) := by
    simpa only [sq, mul_assoc, haJ, mul_one] using hzero
  obtain ⟨Z, mZ, cZ, ⟨e⟩⟩ := hT.isKSymmetric_of_expanding_charts
    (fun i => hJ (φ i)) (fun i => sq_nonneg (a (φ i))) (htop.comp hφ.tendsto_atTop)
    (hsmall.comp hφ.tendsto_atTop) (fun i => hcharts (φ i))
  let E := e.trans (SplitCone.liftLinkIsometry.{u} (k + 1) Z)
  have ht : IsTangentCone x (E z) := ⟨r ∘ φ, fun i => hr (φ i), hrzero.comp hφ.tendsto_atTop,
    hT.map_target_isometryEquiv E⟩
  exact hx ⟨_, inferInstance, _, ht, isKSymmetric_splitCone _ _⟩

end Metric
