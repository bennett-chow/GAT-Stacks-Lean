/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.CommonSourceCoordinateIsometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Pointed approximation maps carrying specified functions into a common metric codomain. -/
noncomputable section
open scoped NNReal
open Set Metric Filter
open scoped Topology
namespace Metric

/-- Pointed convergence together with uniform coordinate convergence on every
bounded source ball, using the same based approximation maps for both. -/
def TendstoPointedGromovHausdorffWithCoordinates
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y C : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace C]
    (p : Y) (u : ∀ n, X n → C) (v : Y → C) : Prop :=
  ∀ R : ℝ, ∀ hR : 0 < R, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ f : ball (o n) R → Y,
      f ⟨o n, mem_ball_self hR⟩ = p ∧
      (∀ x y, |dist (f x) (f y) - dist x y| ≤ ε) ∧
      (∀ y, y ∈ ball p (R - ε) → ∃ x, dist (f x) y ≤ ε) ∧
      ∀ x : ball (o n) R, dist (u n x) (v (f x)) ≤ ε

/-- Forgetting the coordinate estimate retains actual pointed convergence. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.to_pointed
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y C : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace C]
    {p : Y} {u : ∀ n, X n → C} {v : Y → C}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v) :
    TendstoPointedGromovHausdorff X o p := by
  intro R hR ε hε
  filter_upwards [h R hR ε hε] with n hn
  obtain ⟨f, hf0, hfd, hfden, _⟩ := hn
  exact ⟨f, hf0, hfd, hfden⟩

/-- Cofinal reindexing retains the same coordinate maps and error estimates. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.comp
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y C : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace C]
    {p : Y} {u : ∀ n, X n → C} {v : Y → C}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoPointedGromovHausdorffWithCoordinates (fun n => X (φ n))
      (fun n => o (φ n)) p (fun n => u (φ n)) v := by
  intro R hR ε hε
  exact hφ.eventually (h R hR ε hε)

/-- Proper pointed limits with compatible limiting coordinates admit a pointed
isometry which preserves those coordinates. One limit coordinate is Lipschitz,
and the other is continuous; source coordinates need no regularity assumption. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.exists_isometryEquiv
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y Z C : Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace C]
    [ProperSpace Y] [ProperSpace Z] {p : Y} {q : Z}
    {u : ∀ n, X n → C} {v : Y → C} {w : Z → C}
    (hY : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (hZ : TendstoPointedGromovHausdorffWithCoordinates X o q u w)
    (K : ℝ≥0) (hv : LipschitzWith K v) (hw : Continuous w) :
    ∃ F : Y ≃ᵢ Z, F p = q ∧ ∀ y, w (F y) = v y := by
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let η : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) / 32
  have hR : ∀ n, 0 < R n := fun n => by dsimp [R]; positivity
  have hη : ∀ n, 0 < η n := fun n => by dsimp [η]; positivity
  have hηR : ∀ n, 4 * η n < R n := by
    intro n
    have hh : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have := Nat.cast_nonneg (α := ℝ) n
    dsimp [η, R]
    linarith
  have hηzero : Tendsto η atTop (𝓝 0) := by
    simpa [η] using (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (32 : ℝ)
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; dsimp [R]; linarith
    · exact tendsto_natCast_atTop_atTop
  have hex (k : ℕ) : ∃ n,
      (∃ f : ball (o n) (2 * (2 * R k)) → Y,
        f ⟨o n, mem_ball_self (by have := hR k; positivity)⟩ = p ∧
        (∀ x y, |dist (f x) (f y) - dist x y| ≤ η k) ∧
        (∀ y, y ∈ ball p (2 * (2 * R k) - η k) → ∃ x, dist (f x) y ≤ η k) ∧
        ∀ x : ball (o n) (2 * (2 * R k)), dist (u n x) (v (f x)) ≤ η k) ∧
      (∃ g : ball (o n) (2 * R k) → Z,
        g ⟨o n, mem_ball_self (by have := hR k; positivity)⟩ = q ∧
        (∀ x y, |dist (g x) (g y) - dist x y| ≤ 4 * η k) ∧
        (∀ y, y ∈ ball q (2 * R k - 4 * η k) → ∃ x, dist (g x) y ≤ 4 * η k) ∧
        ∀ x : ball (o n) (2 * R k), dist (u n x) (w (g x)) ≤ 4 * η k) := by
    exact ((hY _ (by have := hR k; positivity) _ (hη k)).and
      (hZ _ (by have := hR k; positivity) _ (by have := hη k; positivity))).exists
  choose N hNf hNg using hex
  choose f hf0 hfd hfden hfc using hNf
  choose g hg0 hgd hgden hgc using hNg
  exact exists_coordinate_isometry_of_common_source_approximations
    (fun k => X (N k)) (fun k => o (N k)) p q R η η (fun k => 4 * η k)
    hR hRtop hη hηR hηzero hηzero
    (by simpa using tendsto_const_nhds.mul hηzero)
    f g hf0 hg0 hfd hgd hfden hgden (fun k => u (N k)) v w K hv hw hfc hgc
end Metric
