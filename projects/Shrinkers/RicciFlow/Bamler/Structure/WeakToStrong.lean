/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakToStrongBudget
import RicciFlow.Bamler.Structure.StrongSplittingUnitParameters
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Analysis.Calculus.SmoothTruncation

/-! # Weak-to-strong splitting existence

The positive input threshold depends only on the target tolerance.
This is the existence part of Bamler III's
`Prop_weak_splitting_map_to_splitting_map`, for every positive radius and
every positive target tolerance. It does not assert the source's uniform-in-time
approximation to the prescribed input coordinates.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

private def UnitStrongData (ε δ₀ : ℝ) : Prop :=
  δ₀ ≤ ε / 2 ∧ δ₀ ≤ 1 / 2 ∧ ∃ Z : ℝ, 0 < Z ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ R : ℝ, 0 < R → ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, |φ x| ≤ R) ∧
      (∀ x, deriv φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, |x| < R / 2 → deriv φ x = 1) ∧
      (∀ x, |deriv (deriv φ) x| ≤ C / R) ∧
      (∀ x, |x| < R / 2 → deriv (deriv φ) x = 0)) ∧
      ∀ δ : ℝ, δ ≤ δ₀ →
        let L := 2 / ε - ε
        let B := (4 / ε) * (L + 1) + L
        let η := 4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
        δ + 2 * Real.sqrt η * Real.sqrt (L + δ) + η ≤ ε

private theorem exists_unitStrongData {ε : ℝ} (hε : 0 < ε) (hhalf : ε < 1 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ UnitStrongData ε δ₀ := by
  obtain ⟨C, hC, hcut⟩ := Real.exists_smooth_truncation
  obtain ⟨Z, hZ, δ₀, hδ₀, hδε, hδhalf, hbudget⟩ :=
    exists_unit_strong_splitting_scale_and_budget hC.le hε hhalf
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  refine ⟨δ₀, hδ₀, hδε, hδhalf, Z, hZpos, C, hC.le, ?_, hbudget⟩
  intro R hR
  obtain ⟨φ, hφ, _, hbound, _, hd, hinner, _, hsecond, hsecond_inner⟩ := hcut R hR
  exact ⟨φ, hφ, hbound, hd, (fun x hx => hinner x hx.le), hsecond, hsecond_inner⟩

/-- A positive tolerance selected from scale-free scalar estimates.
It depends only on epsilon, with the construction performed at the
smaller target min(epsilon,1/4). Its value for nonpositive epsilon is 1. -/
def weakToStrongSplittingThreshold (ε : ℝ) : ℝ :=
  if h : 0 < ε then (exists_unitStrongData (lt_min h (by norm_num))
    ((min_le_right ε (1 / 4)).trans_lt (by norm_num))).choose else 1

private theorem weakToStrongSplittingThreshold_spec {ε : ℝ} (hε : 0 < ε) :
    0 < weakToStrongSplittingThreshold ε ∧
      UnitStrongData (min ε (1 / 4)) (weakToStrongSplittingThreshold ε) := by
  unfold weakToStrongSplittingThreshold
  rw [dite_eq_left hε]
  exact (exists_unitStrongData (lt_min hε (by norm_num))
    ((min_le_right ε (1 / 4)).trans_lt (by norm_num))).choose_spec

theorem weakToStrongSplittingThreshold_pos (ε : ℝ) : 0 < weakToStrongSplittingThreshold ε := by
  by_cases h : 0 < ε
  · exact (weakToStrongSplittingThreshold_spec h).1
  · simp only [weakToStrongSplittingThreshold, dite_eq_right h, zero_lt_one]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Every actual weak splitting map below the universal threshold
produces a strong splitting map, at any positive radius. No cutoff, moment bound,
coordinate approximation, or dimension-dependent constant is assumed. -/
theorem exists_strongSplittingMap_of_weak
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T ε δ r : ℝ} {k : ℕ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 < r)
    (hsmall : δ ≤ weakToStrongSplittingThreshold ε)
    (hSR : ∀ q ∈ Ioo (splittingStart T δ r) T, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (g q) x V V ≤ deriv (fun t => (g t).inner x V V) q)
    {p : M} {y : Fin k → ℝ → M → ℝ} (hy : IsWeakSplittingMap g K T δ r p y) :
    ∃ v : Fin k → ℝ → M → ℝ, IsStrongSplittingMap g K T ε r p v := by
  obtain ⟨hδε, hδhalf, Z, hZ, C, hC, hcut, hbudget⟩ :=
    (weakToStrongSplittingThreshold_spec hε).2
  have hθ : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθhalf : min ε (1 / 4) < 1 / 2 :=
    (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨φ, hφ, hb, hd, hi, hs, hsi⟩ := hcut (Z * r) (mul_pos hZ hr)
  obtain ⟨c, hc⟩ := exists_strongSplittingMap_of_weak_of_truncation_budget
    hK hg ha hTb hθ hθhalf hδ (hsmall.trans hδε) (hsmall.trans hδhalf) hr hSR hy
    hφ hZ hC hb hd hi hs hsi (hbudget δ hsmall)
  exact ⟨_, hc.mono hθ (min_le_left _ _)⟩

end RicciFlow.Bamler.Structure
