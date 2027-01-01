/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! # One increasing sequence of smooth compact tests on prescribed cores -/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Topology.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- Any prescribed compact cores admit one increasing sequence of smooth compact
unit-interval tests, with the nth test equal to one near the nth core. No uniform
spatial derivative bound or monotonicity of any heat kernel is asserted. -/
theorem exists_monotone_smooth_compact_tests
    (K : ℕ → Set M) (hK : ∀ n, IsCompact (K n)) :
    ∃ h : ℕ → M → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (h n) ∧ HasCompactSupport (h n) ∧
        (∀ x, h n x ∈ Icc 0 1) ∧ h n =ᶠ[𝓝ˢ (K n)] 1) ∧
      ∀ x, Monotone (fun n => h n x) := by
  classical
  choose f hf hc hone hs hb using fun n =>
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) (hK n)
      isOpen_univ (subset_univ (K n))
  let h : ℕ → M → ℝ := fun n => Nat.rec (f 0)
    (fun n prev x => prev x + (1 - prev x) * f (n + 1) x) n
  have hsucc (n : ℕ) (x : M) :
      h (n + 1) x = h n x + (1 - h n x) * f (n + 1) x := rfl
  have hdata : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (h n) ∧ HasCompactSupport (h n) ∧
      (∀ x, h n x ∈ Icc 0 1) ∧ h n =ᶠ[𝓝ˢ (K n)] 1 := by
    intro n
    induction n with
    | zero => exact ⟨hf 0, hc 0, fun x => hb 0 ⟨x, rfl⟩, hone 0⟩
    | succ n ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ih.1.add ((contMDiff_const.sub ih.1).mul (hf (n + 1)))
      · exact ih.2.1.add ((hc (n + 1)).mul_left)
      · intro x
        have hx := ih.2.2.1 x
        have hfx := hb (n + 1) (show f (n + 1) x ∈ Set.range (f (n + 1)) from ⟨x, rfl⟩)
        rw [hsucc]
        constructor
        · exact add_nonneg hx.1 (mul_nonneg (sub_nonneg.mpr hx.2) hfx.1)
        · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hfx.2)]
      · filter_upwards [hone (n + 1)] with x hx
        change f (n + 1) x = 1 at hx
        change h (n + 1) x = 1
        rw [hsucc, hx]
        ring
  refine ⟨h, hdata, fun x => monotone_nat_of_le_succ fun n => ?_⟩
  rw [hsucc]
  have hx := (hdata n).2.2.1 x
  have hfx := hb (n + 1) (show f (n + 1) x ∈ Set.range (f (n + 1)) from ⟨x, rfl⟩)
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2) hfx.1)
end RicciFlow.Topology.Manifold
