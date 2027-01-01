/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExponentialTrace
import OriginalTraceMeanSources
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Oscillation before uniform ellipticity -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Upper line curvature may grow exponentially above the minimum.
A local constant for the family suffices in each chart. -/
def nativePotentialOscillationContract : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (P : ℝ), 0 < P →
    ∀ R : (M → ℝ) → ℝ → Prop,
    (∀ x : M, ∃ U : Set E, ∃ K : ℝ, U ∈ 𝓝 (chartAt E x x) ∧ 0 ≤ K ∧
      ∀ (f : M → ℝ) (m : ℝ), R f m → Continuous f → (∀ y, m ≤ f y) →
      ∀ p ∈ U ∩ (chartAt E x).target,
        let u := fun z => f ((chartAt E x).symm z)
        ContDiffAt ℝ 2 u p ∧ ∀ v : E,
        let H := fderiv ℝ (fderiv ℝ u) p
        (-K) * ‖v‖ ^ 2 ≤ H v v + H (Complex.I • v) (Complex.I • v) ∧
        H v v + H (Complex.I • v) (Complex.I • v) ≤
          K * Real.exp (P * (u p - m)) * ‖v‖ ^ 2) →
    ∃ C : ℝ, ∀ (f : M → ℝ) (m : ℝ), R f m → Continuous f → (∀ y, m ≤ f y) →
      (∃ y, f y = m) → ∀ z, f z - m ≤ C

/-- The center and oscillation witnesses arise from the same
potential, with no extra normalization of its differential. -/
theorem native_potential_oscillation : nativePotentialOscillationContract := by
  intro E M _ _ _ _ _ _ _ _ _ _ _ ρ _ P hp R h
  let Q := fun (v : M → ℝ) (W : ℝ) =>
    ∃ (f : M → ℝ) (m b : ℝ), R f m ∧ Continuous f ∧ (∀ y, m ≤ f y) ∧
      v = (fun y => b - f y) ∧ W = b - m
  obtain ⟨C, hC⟩ := native_trace_oscillation ρ P hp Q (by
    intro x
    obtain ⟨U, K, hu, hk, hh⟩ := h x
    refine ⟨U, (P + 1) * K, hu, by positivity, ?_⟩
    rintro v W ⟨f, m, b, hf, hc, hm, rfl, rfl⟩ _ _ p hpx
    obtain ⟨hd, ht⟩ := hh f m hf hc hm p hpx
    exact native_exponential_trace (fun z => f ((chartAt E x).symm z)) p P K b m hp hk hd ht)
  refine ⟨C, ?_⟩
  rintro f m hf hc hm ⟨y, hy⟩ z
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨z, mem_univ z⟩ hc.continuousOn
  have ht (w : M) : f w ≤ f x := hx (mem_univ w)
  refine (sub_le_sub (ht z) (le_refl m)).trans ?_
  apply hC (fun w => f x - f w) (f x - m) ⟨f, m, f x, hf, hc, hm, rfl, rfl⟩
    (continuous_const.sub hc) (fun w => ⟨sub_nonneg.mpr (ht w), sub_le_sub le_rfl (hm w)⟩)
    ⟨x, sub_self _⟩
  exact ⟨y, by rw [hy]⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_potential_oscillation))

end DifferentialGeometry.PDE.RicciFlow
end
