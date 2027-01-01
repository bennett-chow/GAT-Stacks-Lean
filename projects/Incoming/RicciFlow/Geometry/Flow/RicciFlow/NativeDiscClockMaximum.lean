/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockTrace

/-! # Clock maximum on an open carrier -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A compact superlevel localizes every positive maximum.
The last time is included in the derivative test. -/
def nativeDiscClockMaximumContract : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (W : ℝ → X → ℝ) (L : X → ℝ) (b K η : ℝ),
    0 < η → (∀ s : ℝ, IsCompact {x | s ≤ L x}) →
    ContinuousOn (fun p : ℝ × X => W p.1 p.2) (Icc 0 b ×ˢ univ) →
    (∀ t ∈ Icc 0 b, ∀ x, W t x ≤ K + η * L x) → (∀ x, W 0 x ≤ 0) →
    (∀ t ∈ Ioc 0 b, ∀ x, IsLocalMax (W t) x →
      ∃ d : ℝ, HasDerivAt (fun u => W u x) d t ∧ d < 0) →
    ∀ t ∈ Icc 0 b, ∀ x, W t x ≤ 0

open FCapacityCanonicalApproximation

/-- One compact superlevel contains all positive values.
The maximum is spatially unrestricted even if it is on
the boundary of that superlevel. -/
theorem native_disc_clock_maximum : nativeDiscClockMaximumContract := by
  intro X _ W L b K η hη hc hw hu h₀ hd t ht x
  by_contra! hx
  let C := {y | -K / η ≤ L y}
  have mem (s) (hs : s ∈ Icc 0 b) (y) (hy : 0 < W s y) : y ∈ C := by
    apply (div_le_iff₀ hη).mpr
    rw [mul_comm]
    linarith only [hy, hu s hs y]
  let S := Icc (0 : ℝ) b ×ˢ C
  have hs : IsCompact S := isCompact_Icc.prod (hc _)
  have hn : S.Nonempty := ⟨(t, x), ht, mem t ht x hx⟩
  obtain ⟨p, hp, hm⟩ := hs.exists_isMaxOn hn
    (hw.mono (fun _ h => ⟨h.1, mem_univ _⟩))
  have hpos : 0 < W p.1 p.2 :=
    hx.trans_le (hm (show (t, x) ∈ S from ⟨ht, mem t ht x hx⟩))
  have ha (s) (hs : s ∈ Icc 0 b) (y) : W s y ≤ W p.1 p.2 := by
    rcases le_or_gt (W s y) 0 with h | h
    · exact h.trans hpos.le
    exact hm (show (s, y) ∈ S from ⟨hs, mem s hs y h⟩)
  have ht₀ : 0 < p.1 := by
    rcases hp.1.1.eq_or_lt with he | h
    · rw [← he] at hpos
      exact (hpos.not_ge (h₀ _)).elim
    exact h
  have hloc : IsLocalMax (W p.1) p.2 := Eventually.of_forall (ha p.1 hp.1)
  obtain ⟨d, hder, hneg⟩ := hd p.1 ⟨ht₀, hp.1.2⟩ p.2 hloc
  exact hneg.not_ge (hasDerivWithinAt_nonneg_of_isMaxOn_Icc ht₀ hp.1.2
    (fun s h => ha s h p.2) hder.hasDerivWithinAt)

end DifferentialGeometry.PDE.RicciFlow
end
