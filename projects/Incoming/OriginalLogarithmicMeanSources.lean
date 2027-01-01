/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogarithmicMean
import OriginalSubmeanPeakSources

/-! # Recover the actual fiber maximum from logarithmic tests -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The measure and constants for the outer ball precede all tests.
Only smooth centers near the given closure point need graph bounds. -/
def nativeFiberLogarithmicContract : Prop :=
  ∀ {R : Type*} [MetricSpace R] [CompactSpace R] [MeasurableSpace R] [BorelSpace R]
    (F : Set R) (v : R → ℝ), IsPreconnected F → Measurable v →
    UpperSemicontinuousOn v F → ∀ {ι : Type*} [Finite ι] (S : ι → Set R),
    F = ⋃ i, closure (S i) →
    (∀ i, IsPreconnected (S i)) →
    (∀ i, ∀ x ∈ closure (S i), (S i).Subsingleton ∨
      ∃ (μ : Measure R) (d : ℕ) (c D L : ℝ), IsFiniteMeasure μ ∧ (∀ᵐ y ∂μ, y ∈ S i) ∧
        0 < c ∧ 0 < D ∧ 0 ≤ L ∧
        ∀ n : ℕ, ∃ (w : ℕ → R → ℝ) (B : ℝ),
          (∀ j, AEStronglyMeasurable (w j) μ ∧
            (∀ᵐ y ∂μ, 0 ≤ w j y ∧ ‖w j y‖ ≤ B) ∧ ContinuousAt (w j) x ∧
            ∀ᶠ y in 𝓝[S i] x, nativeLogarithmicTest μ d c D L (w j) y) ∧
          ∀ y ∈ insert x (S i),
            Tendsto (fun j => w j y) atTop (𝓝 (max 0 (1 + n * (v y - v x))))) →
    (∀ i, ∀ y ∈ S i, ∃ μ : Measure R, IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ S i) ∧ μ.support ∈ 𝓝[S i] y ∧
      Integrable v μ ∧ v y ≤ ∫ z, v z ∂μ) →
    ∀ x ∈ F, ∀ y ∈ F, v x = v y

/-- Apply the logarithmic estimate to each approximating test, keeping
the same radius for every truncation. An isolated piece uses an atom. -/
theorem native_fiber_logarithmic : nativeFiberLogarithmicContract := by
  intro R _ _ _ _ F v hF hm hv ι _ S hc hs ht hp
  refine native_fiber_constancy F v hF hm hv S hc hs
    (fun i x hx => show nativePeakTests (S i) v x from ?_) hp
  rcases ht i x hx with h | ⟨μ, d, c, D, L, hμ, ha, hc0, hD, hL, h⟩
  · rw [h.closure_eq] at hx
    refine ⟨Measure.dirac x, 1, inferInstance, by simpa using hx, ?_⟩
    intro n
    refine ⟨fun _ _ => 1, 1, fun _ => ⟨aestronglyMeasurable_const, by simp, by simp⟩, ?_⟩
    intro y hy
    have he : y = x := (mem_insert_iff.mp hy).elim id (fun hy => h hy hx)
    subst y
    simp
  refine ⟨μ, 2 * L / (c * D), hμ, ha, ?_⟩
  intro n
  obtain ⟨w, B, hw, hlim⟩ := h n
  refine ⟨w, B, ?_, hlim⟩
  intro j
  obtain ⟨hj, hb, hxj, hy⟩ := hw j
  have hi := Integrable.of_bound hj B (hb.mono fun _ hz => hz.2)
  exact ⟨hj, hb.mono fun _ hz => hz.2,
    native_logarithmic_mean (S i) x hx μ d c D L hc0 hD hL (w j) hi
      (hb.mono fun _ hz => hz.1) hxj hy⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fiber_logarithmic))

end DifferentialGeometry.PDE.RicciFlow
end
