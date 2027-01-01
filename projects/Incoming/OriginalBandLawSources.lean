/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBandLaw
import OriginalLogScaleSources

/-! # Uniform band masses on the original fiber -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The reference measure ν is fixed. At each anchor allow a different
comparison measure below ν and a concentrating measure, both chosen
before the band and the scalar test. -/
def nativeMarkingBandsContract : Prop :=
  ∀ {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [IsFiniteMeasure ν] (W : ℝ → F → ℝ) (b C : ℝ) (e : ℝ → ℝ),
    Tendsto e (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Measurable (W r) ∧ ∀ a : F,
      (∀ x : F, dist x a < r ^ 2 → |W r x - W r a| ≤ C * r) ∧
      ∃ μ σ : Measure F, IsFiniteMeasure μ ∧ σ ≤ ν ∧ b ≤ μ.real (Metric.ball a (r ^ 2)) ∧
        ∀ (ψ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ D →
          (∀ t, ψ t ∈ Icc (0 : ℝ) 1) → (∀ t, |deriv ψ t| ≤ D) →
          (∫ x, ψ (W r x) ∂μ) ≤ (∫ x, ψ (W r x) ∂σ) + D * e r) →
    ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 < δ → 2 * C * r ≤ δ → ∀ a : F,
        b - E r / δ ≤ ν.real {x | |W r x - W r a| < δ}

/-- The scalar transfer uses the same two measures for every width
at the fixed center. Dominate the piece by the full fiber measure last. -/
theorem native_marking_bands : nativeMarkingBandsContract := by
  intro F _ _ _ ν _ W b C e he hall
  obtain ⟨K, _, hK⟩ := native_band_law
  refine ⟨fun r => K * e r, by simpa using he.const_mul K, ?_⟩
  filter_upwards [hall] with r hr
  intro δ hd hδ a
  obtain ⟨hl, μ, σ, hμ, hσ, hb, htransfer⟩ := hr.2 a
  have hfin : IsFiniteMeasure σ := isFiniteMeasure_of_le ν hσ
  have hsub : Metric.ball a (r ^ 2) ⊆ {x | |W r x - W r a| ≤ δ / 2} := by
    intro x hx
    exact (hl x hx).trans (by linarith only [hδ])
  refine (sub_le_sub (hb.trans (measureReal_mono hsub)) le_rfl).trans
    ((hK μ σ (W r) (W r a) δ (e r) hr.1 hd htransfer).trans ?_)
  exact ENNReal.toReal_mono (measure_ne_top ν _) (hσ _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_marking_bands))

end DifferentialGeometry.PDE.RicciFlow
end
