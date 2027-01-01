/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryFourierIteration
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialIntegralStep

/-! # Normalized Fourier decay for the smooth-potential distributional equation -/

noncomputable section
open Set Filter Function MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
open RicciFlow.VolumeDichotomy.ParabolicFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "P" => ℝ × ℝ × (E →L[ℝ] ℝ)
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

theorem potential_decay_normalized {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {c u : X → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (hp : ∀ z ∈ Ω, (A z).PosDef)
    (hc : ContDiffOn ℝ ∞ c Ω)
    (hu : StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω)
    {χ : X → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ∈ Ioc (0 : ℝ) 1 → ∀ τ : ℝ, ∀ ξ : E →L[ℝ] ℝ,
      ‖(τ, ξ)‖ = 1 →
      ‖∫ z in K, (u z : ℂ) * (wave (phase h τ ξ) z * χ z) ∂μ‖ ≤ h ^ n*C := by
  let H : Set P := Icc (0 : ℝ) 1 ×ˢ Metric.sphere 0 1
  have hHS : H ⊆ freqDomain := by
    intro θ hθ
    have hnorm : ‖θ.2‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hθ.2
    intro hz
    simp [hz] at hnorm
  let B : ℕ → P → X → ℂ := fun j => (potentialAmplitudeStep A β c)^[j] (fun _ => χ)
  have hsuc (j : ℕ) : B (j+1) = potentialAmplitudeStep A β c (B j) :=
    iterate_succ_apply' (potentialAmplitudeStep A β c) j (fun _ => χ)
  have hdata : ∀ j, ContDiffOn ℝ ∞ (uncurry (B j)) (freqDomain ×ˢ Ω) ∧
      ∀ θ, tsupport (B j θ) ⊆ K := by
    intro j; induction j with
    | zero => exact ⟨hχ.comp_contDiffOn contDiffOn_snd,fun _ => hχK⟩
    | succ j ih =>
      rw [hsuc]; exact ⟨potentialAmplitudeStep_smooth hΩ hA hβ hc hp ih.1,
        fun θ => (potentialAmplitudeStep_tsupport A β c _ θ).trans (ih.2 θ)⟩
  apply parabolic_decay_of_amplitude_recurrence hK
    (hu.1.integrableOn_compact_subset hKΩ hK) B
  · intro j
    exact (hdata j).1.continuousOn.mono (prod_mono hHS hKΩ)
  · intro j h hh τ ξ hnorm
    let θ : P := (h, τ, ξ)
    have hmem : θ ∈ H :=
      ⟨⟨hh.1.le,hh.2⟩,by simpa only [Metric.mem_sphere,dist_zero_right] using hnorm⟩
    have eq := integral_potentialAmplitudeStep hΩ hK hKΩ hA hβ hp hc hu
      (hdata j).1 θ (hHS hmem) hh.1.ne' ((hdata j).2 θ)
    simpa only [← hsuc] using eq

end RicciFlow.VolumeDichotomy.Closing
