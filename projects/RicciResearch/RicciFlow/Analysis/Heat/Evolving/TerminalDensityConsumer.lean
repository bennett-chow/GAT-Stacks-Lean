/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

/-! # The same supplied kernel as a backward density

These are consequences of the given kernel contract, not kernel producers.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The supplied kernel's own smooth-extension field makes its fixed-pole
backward density jointly smooth, including the original earlier endpoint. -/
theorem terminalDensity_contMDiffOn {K : KernelFunction M} {a b B : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (hB : B ≤ b) (p : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (terminalDensity K p B)) (Ioc 0 (B - a) ×ˢ univ) := by
  have hchange : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × M => (B - z.1, z.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  exact (hK.contMDiffOn_fixed_pole hB p).comp hchange.contMDiffOn
    (fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, mem_univ _⟩)

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Strict positivity of the actual supplied kernel gives positivity of its
same fixed-pole backward density. -/
theorem terminalDensity_pos {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b B τ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hB : B ≤ b) (hτ : τ ∈ Ioc 0 (B - a)) (p x : M) :
    0 < terminalDensity K p B τ x :=
  hK.positive (B - τ) B (by linarith [hτ.2]) (by linarith [hτ.1]) hB p x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The actual kernel's integrable unit mass gives unit nonnegative mass of
its same backward density in the same evolving Riemannian measure. -/
theorem lintegral_terminalDensity_eq_one {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b B τ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hB : B ≤ b) (hτ : τ ∈ Ioc 0 (B - a)) (p : M) :
    ∫⁻ x, ENNReal.ofReal (terminalDensity K p B τ x)
      ∂riemannianVolumeMeasure I M (g (B - τ)) = 1 := by
  have ha : a ≤ B - τ := by linarith [hτ.2]
  have ht : B - τ < B := by linarith [hτ.1]
  have hi : Integrable (terminalDensity K p B τ) (sliceVolume g (B - τ)) := by
    change Integrable (fun x => K p B x (B - τ)) (sliceVolume g (B - τ))
    simpa only [mul_one] using
      hK.integrableEarlier (B - τ) B ha ht hB p (fun _ => 1) continuous_const
  have hn : ∀ᵐ x ∂sliceVolume g (B - τ), 0 ≤ terminalDensity K p B τ x :=
    Filter.Eventually.of_forall fun x => (terminalDensity_pos hK hB hτ p x).le
  change (∫⁻ x, ENNReal.ofReal (terminalDensity K p B τ x)
    ∂sliceVolume g (B - τ)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  change ENNReal.ofReal (∫ x, K p B x (B - τ) ∂sliceVolume g (B - τ)) = 1
  rw [hK.mass (B - τ) B ha ht hB p, ENNReal.ofReal_one]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
