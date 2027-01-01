/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelDirichletConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-! # Uniform compact-inner convergence on a time slab

Use a probability measure of full support on a compact nondegenerate time
interval, for example normalized Lebesgue measure. The spatial reference
volume stays fixed; the actual time-varying Riemannian volume factor is
included in each density. Slicewise kernel mass bounds imply the required
joint subprobability bound by Tonelli, so no joint mass hypothesis is added.
-/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy
private local instance : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- Tonelli turns slicewise kernel subprobability into joint subprobability
with normalized time measure. -/
theorem kernel_slab_lintegral_le_one (τ : Measure T) [IsProbabilityMeasure τ]
    (m : Measure X) [SigmaFinite m] (ρ : T × X → ℝ≥0∞)
    (hρ : Measurable ρ) (hmass : ∀ t, ∫⁻ x, ρ (t, x) ∂m ≤ 1) :
    ∫⁻ z, ρ z ∂τ.prod m ≤ 1 := by
  rw [lintegral_prod ρ hρ.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : T, (1 : ℝ≥0∞) ∂τ := lintegral_mono hmass
    _ = 1 := by simp

/-- A stochastic minimal kernel is also stochastic on the normalized
spacetime slab relative to the fixed reference product measure. -/
theorem kernel_slab_lintegral_eq_one (τ : Measure T) [IsProbabilityMeasure τ]
    (m : Measure X) [SigmaFinite m] (ρ : T × X → ℝ≥0∞)
    (hρ : Measurable ρ) (hmass : ∀ t, ∫⁻ x, ρ (t, x) ∂m = 1) :
    ∫⁻ z, ρ z ∂τ.prod m = 1 := by
  rw [lintegral_prod ρ hρ.aemeasurable]
  simp only [hmass]
  simp

variable [TopologicalSpace T] [TopologicalSpace X] [BorelSpace T] [BorelSpace X]
  [WeaklyLocallyCompactSpace T] [WeaklyLocallyCompactSpace X]
  [SigmaCompactSpace T] [SigmaCompactSpace X]
  [SecondCountableTopology T] [SecondCountableTopology X]

/-- Full compact-open spacetime convergence of the actual coordinate
densities. The only mass premises are the original slicewise ones. Local
parabolic equicontinuity, compact Dirichlet stability and comparison are
separated from the proved identification and compactness argument. -/
theorem tendsto_slab_density_of_dirichlet_and_equicontinuity
    (τ : Measure T) [IsProbabilityMeasure τ] [τ.IsOpenPosMeasure]
    (m : Measure X) [SigmaFinite m] [m.IsOpenPosMeasure]
    (r : ℕ → C(T × X, ℝ≥0∞)) (rmin : C(T × X, ℝ≥0∞))
    (hmass : ∀ j t, ∫⁻ x, r j (t, x) ∂m ≤ 1)
    (hminmass : ∀ t, ∫⁻ x, rmin (t, x) ∂m = 1)
    (d : ℕ → ℕ → T × X → ℝ≥0∞) (dlim : ℕ → T × X → ℝ≥0∞)
    (hdir : ∀ n z, Tendsto (fun j => d n j z) atTop (𝓝 (dlim n z)))
    (hcomparison : ∀ n, ∀ᶠ j in atTop, ∀ z, d n j z ≤ r j z)
    (hminimal : ∀ z, rmin z = ⨆ n, dlim n z)
    (heq : Equicontinuous (fun j => (r j : T × X → ℝ≥0∞))) :
    Tendsto r atTop (𝓝 rmin) := by
  let : IsProbabilityMeasure ((τ.prod m).withDensity rmin) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact kernel_slab_lintegral_eq_one τ m rmin rmin.continuous.measurable hminmass⟩
  exact tendsto_density_of_dirichlet_and_equicontinuity (τ.prod m) r rmin
    (fun j => kernel_slab_lintegral_le_one τ m (r j) (r j).continuous.measurable (hmass j))
    d dlim hdir hcomparison hminimal heq

end RicciFlow.VolumeDichotomy
