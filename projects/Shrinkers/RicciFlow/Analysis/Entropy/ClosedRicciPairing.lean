/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedWeightedPairing
import RicciFlow.Geometry.Flow.RicciFlow.ReversedVolumeRate

/-! # Actual Ricci-volume pairing and signed mass conservation -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine reversed Ricci volume identifies the source as L+R, for any
smooth signed density paired with an actual backward heat weight. -/
theorem closed_ricci_weighted_pairing_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (v h : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Ioo 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioo 0 (b - a) ×ˢ univ))
    (heq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) :
    HasDerivAt (fun s => ∫ x, v s x * h s x ∂riemannianVolumeMeasure I M (g (b - s)))
      (∫ x, (deriv (fun s => v s x) τ -
        laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (v τ) x +
        metricScalarAt (g (b - τ)) x * v τ x) * h τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) τ := by
  have hp := backward_heat_weight_pairing_hasDerivAt (fun s => g (b - s)) isOpen_Ioo
    ((reversed_ricci_flow_locally_smooth g hflow).mono Ioo_subset_Icc_self) v h hv hh heq hτ
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [reversed_ricci_volume_rate g hflow hτ x]

/-- The signed test mass has derivative zero for arbitrary actual conjugate
and backward heat solutions, without a kernel or normalization hypothesis. -/
theorem closed_conjugate_mass_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (u h : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioo 0 (b - a) ×ˢ univ))
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    (hheq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) :
    HasDerivAt (fun s => ∫ x, u s x * h s x ∂riemannianVolumeMeasure I M (g (b - s))) 0 τ := by
  apply (closed_ricci_weighted_pairing_hasDerivAt g hflow u h hu hh hheq hτ).congr_deriv
  convert integral_zero M ℝ using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [(hueq τ hτ x).deriv]
  ring

/-- The exact signed test mass is constant on the whole positive open
backward interval; no division by it is used. -/
theorem closed_conjugate_mass_constant
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (u h : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioo 0 (b - a) ×ˢ univ))
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    (hheq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    {s t : ℝ} (hs : s ∈ Ioo 0 (b - a)) (ht : t ∈ Ioo 0 (b - a)) :
    (∫ x, u s x * h s x ∂riemannianVolumeMeasure I M (g (b - s))) =
      (∫ x, u t x * h t x ∂riemannianVolumeMeasure I M (g (b - t))) := by
  have hd := fun τ hτ => closed_conjugate_mass_hasDerivAt g hflow u h hu hh hueq hheq
    (τ := τ) hτ
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) (b - a)).isPreconnected
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) hs ht

end RicciFlow.Analysis.Entropy
