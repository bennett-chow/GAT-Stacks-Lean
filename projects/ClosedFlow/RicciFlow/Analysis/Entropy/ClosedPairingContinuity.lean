/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedRicciPairing
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedHeat
import RicciFlow.Geometry.Flow.RicciFlow.ReversedVolumeRate

/-! # Continuity and mass conservation through the oldest time face -/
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

/-- Actual moving-volume pairings are continuous through either retained
time face on a closed manifold, for any continuous signed integrand. -/
theorem closed_reversed_pairing_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) {A : Set ℝ} (hA : A ⊆ Icc 0 (b - a))
    (v : ℝ → M → ℝ)
    (hv : ContinuousOn (Function.uncurry v) (A ×ˢ univ)) :
    ContinuousOn (fun r => ∫ x, v r x ∂riemannianVolumeMeasure I M (g (b - r))) A := by
  have hg := (reversed_ricci_flow_locally_smooth g hflow).contMDiffOn.mono
    (Set.prod_mono hA Subset.rfl)
  exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    (fun r => g (b - r))
    (fun α i j => (chartGramMatrix_joint_contMDiffOn (fun r => g (b - r)) A hg α i j).continuousOn)
    v hv isCompact_univ (fun _ _ x hx => (hx (mem_univ x)).elim)

/-- The original signed test mass is constant including the oldest
positive backward face, without any positivity or normalization premise. -/
theorem closed_conjugate_mass_constant_Ioc
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (u h : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioc 0 (b - a) ×ˢ univ))
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    (hheq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    {s t : ℝ} (hs : s ∈ Ioc 0 (b - a)) (ht : t ∈ Ioc 0 (b - a)) :
    backwardMassPairing g b u h s = backwardMassPairing g b u h t := by
  have hsub : Ioo (0 : ℝ) (b - a) ×ˢ (univ : Set M) ⊆ Ioc 0 (b - a) ×ˢ univ :=
    Set.prod_mono Ioo_subset_Ioc_self Subset.rfl
  have hd (r : ℝ) (hr : r ∈ Ioo 0 (b - a)) : HasDerivAt (backwardMassPairing g b u h) 0 r :=
    closed_conjugate_mass_hasDerivAt g hflow u h (hu.mono hsub) (hh.mono hsub) hueq hheq hr
  have hc : ContinuousOn (backwardMassPairing g b u h) (Ioc 0 (b - a)) :=
    closed_reversed_pairing_continuousOn g hflow Ioc_subset_Icc_self (fun r x => u r x * h r x)
      (hu.continuousOn.mul hh.continuousOn)
  have hdif : DifferentiableOn ℝ (backwardMassPairing g b u h) (interior (Ioc 0 (b - a))) := by
    intro r hr
    exact (hd r (by simpa only [interior_Ioc] using hr)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ioc (0 : ℝ) (b - a)) hc hdif
    (fun r hr => le_of_eq ((hd r (by simpa only [interior_Ioc] using hr)).deriv.symm))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ioc (0 : ℝ) (b - a)) hc hdif
    (fun r hr => le_of_eq (hd r (by simpa only [interior_Ioc] using hr)).deriv)
  rcases le_total s t with hst | hts
  · exact le_antisymm (hmono hs ht hst) (hanti hs ht hst)
  · exact le_antisymm (hanti ht hs hts) (hmono ht hs hts)

end RicciFlow.Analysis.Entropy
