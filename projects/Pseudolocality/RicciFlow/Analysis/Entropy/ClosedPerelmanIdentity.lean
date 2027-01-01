/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedEntropyDerivative
import RicciFlow.Analysis.Entropy.SlicePerelmanWeighted
import RicciFlow.Analysis.Entropy.ConjugateEntropySource
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Exact weighted Perelman identity for arbitrary conjugate densities -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact original weighted identity, for arbitrary signed heat weights
and arbitrary positive conjugate solutions. No kernel or unit-mass premise. -/
theorem closed_perelman_pairing_eq_entropy_deriv
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn g (Icc a b)) (u h : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioo 0 (b - a) ×ˢ univ))
    (hpos : ∀ τ ∈ Ioo 0 (b - a), ∀ x, 0 < u τ x)
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    (hheq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) :
    backwardPerelmanPairing g b u h τ =
      τ * deriv (backwardEntropyPairing g b u h) τ + backwardEntropyPairing g b u h τ -
        (Module.finrank ℝ E : ℝ) / 2 * backwardMassPairing g b u h τ -
        2 * τ * backwardLaplacianPairing g b u h τ := by
  have hus := hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨hτ, mem_univ x⟩)
  have hhs := hh.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨hτ, mem_univ x⟩)
  have he := integral_slicePerelmanV_mul (g (b - τ)) (u := u τ) (h := h τ) hus (hpos τ hτ) hhs hτ.1
  have hd := (closed_entropy_pairing_hasDerivAt g hab hflow u h hu hh hpos hueq hheq hτ).deriv
  rw [hd]
  unfold backwardPerelmanPairing backwardEntropyPairing backwardMassPairing
    backwardLaplacianPairing
  rw [he]
  field_simp [hτ.1.ne']
  ring

end RicciFlow.Analysis.Entropy
