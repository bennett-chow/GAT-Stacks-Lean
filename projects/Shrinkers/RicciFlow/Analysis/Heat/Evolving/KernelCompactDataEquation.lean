/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataRegularity
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives

/-! # The actual compact-data kernel integral satisfies the original heat equation -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The forward equation passes through the actual compact-data integral;
spatial and temporal differentiation use only the compact support of the datum. -/
theorem hasDerivAt_compactDataEvolution
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hforward : ∀ r ∈ Ioo s b, ∀ x y, HasDerivWithinAt (fun t => K x t y s)
      (laplacian (LeviCivita (g r)) (g r) (fun z => K z r y s) x) (Icc s b) r)
    (has : a ≤ s) (ht : t ∈ Ioo s b)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (x : M) :
    HasDerivAt (fun r => compactDataEvolution g K s f r x)
      (laplacian (LeviCivita (g t)) (g t) (compactDataEvolution g K s f t) x) t := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => K x p.1 p.2 s) (Ioo s b ×ˢ univ) :=
    hK.comp ((contMDiffOn_fst.prodMk (contMDiffOn_const (c := x))).prodMk
      ((contMDiffOn_const (c := s)).prodMk contMDiffOn_snd))
      (fun _ hp => ⟨has, hp.1.1, hp.1.2.le⟩)
  have hd := RicciFlow.Analysis.Integration.hasDerivAt_integral_mul_compact_support
    isOpen_Ioo (riemannianVolumeMeasure I M (g s)) _ hk f hf hc ht
  have hs : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : M × M => K p.1 t p.2 s) (univ ×ˢ univ) :=
    hK.comp (((contMDiffOn_const (c := t)).prodMk contMDiffOn_fst).prodMk
      ((contMDiffOn_const (c := s)).prodMk contMDiffOn_snd))
      (fun _ _ => ⟨has, ht.1, ht.2.le⟩)
  have hl := RicciFlow.Analysis.Integration.laplacian_integral_mul_compact_support
    isOpen_univ (g t) (riemannianVolumeMeasure I M (g s)) _ hs f hf hc (mem_univ x)
  have he : (fun r => compactDataEvolution g K s f r x) =ᶠ[𝓝 t]
      (fun r => ∫ y, f y * K x r y s ∂riemannianVolumeMeasure I M (g s)) := by
    filter_upwards [Ioi_mem_nhds ht.1] with r hr
    simp only [compactDataEvolution, ite_eq_right (show s < r from hr).ne', mul_comm]
  have hv : compactDataEvolution g K s f t =
      (fun z => ∫ y, f y * K z t y s ∂riemannianVolumeMeasure I M (g s)) := by
    funext z
    simp only [compactDataEvolution, ite_eq_right ht.1.ne', mul_comm]
  rw [hv, hl]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  apply integral_congr_ae
  filter_upwards [] with y
  rw [((hforward t ht x y).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]

end RicciFlow.Analysis.Heat.Evolving
