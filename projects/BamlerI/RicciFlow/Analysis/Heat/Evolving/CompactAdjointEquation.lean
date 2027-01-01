/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactAdjointRegularity
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives

/-! # The actual compact terminal-data integral satisfies the conjugate equation -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The earlier-variable conjugate equation passes through the actual
compact terminal-data integral. All differentiated kernels are integrable
because the terminal datum has compact support. -/
theorem hasDerivAt_compactAdjointEvolution
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hearlier : ∀ r ∈ Ioo a t, ∀ x y, HasDerivWithinAt (fun s => K x t y s)
      (-laplacian (LeviCivita (g r)) (g r) (fun z => K x t z r) y -
        volumeRateWithin g a b r y * K x t y r) (Icc a t) r)
    (htb : t ≤ b) (hs : s ∈ Ioo a t)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (y : M) :
    HasDerivAt (fun r => compactAdjointEvolution g K t f r y)
      (-laplacian (LeviCivita (g s)) (g s) (compactAdjointEvolution g K t f s) y -
        volumeRateWithin g a b s y * compactAdjointEvolution g K t f s y) s := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => K p.2 t y p.1) (Ioo a t ×ˢ univ) :=
    hK.comp (((contMDiffOn_const (c := t)).prodMk contMDiffOn_snd).prodMk
      (contMDiffOn_fst.prodMk (contMDiffOn_const (c := y))))
      (fun _ hp => ⟨hp.1.1.le, hp.1.2, htb⟩)
  have hd := RicciFlow.Analysis.Integration.hasDerivAt_integral_mul_compact_support
    isOpen_Ioo (riemannianVolumeMeasure I M (g t)) _ hk f hf hc hs
  have hspace : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : M × M => K p.2 t p.1 s) (univ ×ˢ univ) :=
    hK.comp (((contMDiffOn_const (c := t)).prodMk contMDiffOn_snd).prodMk
      ((contMDiffOn_const (c := s)).prodMk contMDiffOn_fst))
      (fun _ _ => ⟨hs.1.le, hs.2, htb⟩)
  have hl := RicciFlow.Analysis.Integration.laplacian_integral_mul_compact_support
    isOpen_univ (g s) (riemannianVolumeMeasure I M (g t)) _ hspace f hf hc (mem_univ y)
  have hiL := RicciFlow.Analysis.Integration.integrable_mul_laplacian_compact_support
    isOpen_univ (g s) (riemannianVolumeMeasure I M (g t)) _ hspace f hf hc (mem_univ y)
  dsimp only at hiL hl
  have hiK : Integrable (fun x => f x * K x t y s)
      (riemannianVolumeMeasure I M (g t)) := by
    have hcont := hf.mul (contMDiff_kernel_later_slice hK hs.1.le hs.2 htb y).continuous
    exact hcont.integrable_of_hasCompactSupport hc.mul_right
  have he : (fun r => compactAdjointEvolution g K t f r y) =ᶠ[𝓝 s]
      (fun r => ∫ x, f x * K x t y r ∂riemannianVolumeMeasure I M (g t)) := by
    filter_upwards [Iio_mem_nhds hs.2] with r hr
    simp only [compactAdjointEvolution, ite_eq_right (show r < t from hr).ne, mul_comm]
  have hv : compactAdjointEvolution g K t f s =
      (fun z => ∫ x, f x * K x t z s ∂riemannianVolumeMeasure I M (g t)) := by
    funext z
    simp only [compactAdjointEvolution, ite_eq_right hs.2.ne, mul_comm]
  rw [hv, hl]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  calc
    _ = ∫ x, -(f x * laplacian (LeviCivita (g s)) (g s) (fun z => K x t z s) y) -
        volumeRateWithin g a b s y * (f x * K x t y s)
        ∂riemannianVolumeMeasure I M (g t) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [((hearlier s hs x y).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
      ring
    _ = _ := by
      have hsplit := integral_sub hiL.neg (hiK.const_mul (volumeRateWithin g a b s y))
      simpa only [Pi.neg_apply, integral_neg, integral_const_mul] using hsplit

end RicciFlow.Analysis.Heat.Evolving
