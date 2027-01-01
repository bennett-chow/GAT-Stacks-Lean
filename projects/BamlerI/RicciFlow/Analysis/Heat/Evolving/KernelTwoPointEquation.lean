/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelTwoPointEvolution
import RicciFlow.Analysis.IntegralKernel.TimeDerivative
import RicciFlow.Geometry.Operator.Laplacian.WeightedIntegral
import RicciFlow.Analysis.Parabolic.TwoPointComparison
/-!
# KernelTwoPointEquation

Actual two-point heat equation for the product evolution of a continuous cost. The same supplied
kernel is used in both factors; its PDE is differentiated through genuine integrals.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsEvolvingHeatKernel.twoPointKernelEvolution_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (ht : t ∈ Ioo s b)
    (φ : M × M → ℝ) (hφ : Continuous φ) (x y : M) :
    HasDerivAt (fun r => twoPointKernelEvolution g K s φ r x y)
      (laplacian (LeviCivita (g t)) (g t) (fun z => twoPointKernelEvolution g K s φ t z y) x +
        laplacian (LeviCivita (g t)) (g t)
          (fun z => twoPointKernelEvolution g K s φ t x z) y) t := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let μ := (sliceVolume g s).prod (sliceVolume g s)
  have hk := hK.smooth.contMDiff_spatial has ht.1 ht.2.le
  have hxk : ContMDiff (I.prod (I.prod I)) 𝓘(ℝ) ∞
      (fun p : M × (M × M) => K p.1 t p.2.1 s) :=
    hk.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))
  have hyk : ContMDiff (I.prod (I.prod I)) 𝓘(ℝ) ∞
      (fun p : M × (M × M) => K p.1 t p.2.2 s) :=
    hk.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  have hcx : Continuous (fun p : M × M => K x t p.1 s) :=
    hk.continuous.comp (continuous_const.prodMk continuous_fst)
  have hcy : Continuous (fun p : M × M => K y t p.2 s) :=
    hk.continuous.comp (continuous_const.prodMk continuous_snd)
  have hlx := laplacian_integral_mul_continuous (g t) μ _ hxk
    (fun p => φ p * K y t p.2 s) (hφ.mul hcy) x
  have hly := laplacian_integral_mul_continuous (g t) μ _ hyk
    (fun p => φ p * K x t p.1 s) (hφ.mul hcx) y
  have hex : (fun z => twoPointKernelEvolution g K s φ t z y) =
      (fun z => ∫ p, (φ p * K y t p.2 s) * K z t p.1 s ∂μ) := by
    funext z
    rw [hK.twoPointKernelEvolution_eq_integral has ht.1 ht.2.le]
    apply integral_congr_ae
    filter_upwards with p
    ring
  have hey : (fun z => twoPointKernelEvolution g K s φ t x z) =
      (fun z => ∫ p, (φ p * K x t p.1 s) * K z t p.2 s ∂μ) := by
    funext z
    rw [hK.twoPointKernelEvolution_eq_integral has ht.1 ht.2.le]
    apply integral_congr_ae
    filter_upwards with p
    ring
  rw [hex,hey,hlx.2,hly.2]
  have hmap : ContMDiff (𝓘(ℝ).prod (I.prod I))
      ((𝓘(ℝ).prod (I.prod I)).prod (I.prod I)) ∞
      (fun p : ℝ × M × M => ((p.1,x,y),p.2)) :=
    (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_const)).prodMk contMDiff_snd
  have hkt : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun p : ℝ × M × M => K x p.1 p.2.1 s * K y p.1 p.2.2 s)
      (Ioo s b ×ˢ univ) :=
    (hK.smooth.contMDiffOn_twoPointProduct has).comp hmap.contMDiffOn
      (fun p hp => ⟨⟨hp.1,mem_univ _⟩,mem_univ _⟩)
  have hd := hasDerivAt_integral_mul_continuous μ isOpen_Ioo _ hkt φ hφ ht
  have hde (p : M × M) :
      deriv (fun r => K x r p.1 s * K y r p.2 s) t =
        laplacian (LeviCivita (g t)) (g t) (fun z => K z t p.1 s) x * K y t p.2 s +
        K x t p.1 s * laplacian (LeviCivita (g t)) (g t) (fun z => K z t p.2 s) y := by
    exact (((hK.forward s t has ht.1 ht.2.le x p.1).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).mul
      ((hK.forward s t has ht.1 ht.2.le y p.2).hasDerivAt (Icc_mem_nhds ht.1 ht.2))).deriv
  have hval : (∫ p, φ p * deriv (fun r => K x r p.1 s * K y r p.2 s) t ∂μ) =
      (∫ p, (φ p * K y t p.2 s) * laplacian (LeviCivita (g t)) (g t)
        (fun z => K z t p.1 s) x ∂μ) +
      (∫ p, (φ p * K x t p.1 s) * laplacian (LeviCivita (g t)) (g t)
        (fun z => K z t p.2 s) y ∂μ) := by
    rw [← integral_add hlx.1 hly.1]
    apply integral_congr_ae
    filter_upwards with p
    rw [hde]
    ring
  rw [hval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hK.twoPointKernelEvolution_eq_integral has hr.1 hr.2.le φ x y

theorem IsEvolvingHeatKernel.twoPointHeatOperator_twoPointKernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (ht : t ∈ Ioo s b)
    (φ : M × M → ℝ) (hφ : Continuous φ) (x y : M) :
    twoPointHeatOperator g (twoPointKernelEvolution g K s φ) t x y = 0 := by
  unfold twoPointHeatOperator
  rw [(hK.twoPointKernelEvolution_hasDerivAt has ht φ hφ x y).deriv]
  ring
end RicciFlow.Analysis.Heat.Evolving
