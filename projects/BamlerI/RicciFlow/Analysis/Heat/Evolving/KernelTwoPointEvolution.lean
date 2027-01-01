/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelForwardContinuity
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
/-!
# KernelTwoPointEvolution

Actual two-point evolution by the product of two conjugate probabilities of the same kernel.
Closed continuity and interior smoothing are derived from the supplied contract; existence
remains separate.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual evolution of a two-point cost by the product of the two conjugate
probabilities of the same supplied kernel. -/
def twoPointKernelEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s : ℝ) (φ : M × M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  ∫ p, φ p ∂(conjugateKernelMeasure g K t x s).prod (conjugateKernelMeasure g K t y s)

@[simp] theorem twoPointKernelEvolution_self (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s : ℝ) (φ : M × M → ℝ) (x y : M) :
    twoPointKernelEvolution g K s φ s x y = φ (x,y) := by
  simp only [twoPointKernelEvolution,conjugateKernelMeasure_self,Measure.dirac_prod_dirac,
    integral_dirac]

theorem IsEvolvingHeatKernel.continuousOn_twoPointKernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsb : s < b)
    (φ : M × M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (fun p : ℝ × M × M => twoPointKernelEvolution g K s φ p.1 p.2.1 p.2.2)
      (Icc s b ×ˢ univ) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hx := (hK.continuousOn_forwardKernelProbabilityFamily has hsb).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    (fun p (hp : p ∈ Icc s b ×ˢ (univ : Set (M × M))) => ⟨hp.1,mem_univ _⟩)
  have hy := (hK.continuousOn_forwardKernelProbabilityFamily has hsb).comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
    (fun p (hp : p ∈ Icc s b ×ˢ (univ : Set (M × M))) => ⟨hp.1,mem_univ _⟩)
  have hp := ProbabilityMeasure.continuous_prod.comp_continuousOn (hx.prodMk hy)
  have he := (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨φ,hφ⟩ : C(M × M,ℝ))).comp_continuousOn hp
  apply he.congr
  intro p hp
  simp only [Function.comp_def,ProbabilityMeasure.toMeasure_prod,
    coe_forwardKernelProbabilityFamily hK has (p.1,p.2.1) hp.1,
    coe_forwardKernelProbabilityFamily hK has (p.1,p.2.2) hp.1]
  rfl
end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsEvolvingHeatKernel.twoPointKernelEvolution_eq_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M × M → ℝ) (x y : M) :
    twoPointKernelEvolution g K s φ t x y =
      ∫ p : M × M, φ p * (K x t p.1 s * K y t p.2 s)
        ∂(sliceVolume g s).prod (sliceVolume g s) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hc (z : M) : Continuous (fun w => K z t w s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [twoPointKernelEvolution,conjugateKernelMeasure_of_lt g K hst,
    conjugateKernelMeasure_of_lt g K hst,prod_withDensity
      (hc x).measurable.ennreal_ofReal (hc y).measurable.ennreal_ofReal]
  have hm : Measurable (fun p : M × M =>
      ENNReal.ofReal (K x t p.1 s) * ENNReal.ofReal (K y t p.2 s)) :=
    ((hc x).measurable.ennreal_ofReal.comp measurable_fst).mul
      ((hc y).measurable.ennreal_ofReal.comp measurable_snd)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall (fun p => ENNReal.mul_lt_top (by simp) (by simp)))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (hK.positive s t has hst htb _ _).le,smul_eq_mul,mul_comm]
end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
theorem KernelSmoothOn.contMDiffOn_twoPointProduct
    {K : KernelFunction M} {a b s : ℝ} (hK : KernelSmoothOn (I := I) K a b)
    (has : a ≤ s) :
    ContMDiffOn ((𝓘(ℝ).prod (I.prod I)).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun p : (ℝ × M × M) × (M × M) =>
        K p.1.2.1 p.1.1 p.2.1 s * K p.1.2.2 p.1.1 p.2.2 s)
      ((Ioo s b ×ˢ univ) ×ˢ univ) := by
  have hf1 : ContMDiff ((𝓘(ℝ).prod (I.prod I)).prod (I.prod I))
      ((𝓘(ℝ).prod I).prod (𝓘(ℝ).prod I)) ∞
      (fun p : (ℝ × M × M) × (M × M) => ((p.1.1,p.1.2.1),(s,p.2.1))) := by
    exact ((contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst))).prodMk
        (contMDiff_const.prodMk (contMDiff_fst.comp contMDiff_snd))
  have hf2 : ContMDiff ((𝓘(ℝ).prod (I.prod I)).prod (I.prod I))
      ((𝓘(ℝ).prod I).prod (𝓘(ℝ).prod I)) ∞
      (fun p : (ℝ × M × M) × (M × M) => ((p.1.1,p.1.2.2),(s,p.2.2))) := by
    exact ((contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst))).prodMk
        (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_snd))
  have h1 := hK.contMDiffOn.comp hf1.contMDiffOn
    (fun p (hp : p ∈ ((Ioo s b ×ˢ univ) ×ˢ (univ : Set (M × M)))) =>
      ⟨has,hp.1.1.1,hp.1.1.2.le⟩)
  have h2 := hK.contMDiffOn.comp hf2.contMDiffOn
    (fun p (hp : p ∈ ((Ioo s b ×ˢ univ) ×ˢ (univ : Set (M × M)))) =>
      ⟨has,hp.1.1.1,hp.1.1.2.le⟩)
  exact h1.mul h2

variable [I.Boundaryless]
theorem IsEvolvingHeatKernel.contMDiffOn_twoPointKernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (φ : M × M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun p : ℝ × M × M => twoPointKernelEvolution g K s φ p.1 p.2.1 p.2.2)
      (Ioo s b ×ˢ univ) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hh := ContMDiffOn.integral_smul_continuous (isOpen_Ioo.prod isOpen_univ)
    ((sliceVolume g s).prod (sliceVolume g s)) _
    (hK.smooth.contMDiffOn_twoPointProduct has) φ hφ
  apply hh.congr
  intro p hp
  exact hK.twoPointKernelEvolution_eq_integral has hp.1.1 hp.1.2.le φ p.2.1 p.2.2
end RicciFlow.Analysis.Heat.Evolving
