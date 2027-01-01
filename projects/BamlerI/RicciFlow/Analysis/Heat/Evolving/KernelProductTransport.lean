/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConjugateProbability
import RicciFlow.Analysis.Heat.Evolving.KernelTwoPointEvolution
import Mathlib.MeasureTheory.Integral.Prod
/-!
# KernelProductTransport

Product expectation transport for the same supplied kernel. Compact continuity proves all Fubini
integrability; each one-factor transport follows from the actual conjugate PDE.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsEvolvingHeatKernel.continuous_parameter_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {X : Type*} [TopologicalSpace X] (φ : X × M → ℝ) (hφ : Continuous φ) :
    Continuous (fun p : X × M => kernelEvolution g K s (fun z => φ (p.1,z)) t p.2) := by
  rcases hst.eq_or_lt with rfl | hst
  · simpa only [kernelEvolution_self] using hφ
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hc : Continuous (fun p : (X × M) × M => K p.1.2 t p.2 s * φ (p.1.1,p.2)) :=
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
      (hφ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hh := continuousOn_integral_of_compact_support (μ := sliceVolume g s)
    (s := (univ : Set (X × M)))
    (f := fun (p : X × M) z => K p.2 t z s * φ (p.1,z)) isCompact_univ hc.continuousOn
    (fun _ _ _ h => (h (mem_univ _)).elim)
  have he : Continuous (fun p : X × M => ∫ z, K p.2 t z s * φ (p.1,z) ∂sliceVolume g s) :=
    continuousOn_univ.mp hh
  simpa only [kernelEvolution,ite_eq_right hst.ne'] using he

theorem IsEvolvingHeatKernel.twoPointKernelEvolution_eq_iterated
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (φ : M × M → ℝ) (hφ : Continuous φ) (x y : M) :
    twoPointKernelEvolution g K s φ t x y =
      kernelEvolution g K s (fun z => kernelEvolution g K s (fun w => φ (z,w)) t y) t x := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst htb x
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t y s) :=
    hK.isProbabilityMeasure_conjugate has hst htb y
  have hi := hφ.integrable_of_hasCompactSupport
    (μ := (conjugateKernelMeasure g K t x s).prod (conjugateKernelMeasure g K t y s))
    (HasCompactSupport.of_compactSpace _)
  rw [twoPointKernelEvolution,integral_prod _ hi,
    hK.kernelEvolution_eq_integral has hst htb x]
  apply integral_congr_ae
  filter_upwards with z
  exact (hK.kernelEvolution_eq_integral has hst htb y _).symm
end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsConjugateHeatProbability.twoPointKernelEvolution_transport
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    {k₁ k₂ : ℝ → M → ℝ} {ν₁ ν₂ : ℝ → ProbabilityMeasure M}
    (hν₁ : IsConjugateHeatProbability g a b k₁ ν₁)
    (hν₂ : IsConjugateHeatProbability g a b k₂ ν₂)
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hab : a < b) (φ : M × M → ℝ) (hφ : Continuous φ) :
    (∫ p, φ p ∂(ν₁ a : Measure M).prod (ν₂ a : Measure M)) =
      ∫ p : M × M, twoPointKernelEvolution g K a φ b p.1 p.2
        ∂(ν₁ b : Measure M).prod (ν₂ b : Measure M) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let A : M × M → ℝ := fun p => kernelEvolution g K a (fun w => φ (p.1,w)) b p.2
  let B : M × M → ℝ := fun p => twoPointKernelEvolution g K a φ b p.1 p.2
  have hA : Continuous A := hK.continuous_parameter_kernelEvolution le_rfl hab.le le_rfl φ hφ
  have hB : Continuous B :=
    (hK.continuousOn_twoPointKernelEvolution le_rfl hab φ hφ).comp_continuous
    (continuous_const.prodMk continuous_id) (fun p => ⟨⟨hab.le,le_rfl⟩,mem_univ p⟩)
  have hiφ := hφ.integrable_of_hasCompactSupport
    (μ := (ν₁ a : Measure M).prod (ν₂ a : Measure M)) (HasCompactSupport.of_compactSpace _)
  have hiA := hA.integrable_of_hasCompactSupport
    (μ := (ν₁ a : Measure M).prod (ν₂ b : Measure M)) (HasCompactSupport.of_compactSpace _)
  have hiB := hB.integrable_of_hasCompactSupport
    (μ := (ν₁ b : Measure M).prod (ν₂ b : Measure M)) (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z, ∫ w, φ (z,w) ∂(ν₂ a : Measure M) ∂(ν₁ a : Measure M) := integral_prod _ hiφ
    _ = ∫ z, ∫ y, A (z,y) ∂(ν₂ b : Measure M) ∂(ν₁ a : Measure M) := by
      apply integral_congr_ae
      filter_upwards with z
      exact hν₂.kernelEvolution_transport hg hK hab (fun w => φ (z,w))
        (hφ.comp (continuous_const.prodMk continuous_id))
    _ = ∫ y, ∫ z, A (z,y) ∂(ν₁ a : Measure M) ∂(ν₂ b : Measure M) :=
      integral_integral_swap hiA
    _ = ∫ y, ∫ x, kernelEvolution g K a (fun z => A (z,y)) b x
        ∂(ν₁ b : Measure M) ∂(ν₂ b : Measure M) := by
      apply integral_congr_ae
      filter_upwards with y
      exact hν₁.kernelEvolution_transport hg hK hab (fun z => A (z,y))
        (hA.comp (continuous_id.prodMk continuous_const))
    _ = ∫ y, ∫ x, B (x,y) ∂(ν₁ b : Measure M) ∂(ν₂ b : Measure M) := by
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with x
      exact (hK.twoPointKernelEvolution_eq_iterated le_rfl hab.le le_rfl φ hφ x y).symm
    _ = _ := (integral_prod_symm _ hiB).symm
end RicciFlow.Analysis.Heat.Evolving
