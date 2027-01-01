/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBasepoint

/-! # Pointed entropy under a finite covering kernel comparison

At a fixed positive time gap, pushforward of the actual lifted probability
and domination by the pulled-back base density give the exact logarithmic
entropy gain. A finite-fiber sum of ordinary-volume kernel densities supplies
the domination. There is no division by the covering degree and no assertion
that the two numerical entropies agree. This isolates the entropy comparison
used by the orientable-cover step of Bamler III, §17.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Bamler.Entropy

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The exact pointed entropy gain on one lifted pole, for the actual supplied
kernels and their ordinary Riemannian-volume probabilities. -/
theorem pointedNashEntropy_sub_eq_integral_log_ratio_of_kernelMeasure_map
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : Continuous π) (q : N)
    (hmap : Measure.map π (conjugateKernelMeasure gLift KLift t q s) =
      conjugateKernelMeasure g K t (π q) s) :
    pointedNashEntropy gLift KLift s t q - pointedNashEntropy g K s t (π q) =
      ∫ y, Real.log (K (π q) t (π y) s / KLift q t y s)
        ∂conjugateKernelMeasure gLift KLift t q s := by
  let := hLift.isProbabilityMeasure_conjugate has hst.le htb q
  have hcLift := (kernelPotential_contMDiff hLift has hst htb q).continuous
  have hcBase := (kernelPotential_contMDiff hK has hst htb (π q)).continuous
  have hiLift := hcLift.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure gLift KLift t q s) (HasCompactSupport.of_compactSpace _)
  have hiBase := (hcBase.comp hπ).integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure gLift KLift t q s) (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ y, kernelPotential g K s t (π q) y
      ∂conjugateKernelMeasure g K t (π q) s) =
      ∫ y, kernelPotential g K s t (π q) (π y)
        ∂conjugateKernelMeasure gLift KLift t q s := by
    rw [← hmap]
    exact integral_map hπ.measurable.aemeasurable hcBase.aestronglyMeasurable
  rw [pointedNashEntropy_eq_integral_potential hLift has hst htb q,
    pointedNashEntropy_eq_integral_potential hK has hst htb (π q), hmean]
  calc
    _ = (∫ y, kernelPotential gLift KLift s t q y
          ∂conjugateKernelMeasure gLift KLift t q s) -
        (∫ y, kernelPotential g K s t (π q) (π y)
          ∂conjugateKernelMeasure gLift KLift t q s) := by ring
    _ = ∫ y, kernelPotential gLift KLift s t q y - kernelPotential g K s t (π q) (π y)
        ∂conjugateKernelMeasure gLift KLift t q s := (integral_sub hiLift hiBase).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => by
      rw [Real.log_div (hK.positive s t has hst htb (π q) (π y)).ne'
        (hLift.positive s t has hst htb q y).ne']
      simp only [kernelPotential]
      ring)

/-- A lifted density dominated by the pulled-back base density has at least
as large a pointed Nash entropy, with all kernels and probabilities retained. -/
theorem pointedNashEntropy_le_of_kernelMeasure_map_and_density_le
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : Continuous π) (q : N)
    (hmap : Measure.map π (conjugateKernelMeasure gLift KLift t q s) =
      conjugateKernelMeasure g K t (π q) s)
    (hdensity : ∀ y, KLift q t y s ≤ K (π q) t (π y) s) :
    pointedNashEntropy g K s t (π q) ≤ pointedNashEntropy gLift KLift s t q := by
  apply sub_nonneg.mp
  rw [pointedNashEntropy_sub_eq_integral_log_ratio_of_kernelMeasure_map
    hK hLift has hst htb hπ q hmap]
  apply integral_nonneg
  intro y
  exact Real.log_nonneg ((one_le_div (hLift.positive s t has hst htb q y)).mpr (hdensity y))

/-- In the finite-cover formula the base kernel is the sum of the lifted
ordinary-volume densities over the entire fiber. Its entropy is therefore no
larger than the entropy at the chosen lifted pole. -/
theorem pointedNashEntropy_le_of_finite_fiber_kernel_sum
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : Continuous π) (q : N)
    (hmap : Measure.map π (conjugateKernelMeasure gLift KLift t q s) =
      conjugateKernelMeasure g K t (π q) s)
    (fiber : N → Finset N) (hfiber : ∀ y, (fiber y : Set N) = π ⁻¹' {π y})
    (hsum : ∀ y, K (π q) t (π y) s = ∑ z ∈ fiber y, KLift q t z s) :
    pointedNashEntropy g K s t (π q) ≤ pointedNashEntropy gLift KLift s t q := by
  classical
  apply pointedNashEntropy_le_of_kernelMeasure_map_and_density_le
    hK hLift has hst htb hπ q hmap
  intro y
  rw [hsum y]
  apply Finset.single_le_sum (fun z _ => (hLift.positive s t has hst htb q z).le)
  change y ∈ (fiber y : Set N)
  rw [hfiber y]
  exact rfl

end RicciFlow.Bamler.Entropy
