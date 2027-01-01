/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import RicciFlow.Probability.Kernel.Integral

/-!
# Weak convergence of kernel mixtures

Suppose the rows `κᵢ x` of a family of Markov kernels converge weakly to a common probability
measure `p` for every `x`. Then every mixture `κᵢ ∘ₘ ρ` of a probability measure `ρ` converges
weakly to `p`. The proof uses bounded continuous tests and dominated convergence.

Consequently, a probability measure `ρ` invariant under the kernels, `κᵢ ∘ₘ ρ = ρ`, equals `p`.
This is the uniqueness step for Markov operators whose iterates from every point mass converge to a
common limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace ProbabilityTheory.Kernel

variable {X Y ι : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {l : Filter ι} [l.IsCountablyGenerated]
  {κ : ι → Kernel X Y} [∀ i, IsMarkovKernel (κ i)] {p : ProbabilityMeasure Y}

/-- If every row of a family of Markov kernels converges weakly to `p`, then every mixture of the
kernels converges weakly to `p`. -/
theorem tendsto_comp_toProbabilityMeasure
    (h : ∀ x, Tendsto (fun i => (κ i x).toProbabilityMeasure) l (𝓝 p))
    (ρ : Measure X) [IsProbabilityMeasure ρ] :
    Tendsto (fun i => (κ i ∘ₘ ρ).toProbabilityMeasure) l (𝓝 p) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hrow (x : X) :
      Tendsto (fun i => ∫ y, f y ∂κ i x) l (𝓝 (∫ y, f y ∂(p : Measure Y))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h x) f
  have hcomp (i : ι) :
      ∫ y, f y ∂((κ i ∘ₘ ρ).toProbabilityMeasure : Measure Y) = ∫ x, ∫ y, f y ∂κ i x ∂ρ :=
    Measure.integral_kernel_comp ρ (κ i) f (f.integrable _)
  simp_rw [hcomp]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := ρ)
    (F := fun i x => ∫ y, f y ∂κ i x) (f := fun _ => ∫ y, f y ∂(p : Measure Y))
    (fun _ => ‖f‖)
    (Eventually.of_forall fun i =>
      ((f.continuous.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
        (κ := κ i)).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun x =>
      (norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)).trans
        (by simp))
    (integrable_const _) (ae_of_all _ hrow)
  simpa using hlim

/-- A probability measure invariant under a family of Markov kernels whose rows all converge weakly
to `p` is `p`. -/
theorem eq_of_comp_eq [HasOuterApproxClosed Y] [BorelSpace Y] [l.NeBot]
    {κ : ι → Kernel Y Y} [∀ i, IsMarkovKernel (κ i)]
    (h : ∀ y, Tendsto (fun i => (κ i y).toProbabilityMeasure) l (𝓝 p))
    {ρ : Measure Y} [IsProbabilityMeasure ρ] (hρ : ∀ᶠ i in l, κ i ∘ₘ ρ = ρ) :
    ρ = p := by
  have hlim := tendsto_comp_toProbabilityMeasure h ρ
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hf
  filter_upwards [hρ] with i hi
  simp [hi]

end ProbabilityTheory.Kernel
