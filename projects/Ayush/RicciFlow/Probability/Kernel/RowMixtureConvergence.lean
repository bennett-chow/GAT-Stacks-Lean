/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Kernel.MixtureConvergence
/-! # Weak limits of mixtures with a point-dependent limiting kernel
Bounded continuous tests and dominated convergence pass rowwise weak convergence
through any fixed probability mixture. No moment or spatial continuity is needed.
-/
open MeasureTheory ProbabilityTheory Filter Topology

namespace ProbabilityTheory.Kernel
/-- Weak convergence at every source point passes through any fixed probability
mixture, with the mixture of the actual limiting Markov kernel as limit. -/
theorem tendsto_comp_toProbabilityMeasure_of_row_tendsto
    {X Y ι : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {l : Filter ι} [l.IsCountablyGenerated]
    {κ : ι → Kernel X Y} [∀ i, IsMarkovKernel (κ i)]
    {κ₀ : Kernel X Y} [IsMarkovKernel κ₀]
    (h : ∀ x, Tendsto (fun i => (κ i x).toProbabilityMeasure) l
      (𝓝 (κ₀ x).toProbabilityMeasure))
    (ρ : Measure X) [IsProbabilityMeasure ρ] :
    Tendsto (fun i => (κ i ∘ₘ ρ).toProbabilityMeasure) l
      (𝓝 (κ₀ ∘ₘ ρ).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hrow (x : X) :
      Tendsto (fun i => ∫ y, f y ∂κ i x) l (𝓝 (∫ y, f y ∂κ₀ x)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h x) f
  have hcomp (i : ι) :
      ∫ y, f y ∂((κ i ∘ₘ ρ).toProbabilityMeasure : Measure Y) =
        ∫ x, ∫ y, f y ∂κ i x ∂ρ :=
    Measure.integral_kernel_comp ρ (κ i) f (f.integrable _)
  have hcomp₀ :
      ∫ y, f y ∂((κ₀ ∘ₘ ρ).toProbabilityMeasure : Measure Y) =
        ∫ x, ∫ y, f y ∂κ₀ x ∂ρ :=
    Measure.integral_kernel_comp ρ κ₀ f (f.integrable _)
  simp_rw [hcomp, hcomp₀]
  exact tendsto_integral_filter_of_dominated_convergence (μ := ρ)
    (F := fun i x => ∫ y, f y ∂κ i x) (f := fun x => ∫ y, f y ∂κ₀ x)
    (fun _ => ‖f‖)
    (Eventually.of_forall fun i =>
      ((f.continuous.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
        (κ := κ i)).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun x =>
      (norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)).trans
        (by simp))
    (integrable_const _) (ae_of_all _ hrow)
end ProbabilityTheory.Kernel
