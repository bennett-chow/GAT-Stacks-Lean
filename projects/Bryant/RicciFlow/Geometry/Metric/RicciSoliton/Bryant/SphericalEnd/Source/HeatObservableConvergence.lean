/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceConcentrationLimit
import RicciFlow.MeasureTheory.Integral.VaryingSourceConvergence

/-! # Forward heat evolution of bounded moving observables in a measured flow limit -/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
  (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
  (k : ℕ → ι) (j : ι)

/-- Actual points of the approximating slices converge to every supported
point of a retained limit slice. -/
theorem exists_approximating_points_on_retained_slice (s : A) [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (k n)) (hj : (s : ℝ) ∈ C.times j) (hJ : (s : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (k n) j (μ (k n)) (μ j) J) atTop (𝓝 0))
    (x : (F j).Slice ⟨s, C.subset_domain j hj⟩)
    (hx : x ∈ ((μ j).probability ⟨s, C.subset_domain j hj⟩ : Measure _).support) :
    ∃ xn : ∀ n, (F (k n)).Slice ⟨s, C.subset_domain _ (hs n)⟩,
      Tendsto (fun n => C.embedding (k n) ⟨s, hs n⟩ (xn n)) atTop
        (𝓝 (C.embedding j ⟨s, hj⟩ x)) := by
  let β n := (μ (k n)).probability ⟨s, C.subset_domain _ (hs n)⟩
  let η := ((μ j).probability ⟨s, C.subset_domain j hj⟩).map (C.embedding j ⟨s, hj⟩)
  have hprob : Tendsto (fun n => (β n).map (C.embedding (k n) ⟨s, hs n⟩)) atTop (𝓝 η) := by
    apply tendsto_of_wassersteinOnePrimal_tendsto_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => bot_le) (fun n => C.wassersteinOnePrimal_le_fDistanceWithin_of_retained
        (k n) j (μ (k n)) (μ j) ⟨s, hs n, hj⟩ hJ)
  have hxs : C.embedding j ⟨s, hj⟩ x ∈ (η : Measure (C.Space s)).support :=
    Measure.mem_support_map_of_continuous _ (C.continuous_embedding j ⟨s, hj⟩) hx
  obtain ⟨xn, hxn⟩ := exists_tendsto_points_of_mem_support_map_limit β
    (fun n => C.embedding (k n) ⟨s, hs n⟩) (fun n => C.measurable_embedding _ _) hprob hxs
  exact ⟨xn, hxn⟩

set_option maxSynthPendingDepth 3 in
/-- At any pair of retained times, uniform boundedness and uniform spatial
Lipschitz constants allow the initial tests to vary along the sequence.
The limit heat operator is the actual backward kernel row from the specified
limit point. -/
theorem tendsto_kernel_integral_of_moving_tests (s t : A) [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (k n)) (ht : ∀ n, (t : ℝ) ∈ C.times (k n))
    (hjs : (s : ℝ) ∈ C.times j) (hjt : (t : ℝ) ∈ C.times j) (hst : s ≤ t)
    (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (k n) j (μ (k n)) (μ j) J) atTop (𝓝 0))
    {L : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (f : ∀ n, (F (k n)).Slice ⟨s, C.subset_domain _ (hs n)⟩ → ℝ)
    (hf : ∀ n, LipschitzWith L (f n)) (hb : ∀ n y, ‖f n y‖ ≤ B)
    (g : (F j).Slice ⟨s, C.subset_domain j hjs⟩ → ℝ)
    (ha : ∀ y, ∃ yn : ∀ n, (F (k n)).Slice ⟨s, C.subset_domain _ (hs n)⟩,
      Tendsto (fun n => C.embedding (k n) ⟨s, hs n⟩ (yn n)) atTop
        (𝓝 (C.embedding j ⟨s, hjs⟩ y)) ∧ Tendsto (fun n => f n (yn n)) atTop (𝓝 (g y)))
    (x : (F j).Slice ⟨t, C.subset_domain j hjt⟩)
    (hx : x ∈ ((μ j).probability ⟨t, C.subset_domain j hjt⟩ : Measure _).support)
    (xn : ∀ n, (F (k n)).Slice ⟨t, C.subset_domain _ (ht n)⟩)
    (hxn : Tendsto (fun n => C.embedding (k n) ⟨t, ht n⟩ (xn n)) atTop
      (𝓝 (C.embedding j ⟨t, hjt⟩ x))) :
    Tendsto (fun n => ∫ y, f n y ∂(F (k n)).kernel ⟨s, C.subset_domain _ (hs n)⟩
      ⟨t, C.subset_domain _ (ht n)⟩ hst (xn n)) atTop
      (𝓝 (∫ y, g y ∂(F j).kernel ⟨s, C.subset_domain j hjs⟩ ⟨t, C.subset_domain j hjt⟩ hst x)) := by
  have hrow := C.tendsto_kernelTransportCost_of_supported_target μ k j s t hs ht hjs hjt hst
    hsJ htJ hd x hx xn hxn
  let α n := (F (k n)).kernelProbability ⟨s, C.subset_domain _ (hs n)⟩
    ⟨t, C.subset_domain _ (ht n)⟩ hst (xn n)
  let β := (F j).kernelProbability ⟨s, C.subset_domain j hjs⟩ ⟨t, C.subset_domain j hjt⟩ hst x
  exact tendsto_integral_of_varying_isometric_sources
    (X := fun n => (F (k n)).Slice ⟨s, C.subset_domain _ (hs n)⟩)
    (Y := (F j).Slice ⟨s, C.subset_domain j hjs⟩) (Z := C.Space s) α β
    (fun n => C.embedding (k n) ⟨s, hs n⟩) (fun n => C.isometry_embedding _ _)
    (C.embedding j ⟨s, hjs⟩) (C.isometry_embedding _ _) f hf hB hb g hrow ha

end Bamler.MetricFlow.Correspondence
