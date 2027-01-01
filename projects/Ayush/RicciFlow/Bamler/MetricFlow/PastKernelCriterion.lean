/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelGapConvergence
import RicciFlow.Bamler.MetricFlow.KernelGapTwoPoint
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Topology.Order.GreatestLeftLimit
/-! # Past continuity and terminal kernel distances
The corrected journal (4.22) tests all points of the terminal slice, equivalently
the intrinsic support of the past restriction. The universal quantification over
time subsets and conjugate heat flows in Definition 4.7 is retained.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The terminal kernel-gap condition tests the whole terminal slice and implies
past continuity on every tested time subset. -/
theorem isPastContinuousAt_of_tendsto_kernelTransportGap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hgap : ∀ p : F.Slice t₀ × F.Slice t₀,
      Tendsto (fun s : ↥(I ∩ Iic (t₀ : ℝ)) =>
        F.kernelTransportGap ⟨s, s.property.1⟩ t₀ s.property.2 p)
        (comap (fun s : ↥(I ∩ Iic (t₀ : ℝ)) => (s : ℝ)) (𝓝 (t₀ : ℝ))) (𝓝 0)) :
    F.IsPastContinuousAt t₀ := by
  intro J hJP h₀ μ hfin
  let P := I ∩ Iic (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := (F.restrict hPI).restrict hJP
  let tJ : J := ⟨t₀, h₀⟩
  have hi : Tendsto (fun s : J => (⟨s, hJP s.property⟩ : P)) (𝓝 tJ)
      (comap (fun s : P => (s : ℝ)) (𝓝 (t₀ : ℝ))) :=
    tendsto_comap_iff.mpr (continuous_subtype_val.tendsto tJ)
  exact μ.tendsto_mean_of_tendsto_kernelTransportGap G
    ((hF.restrict F hPI).restrict (F.restrict hPI) hJP) μ tJ
    (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin tJ))
    (𝓝 tJ) id (fun s => (hJP s.property).2) (continuous_subtype_val.tendsto tJ)
    (fun p => (hgap p).comp hi)
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- At a greatest time, universal continuity forces every pointwise kernel gap
to vanish, tested by an actual equal-weight terminal pair. -/
theorem IsTimeContinuousAt.tendsto_kernelTransportGap_of_greatest
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t₀ : I) (h₀ : ∀ s : I, s ≤ t₀) (hc : F.IsTimeContinuousAt t₀)
    (x y : F.Slice t₀) :
    Tendsto (fun s : I => F.kernelTransportGap s t₀ (h₀ s) (x, y))
      (𝓝 t₀) (𝓝 0) := by
  let ν := F.conjugateHeatFlowOfTerminal t₀ h₀ (uniformPair x y)
  have hν₀ : ν.probability t₀ = uniformPair x y :=
    F.conjugateHeatFlowOfTerminal_terminal t₀ h₀ (uniformPair x y)
  have hfin₀ : metricVariance (ν.probability t₀ : Measure (F.Slice t₀))
      (ν.probability t₀) ≠ ∞ := by
    rw [hν₀]
    exact metricVariance_uniformPair_ne_top x y
  have hfin (s : I) : metricVariance (ν.probability s : Measure (F.Slice s))
      (ν.probability s) ≠ ∞ :=
    ν.variance_ne_top_of_le F hF ν s t₀ (h₀ s) hfin₀
  have hmean := hc I (subset_refl I) t₀.property ν hfin
  let m : I → ℝ := fun s =>
    (metricMeanDistance (ν.probability s : Measure (F.Slice s)) (ν.probability s)).toReal
  change ContinuousAt m t₀ at hmean
  have hD : Tendsto (fun s => m t₀ - m s) (𝓝 t₀) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := m t₀)).sub hmean.tendsto
  let C : I → ℝ := fun s => Real.sqrt ((H : ℝ) * ((t₀ : ℝ) - s))
  have hC : Tendsto C (𝓝 t₀) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (H : ℝ))).mul
      ((tendsto_const_nhds (x := (t₀ : ℝ))).sub
        (continuous_subtype_val.tendsto t₀))).sqrt
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using h
  have hupper : Tendsto (fun s => 2 * (m t₀ - m s + C s)) (𝓝 t₀) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (hD.add hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun s => F.kernelTransportGap_nonneg s t₀ (h₀ s) (x, y))
  intro s
  have hh := ν.integral_kernelTransportGap_sub_le F hF ν s t₀ (h₀ s)
    (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ hfin₀)
  have hg : (∫ z, ∫ w, F.kernelTransportGap s t₀ (h₀ s) (z, w)
      ∂(ν.probability t₀ : Measure (F.Slice t₀))
      ∂(ν.probability t₀ : Measure (F.Slice t₀))) =
      F.kernelTransportGap s t₀ (h₀ s) (x, y) / 2 := by
    rw [hν₀]
    exact F.integral_kernelTransportGap_uniformPair s t₀ (h₀ s) x y
  rw [hg] at hh
  change _ - C s ≤ m t₀ - m s at hh
  linarith
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Past continuity is equivalent to vanishing kernel transport gaps for all
points of the terminal slice, the support of the past restriction. -/
theorem isPastContinuousAt_iff_tendsto_kernelTransportGap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      ∀ p : F.Slice t₀ × F.Slice t₀,
        Tendsto (fun s : ↥(I ∩ Iic (t₀ : ℝ)) =>
          F.kernelTransportGap ⟨s, s.property.1⟩ t₀ s.property.2 p)
          (comap (fun s : ↥(I ∩ Iic (t₀ : ℝ)) => (s : ℝ)) (𝓝 (t₀ : ℝ))) (𝓝 0) := by
  refine ⟨?_, F.isPastContinuousAt_of_tendsto_kernelTransportGap hF t₀⟩
  intro hc p
  let P := I ∩ Iic (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  have h := hc.tendsto_kernelTransportGap_of_greatest G (hF.restrict F hPI)
    T (fun s => s.property.2) p.1 p.2
  change Tendsto (fun s : P => F.kernelTransportGap ⟨s, s.property.1⟩
    t₀ s.property.2 p) (𝓝 T) (𝓝 0) at h
  simpa only [nhds_subtype] using h

/-- Corrected journal (4.22): test every pair in the terminal slice, equivalently
every pair in the intrinsic support of the past restriction at its greatest time. -/
theorem isPastContinuousAt_iff_tendsto_kernelDistance
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      ∀ x y : F.Slice t₀,
        Tendsto (fun s : ↥(I ∩ Iic (t₀ : ℝ)) =>
          (wassersteinOnePrimal
            (F.kernelProbability ⟨s, s.property.1⟩ t₀ s.property.2 x)
            (F.kernelProbability ⟨s, s.property.1⟩ t₀ s.property.2 y)).toReal)
          (comap (fun s : ↥(I ∩ Iic (t₀ : ℝ)) => (s : ℝ)) (𝓝 (t₀ : ℝ)))
          (𝓝 (dist x y)) := by
  rw [F.isPastContinuousAt_iff_tendsto_kernelTransportGap hF t₀]
  constructor
  · intro h x y
    have hh := (tendsto_const_nhds (x := dist x y)).sub (h (x, y))
    simpa only [kernelTransportGap, sub_sub_cancel, sub_zero] using hh
  · intro h p
    have hh := (tendsto_const_nhds (x := dist p.1 p.2)).sub (h p.1 p.2)
    simpa only [kernelTransportGap, sub_self] using hh
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The strict left-limit formulation of corrected journal (4.22). -/
theorem isPastContinuousAt_iff_tendsto_kernelDistance_left
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      ∀ x y : F.Slice t₀,
        Tendsto (fun s : ↥(I ∩ Iic (t₀ : ℝ)) =>
          (wassersteinOnePrimal
            (F.kernelProbability ⟨s, s.property.1⟩ t₀ s.property.2 x)
            (F.kernelProbability ⟨s, s.property.1⟩ t₀ s.property.2 y)).toReal)
          (comap (fun s : ↥(I ∩ Iic (t₀ : ℝ)) => (s : ℝ)) (𝓝[<] (t₀ : ℝ)))
          (𝓝 (dist x y)) := by
  rw [F.isPastContinuousAt_iff_tendsto_kernelDistance hF t₀]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  let P := I ∩ Iic (t₀ : ℝ)
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  let f : P → ℝ := fun s =>
    (wassersteinOnePrimal
      (F.kernelProbability ⟨s, s.property.1⟩ t₀ s.property.2 x)
      (F.kernelProbability ⟨s, s.property.1⟩ t₀ s.property.2 y)).toReal
  have hf : f T = dist x y := by
    have hx : F.kernelProbability t₀ t₀ le_rfl x = (Measure.dirac x).toProbabilityMeasure := by
      apply Subtype.ext
      simp [kernelProbability, F.kernel_refl, Kernel.id_apply]
    have hy : F.kernelProbability t₀ t₀ le_rfl y = (Measure.dirac y).toProbabilityMeasure := by
      apply Subtype.ext
      simp [kernelProbability, F.kernel_refl, Kernel.id_apply]
    change (wassersteinOnePrimal (F.kernelProbability t₀ t₀ le_rfl x)
      (F.kernelProbability t₀ t₀ le_rfl y)).toReal = _
    rw [hx, hy, wassersteinOnePrimal_dirac]
    simpa only [Measure.coe_toProbabilityMeasure, lintegral_dirac] using (dist_edist x y).symm
  have h := Filter.tendsto_comap_nhds_iff_nhdsLT_of_greatest T
    (fun s => s.property.2) f
  rw [hf] at h
  exact h
end Bamler.MetricFlow
