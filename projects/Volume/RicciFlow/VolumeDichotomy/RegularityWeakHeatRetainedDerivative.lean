/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationSpatial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # Integrability of the actual time derivative on the retained times -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- On a compact set of retained times, slice continuity and a uniform bound
on a fixed spatial compact make the actual time derivative product-integrable.
Its time sections are measurable for every spatial point by measurable_deriv.
No joint continuity of the time derivative is required. -/
theorem integrable_time_derivative_on_compact_retained_set
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {S : Set ℝ} (hS : IsCompact S) {K : Set X} (hK : IsCompact K) (F : ℝ → X → ℝ)
    (hs : ∀ t ∈ S, Continuous (fun x => deriv (fun s => F s x) t))
    (hz : ∀ t ∈ S, ∀ x ∉ K, deriv (fun s => F s x) t = 0)
    {B : ℝ} (hb : ∀ t ∈ S, ∀ x ∈ K, |deriv (fun s => F s x) t| ≤ B) :
    Integrable (fun z : ℝ × X => deriv (fun s => F s z.2) z.1)
      ((volume.restrict S).prod μ) := by
  classical
  let D := fun t x => S.indicator (deriv (fun s => F s x)) t
  have hd : Measurable (Function.uncurry D) := by
    have hsp (t : ℝ) : Continuous (fun x => D t x) := by
      by_cases ht : t ∈ S
      · simpa only [D,indicator_of_mem ht] using hs t ht
      · simpa only [D,indicator_of_notMem ht] using
          (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
    have htm (x : X) : Measurable (fun t => D t x) :=
      (measurable_deriv (fun s => F s x)).indicator hS.measurableSet
    exact (measurable_uncurry_of_continuous_of_measurable
      (u := fun x t => D t x) hsp htm).comp measurable_swap
  have hae : ∀ᵐ z ∂(volume.restrict S).prod μ, z.1 ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS.measurableSet)
  have heq : (fun z : ℝ × X => deriv (fun s => F s z.2) z.1) =ᵐ[(volume.restrict S).prod μ]
      Function.uncurry D := by
    filter_upwards [hae] with z ht
    simp [Function.uncurry,D,ht]
  let τ := volume.restrict S
  let : IsFiniteMeasure τ := ⟨by simpa [τ] using hS.measure_lt_top (μ := volume)⟩
  have hKμ : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hc : Integrable (K.indicator (fun _ : X => B)) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hKμ)
  have hi : Integrable (fun p : ℝ × X => K.indicator (fun _ : X => B) p.2) (τ.prod μ) :=
    hc.comp_snd _
  apply hi.mono' (hd.aestronglyMeasurable.congr heq.symm)
  filter_upwards [hae] with z ht
  by_cases hx : z.2 ∈ K
  · simpa only [indicator_of_mem hx,Real.norm_eq_abs] using hb z.1 ht z.2 hx
  · simp [indicator_of_notMem hx,hz z.1 ht z.2 hx]

end RicciFlow.VolumeDichotomy
