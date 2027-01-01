/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHull
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
/-! # Strict convergence on the compact intervals of the interval domain
Journal Theorem 6.13 on compact time-intervals, with the compact intervals of journal
Definitions 6.7 and 6.10 taken in the interval domain. Let metric flow pairs over an interval
limit domain `I none` converge within a correspondence on compact time-intervals, uniformly over
a set containing an embedded time `T`, and let probabilities at `T` converge strictly within the
correspondence, the limit of finite first moment. Then the flows they generate on the closed
pasts of `T` converge on every compact interval of `I none ∩ Iic T`, not only on the compact
intervals of the conull time set `(P none).times ∩ Iic T`, and the probabilities converge on
every compact interval of `I none ∩ Iio T`. The same holds for points converging strictly.
Through `ConjugateFlowConvergesWithinOnCompactsIn.onCompacts` and the measure and point bridges,
each statement implies the corresponding literal statement of `StrictConvergenceTheorems`.
The hull forms feed the proof of journal Theorem 6.20 in `ConjugateFlowHullKernel`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- An embedded limit time belongs to the interval domain of the limit pair. -/
private theorem mem_interval_of_mem_times {T : ℝ} (hT : T ∈ C.times none) : T ∈ I none :=
  (P none).subset (C.subset_domain none hT)

/-- On a compact interval of the limit interval domain, the retained times are embedded times of
the limit pair. -/
private theorem inter_Icc_subset_times (h : ConvergesWithinOnCompacts P C J) {a b : ℝ}
    (hab : Icc a b ⊆ I none) : J ∩ Icc a b ⊆ (P none).times := by
  obtain ⟨n, hn⟩ := (h a b hab).2.1.exists
  exact fun t ht => C.subset_domain none (hn.2 ht).2

/-- **Journal Theorem 6.13(a)**, stronger form, on the compact intervals of the interval domain:
over an interval limit domain, the flows generated on the closed pasts of `T` by probabilities
converging strictly converge within the correspondence on every compact interval of
`I none ∩ Iic T`, uniformly over the retained times not after `T`. -/
theorem ConvergesWithinOnCompacts.conjugateFlowConvergesWithinOnCompactsIn_terminalFlow
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {T : ℝ}
    (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    ConjugateFlowConvergesWithinOnCompactsIn C (fun o => (P o).times ∩ Iic T)
      (fun _ => inter_subset_left) (C.terminalFlow hT μ) (J ∩ Iic T) (I none ∩ Iic T) := by
  intro a b hab
  have hTI : T ∈ I none := mem_interval_of_mem_times (hT none)
  obtain ⟨a', ha'T, ha', hab'⟩ := exists_window_of_subset (fun t ht => ht.2) hab
    inter_subset_left hTI
  have hJP := inter_Icc_subset_times h fun t ht => (hab ht).1
  exact C.conjugateFlowConvergesWithin_window (fun o => (P o).conjugate) hT hTJ ha'T
    ((P none).fullSupport _) (h a' T (hI.out ha' hTI)).2.2 μ hμ hmom
    (S' := fun o => (P o).times ∩ Iic T) (fun _ => inter_subset_left) (fun _ _ ht => ht.2)
    hab' (fun _ _ ht => ht.1) (fun t ht => ⟨ht.1.1, ht.2⟩)
    fun t ht => ⟨hJP ⟨ht.1.1, ht.2⟩, ht.1.2⟩

/-- **Journal Theorem 6.13(a)** on the compact intervals of the interval domain: over an interval
limit domain, probabilities at `T` converging strictly, the limit of finite first moment,
converge within the correspondence on every compact interval of `I none ∩ Iio T`. -/
theorem ConvergesWithinOnCompacts.measureConvergesWithinIn (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    C.MeasureConvergesWithinIn (fun o => ⟨T, C.subset_domain o (hT o)⟩) μ J (I none ∩ Iio T) := by
  refine ⟨tendsto_const_nhds, fun a b hab => ?_⟩
  have hTI : T ∈ I none := mem_interval_of_mem_times (hT none)
  obtain ⟨a', ha'T, ha', hab'⟩ := exists_window_of_subset
    (fun t ht => (show t < T from ht.2).le) hab inter_subset_left hTI
  have hJP := inter_Icc_subset_times h fun t ht => (hab ht).1
  exact C.conjugateFlowConvergesWithin_window (fun o => (P o).conjugate) hT hTJ ha'T
    ((P none).fullSupport _) (h a' T (hI.out ha' hTI)).2.2 μ hμ hmom
    (S' := fun o => (P o).times ∩ Iio T) (fun _ => inter_subset_left)
    (fun _ t ht => mem_Iic.mpr (show t < T from ht.2).le) hab'
    (fun _ _ ht => ⟨ht.1.1, (hab ht.2).2⟩) subset_rfl
    fun t ht => ⟨hJP ht, (hab ht.2).2⟩

private theorem dirac_moment {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] (x : X) :
    wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac x).toProbabilityMeasure ≠ ∞ := by
  rw [wassersteinOnePrimal_self]
  exact ENNReal.zero_ne_top

private theorem terminalFlow_dirac {T : ℝ} (hT : ∀ o, T ∈ C.times o)
    (x : ∀ o, (P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩) :
    C.terminalFlow hT (fun o => (Measure.dirac (x o)).toProbabilityMeasure) =
      fun o => kernelFlowFrom (P o).flow ⟨T, C.subset_domain o (hT o)⟩ (x o)
        inter_subset_left fun _ hs => hs.2 :=
  funext fun _ => conjugateFlowFrom_dirac _ _ _ _ _

/-- **Journal Theorem 6.13(b)** on the compact intervals of the interval domain: over an interval
limit domain, points at `T` converging strictly converge within the correspondence on every
compact interval of `I none ∩ Iio T`, and their backward kernels on the closed pasts of `T`
converge on every compact interval of `I none ∩ Iic T`, uniformly over the retained times not
after `T`. -/
theorem ConvergesWithinOnCompacts.pointConvergesWithinIn (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (x : ∀ o, (P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩)
    (hx : Tendsto (fun n => C.embedding (some n) ⟨T, hT (some n)⟩ (x (some n))) atTop
      (𝓝 (C.embedding none ⟨T, hT none⟩ (x none)))) :
    C.PointConvergesWithinIn (fun o => ⟨T, C.subset_domain o (hT o)⟩) x J (I none ∩ Iio T) ∧
      ConjugateFlowConvergesWithinOnCompactsIn C (fun o => (P o).times ∩ Iic T)
        (fun _ => inter_subset_left)
        (fun o => kernelFlowFrom (P o).flow ⟨T, C.subset_domain o (hT o)⟩ (x o)
          inter_subset_left fun _ hs => hs.2) (J ∩ Iic T) (I none ∩ Iic T) := by
  have hμ := (C.strictlyConvergesWithin_dirac_iff hT x).mpr hx
  refine ⟨h.measureConvergesWithinIn hI hT hTJ _ hμ (dirac_moment (x none)), ?_⟩
  have h2 := h.conjugateFlowConvergesWithinOnCompactsIn_terminalFlow hI hT hTJ _ hμ
    (dirac_moment (x none))
  rwa [terminalFlow_dirac hT x] at h2
end Bamler.MetricFlowPair
