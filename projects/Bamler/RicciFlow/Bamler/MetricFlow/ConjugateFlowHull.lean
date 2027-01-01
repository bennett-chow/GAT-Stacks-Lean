/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
/-! # Convergence of conjugate heat flows on the compact intervals of a hull
Journal Definition 6.7, compact clause, and Definition 6.10. The compact clause of Definition 6.7
asks for convergence on every compact subinterval of the limit truncation. The contract
`ConjugateFlowConvergesWithinOnCompacts` reads this literally as the compact intervals
`Icc a b ⊆ S none` of the truncation itself. A truncation of a metric flow pair is only conull
in its ambient interval, so it may contain no nondegenerate interval at all.

Here the compact intervals are taken in a prescribed hull `K`, normally the corresponding
truncation of the interval domain, such as `I none ∩ Iic T` or `I none ∩ Iio t`. Whenever the
truncation lies in the hull the hull form implies the literal form, so the two agree when `K` is
the truncation itself. Convergence on the whole truncations gives the hull form for every hull.
The same hull variants are given for measures and points (Definition 6.10), together with
Lemma 6.9 on the interval domain. Journal Theorems 6.13 and 6.20 are proved in these hull forms
in `ConjugateFlowHullStrict` and `ConjugateFlowHullKernel`.
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Filter
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
  {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J K : Set ℝ}

/-- Journal Definition 6.7 on the compact time-intervals of a hull `K`: for every compact
interval `Icc a b ⊆ K`, the flows converge within the correspondence restricted to that interval,
uniformly over its part of `J`. The intended hull is the truncation of the interval domain, such
as `I none ∩ Iic T`, rather than the truncation `S none` itself, which is only conull there. -/
def ConjugateFlowConvergesWithinOnCompactsIn (C : Correspondence.{u, v} F A)
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) (J K : Set ℝ) : Prop :=
  ∀ a b : ℝ, Icc a b ⊆ K →
    ConjugateFlowConvergesWithin (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)) S hS μ
      (J ∩ Icc a b)

/-- With the limit truncation itself as the hull, the hull form is the literal compact clause of
journal Definition 6.7. -/
theorem conjugateFlowConvergesWithinOnCompactsIn_self_iff :
    ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J (S none) ↔
      ConjugateFlowConvergesWithinOnCompacts C S hS μ J :=
  Iff.rfl

/-- The bridge to the literal compact clause of journal Definition 6.7: convergence on the
compact intervals of a hull containing the limit truncation gives convergence on the compact
intervals of the truncation. -/
theorem ConjugateFlowConvergesWithinOnCompactsIn.onCompacts
    (h : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J K) (hK : S none ⊆ K) :
    ConjugateFlowConvergesWithinOnCompacts C S hS μ J :=
  fun a b hab => h a b (hab.trans hK)

/-- Convergence on the compact intervals of a hull passes to every smaller hull. -/
theorem ConjugateFlowConvergesWithinOnCompactsIn.mono
    (h : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J K) {K' : Set ℝ} (hK : K' ⊆ K) :
    ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J K' :=
  fun a b hab => h a b (hab.trans hK)

/-- Convergence within a correspondence, uniformly over a set, is convergence uniformly over
every smaller set. -/
theorem ConjugateFlowConvergesWithin.mono_set {J' : Set ℝ}
    (h : ConjugateFlowConvergesWithin C S hS μ J) (hJ : J' ⊆ J) :
    ConjugateFlowConvergesWithin C S hS μ J' := by
  obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩ := h
  exact ⟨hJ.trans hJ0, hJn.mono fun _ hn => hJ.trans hn, E, hE,
    hgood.mono fun _ hn => ⟨(inter_subset_inter_left _ hJ).trans hn.1, hn.2⟩, hvol, hW⟩

/-- Convergence on the compact intervals of a hull, uniformly over a set, is convergence
uniformly over every smaller set. -/
theorem ConjugateFlowConvergesWithinOnCompactsIn.mono_set
    (h : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J K) {J' : Set ℝ} (hJ : J' ⊆ J) :
    ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J' K :=
  fun a b hab => (h a b hab).mono_set (inter_subset_inter_left _ hJ)

/-- Convergence on the compact intervals of a hull is convergence on the compact intervals of
its intersection with any set. -/
theorem ConjugateFlowConvergesWithinOnCompactsIn.inter
    (h : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J K) (K' : Set ℝ) :
    ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J (K ∩ K') :=
  h.mono inter_subset_left

/-- Convergence on the whole truncations gives convergence on every compact interval, with any
hull: the exceptional sets are cut down to the interval. -/
theorem ConjugateFlowConvergesWithin.onCompactsIn
    (h : ConjugateFlowConvergesWithin C S hS μ J) (K : Set ℝ) :
    ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J K := by
  intro a b _
  obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩ := h
  refine ⟨fun t ht => hJ0 ht.1, hJn.mono fun _ hn t ht => hn ht.1, fun n => E n ∩ Icc a b,
    fun n => ⟨(hE n).1.inter measurableSet_Icc.nullMeasurableSet,
      fun t ht => ⟨(hE n).2 ht.1, ht.2⟩⟩, hgood.mono fun n hn => ⟨?_, ?_, ?_⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol (fun _ => zero_le)
      fun n => measure_mono inter_subset_left, fun ε hε => ?_⟩
  · rintro t ⟨⟨htJ, htab⟩, ht0⟩
    have h1 := hn.1 ⟨htJ, ht0⟩
    exact ⟨⟨h1.1.1, h1.1.2, htab⟩, fun he => h1.2 he.1⟩
  · ext t
    constructor
    · rintro ⟨⟨hS1, htA, htab⟩, hEt⟩
      have h1 := (Set.ext_iff.mp hn.2.1 t).mp ⟨⟨hS1, htA⟩, fun he => hEt ⟨he, htab⟩⟩
      exact ⟨⟨h1.1.1, htA, htab⟩, hEt⟩
    · rintro ⟨⟨hS1, htA, htab⟩, hEt⟩
      have h1 := (Set.ext_iff.mp hn.2.1 t).mpr ⟨⟨hS1, htA⟩, fun he => hEt ⟨he, htab⟩⟩
      exact ⟨⟨h1.1.1, htA, htab⟩, hEt⟩
  · rintro t ⟨⟨hS1, htA, htab⟩, hEt⟩
    have h1 := hn.2.2 ⟨⟨hS1, htA⟩, fun he => hEt ⟨he, htab⟩⟩
    exact ⟨⟨h1.1, htA, htab⟩, ⟨h1.2, htA, htab⟩⟩
  · filter_upwards [hW ε hε] with n hn t htn ht0 hc htE
    exact hn t htn ht0 ⟨hc.1.1, hc.2.1⟩ fun he => htE ⟨he, hc.1.2.2⟩

/-- Convergence on the compact intervals of a hull depends only on the flows, not on how the
family of flows is written. -/
theorem ConjugateFlowConvergesWithinOnCompactsIn.congr_flows
    {μ' : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow}
    (h : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J K) (hμ : ∀ o, μ o = μ' o) :
    ConjugateFlowConvergesWithinOnCompactsIn C S hS μ' J K :=
  funext hμ ▸ h

/-- Journal Definition 6.10 on the compact intervals of a hull `K`: the terminal times converge
and the conjugate heat flows generated on the open pasts converge on every compact interval of
`K`. The intended hull is `I none ∩ Iio T` for the interval domain `I none` of the limit pair. -/
def MeasureConvergesWithinIn (C : Correspondence.{u, v} F A) (T : ∀ o, I o)
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice (T o))) (J K : Set ℝ) : Prop :=
  Tendsto (fun n => ((T (some n) : ℝ))) atTop (𝓝 (T none)) ∧
    ConjugateFlowConvergesWithinOnCompactsIn C (fun o => I o ∩ Iio (T o : ℝ))
      (fun _ => inter_subset_left)
      (fun o => conjugateFlowFrom (F o) (T o) (μ o) inter_subset_left fun _ hs => hs.2.le) J K

/-- Journal Definition 6.10 for points on the compact intervals of a hull: convergence of their
point masses. -/
def PointConvergesWithinIn (C : Correspondence.{u, v} F A) (T : ∀ o, I o)
    (x : ∀ o, (F o).Slice (T o)) (J K : Set ℝ) : Prop :=
  C.MeasureConvergesWithinIn T (fun o => (Measure.dirac (x o)).toProbabilityMeasure) J K

/-- The bridge to journal Definition 6.10: measure convergence on the compact intervals of a hull
containing the open past of the limit time gives measure convergence within the correspondence. -/
theorem MeasureConvergesWithinIn.measureConvergesWithin {T : ∀ o, I o}
    {μ : ∀ o, ProbabilityMeasure ((F o).Slice (T o))}
    (h : C.MeasureConvergesWithinIn T μ J K) (hK : I none ∩ Iio (T none : ℝ) ⊆ K) :
    C.MeasureConvergesWithin T μ J :=
  ⟨h.1, h.2.onCompacts hK⟩

/-- With the open past of the limit time in its domain as the hull, measure convergence on the
compact intervals of the hull is journal Definition 6.10. -/
theorem measureConvergesWithinIn_self_iff (T : ∀ o, I o)
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice (T o))) :
    C.MeasureConvergesWithinIn T μ J (I none ∩ Iio (T none : ℝ)) ↔
      C.MeasureConvergesWithin T μ J :=
  Iff.rfl

/-- The bridge to journal Definition 6.10 for points. -/
theorem PointConvergesWithinIn.pointConvergesWithin {T : ∀ o, I o}
    {x : ∀ o, (F o).Slice (T o)}
    (h : C.PointConvergesWithinIn T x J K) (hK : I none ∩ Iio (T none : ℝ) ⊆ K) :
    C.PointConvergesWithin T x J :=
  MeasureConvergesWithinIn.measureConvergesWithin h hK

/-- The equivalent kernel form of point convergence on the compact intervals of a hull: the
terminal times converge and the backward kernels on the open pasts converge on every compact
interval of the hull. -/
theorem pointConvergesWithinIn_iff (C : Correspondence.{u, v} F A) (T : ∀ o, I o)
    (x : ∀ o, (F o).Slice (T o)) (J K : Set ℝ) :
    C.PointConvergesWithinIn T x J K ↔
      Tendsto (fun n => ((T (some n) : ℝ))) atTop (𝓝 (T none)) ∧
        ConjugateFlowConvergesWithinOnCompactsIn C (fun o => I o ∩ Iio (T o : ℝ))
          (fun _ => inter_subset_left)
          (fun o => kernelFlowFrom (F o) (T o) (x o) inter_subset_left fun _ hs => hs.2.le)
          J K := by
  unfold PointConvergesWithinIn MeasureConvergesWithinIn
  simp only [conjugateFlowFrom_dirac]
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}

/-- Journal Lemma 6.9 on the compact intervals of the interval domain: convergence of metric
flow pairs on compact time-intervals implies convergence of their distinguished conjugate heat
flows on every compact interval of the limit interval domain `I none`, not only on the compact
intervals of the conull time set `(P none).times`. -/
theorem ConvergesWithinOnCompacts.conjugateFlowConvergesWithinOnCompactsIn
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) :
    ConjugateFlowConvergesWithinOnCompactsIn C (fun o => (P o).times) (fun _ => subset_rfl)
      (fullConjugate fun o => (P o).conjugate) J (I none) := fun a b hab =>
  conjugateFlowConvergesWithin_of_tendsto _ (fun o => (P o).conjugate) (h a b hab).2.2
end Bamler.MetricFlowPair
