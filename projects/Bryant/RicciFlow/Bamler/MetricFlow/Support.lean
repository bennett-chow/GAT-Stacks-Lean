/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.MeasureTheory.Measure.FullMass
import RicciFlow.Probability.Kernel.AbsoluteContinuity
import Mathlib.MeasureTheory.Measure.Support

/-!
# Common null sets and intrinsic supports of metric flows

The support is defined without selecting a terminal probability. If a strictly
future point exists, all such backward kernels have this same closed support.
At a greatest time it is the whole slice. For a time with no future point at
all, the intersection convention also gives the whole slice.
-/
open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- At a positive time separation, a Borel set null for one transition row is null for every
row. -/
theorem kernel_apply_eq_zero_of_eq_zero (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) {A : Set (F.Slice s)} (hA : MeasurableSet A)
    {x : F.Slice t} (hx : F.kernel s t hst.le x A = 0) (y : F.Slice t) :
    F.kernel s t hst.le y A = 0 := by
  have heval (w : F.Slice t) :
      (∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂F.kernel s t hst.le w) =
        (F.kernel s t hst.le w).real A := by
    simp only [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  have hxreal : (F.kernel s t hst.le x).real A = 0 :=
    (measureReal_eq_zero_iff (by finiteness)).mpr hx
  rcases F.gaussian_regularization s t hst 0
    (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA)
    (by intro z; by_cases hz : z ∈ A <;> simp [hz]) (by norm_num) with hc | hf
  · obtain ⟨c,hc⟩ := hc
    have hc0 : c = 0 := by simpa only [heval,hxreal] using (hc x).symm
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    simpa only [heval,hc0] using hc y
  · obtain ⟨f,_,hf⟩ := hf
    have hpos := (gaussianProfile_mem_Ioo (f x)).1
    rw [← hf x,heval,hxreal] at hpos
    exact False.elim (lt_irrefl _ hpos)
/-- Backward transition rows from the same later slice are mutually absolutely continuous. -/
theorem kernel_absolutelyContinuous (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) (x y : F.Slice t) :
    F.kernel s t hst.le x ≪ F.kernel s t hst.le y := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hAy
  exact kernel_apply_eq_zero_of_eq_zero F s t hst hA hAy x
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Two conjugate heat flows are mutually absolutely continuous at any time admitting a
later common time. -/
theorem ConjugateHeatFlow.absolutelyContinuous (F : MetricFlow.{u} I) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s < t) :
    (μ.probability s : Measure (F.Slice s)) ≪ (ν.probability s : Measure (F.Slice s)) := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hν
  rw [ν.reproduction s t hst.le,Measure.bind_apply hA (by fun_prop)] at hν
  have hae := (lintegral_eq_zero_iff ((F.kernel s t hst.le).measurable_coe hA)).mp hν
  obtain ⟨x,hx⟩ := hae.exists
  rw [μ.reproduction s t hst.le,Measure.bind_apply hA (by fun_prop)]
  apply (lintegral_eq_zero_iff ((F.kernel s t hst.le).measurable_coe hA)).mpr
  filter_upwards [] with y
  exact kernel_apply_eq_zero_of_eq_zero F s t hst hA hx y
/-- Two conjugate heat flows have equal support before a later common time. -/
theorem ConjugateHeatFlow.support_eq (F : MetricFlow.{u} I) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s < t) :
    (μ.probability s : Measure (F.Slice s)).support =
      (ν.probability s : Measure (F.Slice s)).support :=
  Subset.antisymm (ConjugateHeatFlow.absolutelyContinuous F μ ν s t hst).support_mono
    (ConjugateHeatFlow.absolutelyContinuous F ν μ s t hst).support_mono
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Conjugate heat flows have the same null subsets before a later common time;
measurability of the subset is unnecessary. -/
theorem ConjugateHeatFlow.measure_eq_zero_iff (F : MetricFlow.{u} I) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s < t) (A : Set (F.Slice s)) :
    (μ.probability s : Measure (F.Slice s)) A = 0 ↔
      (ν.probability s : Measure (F.Slice s)) A = 0 :=
  ⟨fun h => ConjugateHeatFlow.absolutelyContinuous F ν μ s t hst h,
    fun h => ConjugateHeatFlow.absolutelyContinuous F μ ν s t hst h⟩
/-- Conjugate heat flows have the same full-outer-measure subsets before a later common
time. -/
theorem ConjugateHeatFlow.measure_eq_one_iff (F : MetricFlow.{u} I) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s < t) (A : Set (F.Slice s)) :
    (μ.probability s : Measure (F.Slice s)) A = 1 ↔
      (ν.probability s : Measure (F.Slice s)) A = 1 :=
  ⟨prob_eq_one_of_absolutelyContinuous (ConjugateHeatFlow.absolutelyContinuous F ν μ s t hst),
   prob_eq_one_of_absolutelyContinuous (ConjugateHeatFlow.absolutelyContinuous F μ ν s t hst)⟩
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Backward kernels from possibly different terminal times are mutually absolutely
continuous on a common strictly earlier slice. -/
theorem kernel_absolutelyContinuous_varying_time (F : MetricFlow.{u} I)
    (s t r : I) (hst : s < t) (hsr : s < r) (x : F.Slice t) (y : F.Slice r) :
    F.kernel s t hst.le x ≪ F.kernel s r hsr.le y := by
  rcases le_total t r with htr | hrt
  · have heq : F.kernel s r hsr.le y =
        F.kernel s t hst.le ∘ₘ F.kernel t r htr y := by
      exact congrArg (fun κ => κ y) (F.kernel_comp s t r hst.le htr).symm
    rw [heq]
    exact Measure.absolutelyContinuous_comp_of_forall_dominating_rows _ _
      (fun z => kernel_absolutelyContinuous F s t hst x z)
  · have heq : F.kernel s t hst.le x =
        F.kernel s r hsr.le ∘ₘ F.kernel r t hrt x := by
      exact congrArg (fun κ => κ x) (F.kernel_comp s r t hsr.le hrt).symm
    rw [heq]
    exact Measure.absolutelyContinuous_comp_of_forall_rows _ _
      (fun z => kernel_absolutelyContinuous F s r hsr z y)
/-- Backward kernels from any two future points have the same earlier support. -/
theorem kernel_support_eq_varying_time (F : MetricFlow.{u} I)
    (s t r : I) (hst : s < t) (hsr : s < r) (x : F.Slice t) (y : F.Slice r) :
    (F.kernel s t hst.le x).support = (F.kernel s r hsr.le y).support :=
  Subset.antisymm (kernel_absolutelyContinuous_varying_time F s t r hst hsr x y).support_mono
    (kernel_absolutelyContinuous_varying_time F s r t hsr hst y x).support_mono
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The intersection of supports of all strictly future kernels. It is the common support
whenever such a kernel exists, and is the whole slice when there is no future point. -/
def sliceSupport (F : MetricFlow.{u} I) (s : I) : Set (F.Slice s) :=
  ⋂ (t : I) (hst : s < t) (x : F.Slice t), (F.kernel s t hst.le x).support
/-- Any available strictly future kernel represents the intrinsic slice support. -/
theorem sliceSupport_eq_kernel_support (F : MetricFlow.{u} I) (s t : I)
    (hst : s < t) (x : F.Slice t) :
    sliceSupport F s = (F.kernel s t hst.le x).support := by
  apply Subset.antisymm
  · exact iInter_subset_of_subset t (iInter_subset_of_subset hst (iInter_subset _ x))
  · apply subset_iInter
    intro r
    apply subset_iInter
    intro hsr
    apply subset_iInter
    intro y
    exact (kernel_support_eq_varying_time F s t r hst hsr x y).subset
/-- The intrinsic slice support is closed. -/
theorem isClosed_sliceSupport (F : MetricFlow.{u} I) (s : I) :
    IsClosed (sliceSupport F s) := by
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro hst
  exact isClosed_iInter (fun x => (F.kernel s t hst.le x).isClosed_support)
/-- At a greatest time, the intrinsic support is the whole slice, as in the source
convention. -/
theorem sliceSupport_eq_univ_of_greatest (F : MetricFlow.{u} I) (s : I) (hs : ∀ t : I, t ≤ s) :
    sliceSupport F s = univ := by
  apply Set.eq_univ_of_forall
  intro x
  simp only [sliceSupport, mem_iInter]
  intro t hst
  exact False.elim (not_lt_of_ge (hs t) hst)
/-- Every strictly backward transition probability is concentrated on the intrinsic slice
support. -/
theorem kernel_sliceSupport_compl (F : MetricFlow.{u} I) (s t : I)
    (hst : s < t) (x : F.Slice t) :
    F.kernel s t hst.le x (sliceSupport F s)ᶜ = 0 := by
  rw [sliceSupport_eq_kernel_support F s t hst x]
  exact (F.kernel s t hst.le x).measure_compl_support
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The support of a conjugate heat flow equals the intrinsic support before a later common
time. -/
theorem ConjugateHeatFlow.support_eq_sliceSupport (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s < t) :
    (μ.probability s : Measure (F.Slice s)).support = sliceSupport F s := by
  obtain ⟨x,_⟩ := (Filter.Eventually.of_forall (fun _ : F.Slice t => True.intro) :
    ∀ᵐ _ ∂(μ.probability t : Measure (F.Slice t)), True).exists
  rw [sliceSupport_eq_kernel_support F s t hst x, μ.reproduction s t hst.le]
  apply Subset.antisymm
  · exact (Measure.absolutelyContinuous_comp_of_forall_rows
      (μ.probability t : Measure (F.Slice t)) _
      (fun y => kernel_absolutelyContinuous F s t hst y x)).support_mono
  · exact (Measure.absolutelyContinuous_comp_of_forall_dominating_rows
      (μ.probability t : Measure (F.Slice t)) _
      (fun y => kernel_absolutelyContinuous F s t hst x y)).support_mono
end Bamler.MetricFlow
