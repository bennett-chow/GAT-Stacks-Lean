/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import Mathlib.Topology.Separation.Hausdorff
/-! # Separation and strict-past histories
The natural topology is R1 for arbitrary time domains. Its indistinguishable
points have the same time and strict-past kernels. Conversely, this history
relation characterizes indistinguishability at left-accumulation times;
at isolated times the actual points must be equal. This records the precise
qualification needed in journal Proposition 3.34(e).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Points with unequal times have disjoint neighborhoods. -/
theorem disjoint_nhds_of_time_ne (F : MetricFlow.{u} I) (x y : F.SpaceTime)
    (h : x.time ≠ y.time) : Disjoint (𝓝 x) (𝓝 y) := by
  have hr : (x.time : ℝ) ≠ y.time := fun he => h (Subtype.ext he)
  exact (Filter.disjoint_comap (m := fun z : F.SpaceTime => (z.time : ℝ))
    (disjoint_nhds_nhds.mpr hr)).mono
    (tendsto_iff_comap.mp F.continuous_time.continuousAt)
    (tendsto_iff_comap.mp F.continuous_time.continuousAt)
/-- Unequal backward kernels at one strict-past time separate the terminal points. -/
theorem disjoint_nhds_of_kernel_ne (F : MetricFlow.{u} I) (x y : F.SpaceTime)
    (s : I) (hsx : s < x.time) (hsy : s < y.time)
    (hne : F.kernelProbability s x.time hsx.le x.point ≠
      F.kernelProbability s y.time hsy.le y.point) : Disjoint (𝓝 x) (𝓝 y) := by
  let μ := F.kernelProbability s x.time hsx.le x.point
  let ν := F.kernelProbability s y.time hsy.le y.point
  have hcost : wassersteinOnePrimal μ ν ≠ 0 := by
    exact fun hz => hne ((wassersteinOnePrimal_eq_zero_iff μ ν).mp hz)
  obtain ⟨ε, hε, hεcost⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := 2) (by norm_num) hcost
  apply Filter.disjoint_of_disjoint_of_mem (s := F.pastKernelBall s μ ε)
    (t := F.pastKernelBall s ν ε)
  · apply Set.disjoint_left.mpr
    intro z hzμ hzν
    obtain ⟨hsz, hzμ⟩ := hzμ
    obtain ⟨_, hzν⟩ := hzν
    have htri := wassersteinOnePrimal_triangle μ
      (F.kernelProbability s z.time hsz.le z.point) ν
    rw [wassersteinOnePrimal_comm (F.kernelProbability s z.time hsz.le z.point) ν] at htri
    have hlt := htri.trans_lt (ENNReal.add_lt_add hzμ hzν)
    have hbound : (ε : ℝ≥0∞) + ε < wassersteinOnePrimal μ ν := by
      simpa only [mul_two] using hεcost
    exact lt_irrefl _ (hlt.trans hbound)
  · exact (F.isOpen_pastKernelBall s μ ε).mem_nhds
      ⟨hsx, by
        change wassersteinOnePrimal μ μ < _
        rw [wassersteinOnePrimal_self]
        exact_mod_cast hε⟩
  · exact (F.isOpen_pastKernelBall s ν ε).mem_nhds
      ⟨hsy, by
        change wassersteinOnePrimal ν ν < _
        rw [wassersteinOnePrimal_self]
        exact_mod_cast hε⟩
/-- Equality of time and all strict-past kernels is the intrinsic history relation. -/
def SamePastHistory (F : MetricFlow.{u} I) (x y : F.SpaceTime) : Prop :=
  x.time = y.time ∧ ∀ (s : I) (hsx : s < x.time) (hsy : s < y.time),
    F.kernelProbability s x.time hsx.le x.point =
      F.kernelProbability s y.time hsy.le y.point
/-- Equal histories at a left-accumulation time cannot be distinguished topologically. -/
theorem inseparable_of_samePastHistory (F : MetricFlow.{u} I) (x y : F.SpaceTime)
    (hx : IsLeftAccumulationTime I x.time) (h : F.SamePastHistory x y) :
    Inseparable x y := by
  have hmem (a b : F.SpaceTime) (ha : IsLeftAccumulationTime I a.time)
      (hab : F.SamePastHistory a b) (U : Set F.SpaceTime) (hU : U ∈ 𝓝 a) : b ∈ U := by
    obtain ⟨r, hr, hb, hsub⟩ := (F.mem_nhds_iff_exists_parabolicBall a ha U).mp hU
    apply hsub
    have hbase : (⟨(a.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩ : I) < a.time := by
      change (a.time : ℝ) - (r ^ 2 : ℝ≥0) < a.time
      exact sub_lt_self _ (by exact_mod_cast pow_pos hr 2)
    refine ⟨?_, ?_, ?_⟩
    · change (a.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ b.time
      rw [hab.1]
      exact sub_le_self _ (NNReal.coe_nonneg _)
    · rw [hab.1]
      exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    · have heq := hab.2 _ hbase (by rw [← hab.1]; exact hbase)
      rw [heq, wassersteinOnePrimal_self]
      exact_mod_cast hr
  apply inseparable_iff_forall_isOpen.mpr
  intro U hU
  constructor
  · intro hxU
    exact hmem x y hx h U (hU.mem_nhds hxU)
  · intro hyU
    have hy : IsLeftAccumulationTime I y.time := by rw [← h.1]; exact hx
    exact hmem y x hy ⟨h.1.symm, fun s hsy hsx => (h.2 s hsx hsy).symm⟩ U (hU.mem_nhds hyU)
/-- Indistinguishable points always have equal times and strict-past kernels. -/
theorem samePastHistory_of_inseparable (F : MetricFlow.{u} I) (x y : F.SpaceTime)
    (h : Inseparable x y) : F.SamePastHistory x y := by
  refine ⟨Subtype.ext (h.map F.continuous_time).eq, ?_⟩
  intro s hsx hsy
  by_contra hne
  exact h.specializes.not_disjoint (F.disjoint_nhds_of_kernel_ne x y s hsx hsy hne)
/-- At left accumulation, equal history is exactly topological indistinguishability. -/
theorem inseparable_iff_samePastHistory (F : MetricFlow.{u} I) (x y : F.SpaceTime)
    (hx : IsLeftAccumulationTime I x.time) :
    Inseparable x y ↔ F.SamePastHistory x y :=
  ⟨F.samePastHistory_of_inseparable x y, F.inseparable_of_samePastHistory x y hx⟩
/-- Inseparability at an isolated time forces equality of the actual points. -/
theorem eq_of_inseparable_of_not_leftAccumulation (F : MetricFlow.{u} I)
    (x y : F.SpaceTime) (hx : ¬ IsLeftAccumulationTime I x.time)
    (h : Inseparable x y) : x = y := by
  have hy : y ∈ ({x} : Set F.SpaceTime) :=
    (inseparable_iff_forall_isOpen.mp h _ (F.isOpen_singleton_of_not_leftAccumulation x hx)).mp
      (mem_singleton x)
  exact (mem_singleton_iff.mp hy).symm
/-- The exact indistinguishability criterion, including isolated times. -/
theorem inseparable_iff_eq_or_samePastHistory (F : MetricFlow.{u} I) (x y : F.SpaceTime) :
    Inseparable x y ↔ x = y ∨
      IsLeftAccumulationTime I x.time ∧ F.SamePastHistory x y := by
  constructor
  · intro h
    by_cases hx : IsLeftAccumulationTime I x.time
    · exact Or.inr ⟨hx, F.samePastHistory_of_inseparable x y h⟩
    · exact Or.inl (F.eq_of_inseparable_of_not_leftAccumulation x y hx h)
  · rintro (rfl | ⟨hx, hxy⟩)
    · exact Inseparable.refl _
    · exact F.inseparable_of_samePastHistory x y hx hxy
/-- Every natural metric-flow topology is R1: distinguishable points
have disjoint neighborhoods. -/
instance naturalR1Space (F : MetricFlow.{u} I) : R1Space F.SpaceTime := by
  apply r1Space_iff_inseparable_or_disjoint_nhds.mpr
  intro x y
  by_cases htime : x.time = y.time
  · by_cases hx : IsLeftAccumulationTime I x.time
    · by_cases hhist : F.SamePastHistory x y
      · exact Or.inl (F.inseparable_of_samePastHistory x y hx hhist)
      · right
        have hne : ¬ ∀ (s : I) (hsx : s < x.time) (hsy : s < y.time),
            F.kernelProbability s x.time hsx.le x.point =
              F.kernelProbability s y.time hsy.le y.point :=
          fun hh => hhist ⟨htime, hh⟩
        push Not at hne
        obtain ⟨s, hsx, hsy, hne⟩ := hne
        exact F.disjoint_nhds_of_kernel_ne x y s hsx hsy hne
    · by_cases hxy : x = y
      · exact Or.inl (.of_eq hxy)
      · right
        have hy : ¬ IsLeftAccumulationTime I y.time := by rw [← htime]; exact hx
        rw [(isOpen_singleton_iff_nhds_eq_pure x).mp
          (F.isOpen_singleton_of_not_leftAccumulation x hx),
          (isOpen_singleton_iff_nhds_eq_pure y).mp
          (F.isOpen_singleton_of_not_leftAccumulation y hy)]
        exact Filter.disjoint_of_disjoint_of_mem (disjoint_singleton.mpr hxy)
          (by simp) (by simp)
  · exact Or.inr (F.disjoint_nhds_of_time_ne x y htime)
/-- At left accumulation, separation is exactly inequality of strict-past histories. -/
theorem disjoint_nhds_iff_not_samePastHistory (F : MetricFlow.{u} I) (x y : F.SpaceTime)
    (hx : IsLeftAccumulationTime I x.time) :
    Disjoint (𝓝 x) (𝓝 y) ↔ ¬ F.SamePastHistory x y := by
  rw [disjoint_nhds_nhds_iff_not_inseparable, F.inseparable_iff_samePastHistory x y hx]
/-- Two points have disjoint open neighborhoods exactly when their histories differ. -/
theorem exists_disjoint_open_iff_not_samePastHistory (F : MetricFlow.{u} I)
    (x y : F.SpaceTime) (hx : IsLeftAccumulationTime I x.time) :
    (∃ U V : Set F.SpaceTime, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) ↔
      ¬ F.SamePastHistory x y := by
  constructor
  · rintro ⟨U, V, hU, hV, hxU, hyV, hUV⟩ hhist
    have hsep := F.inseparable_of_samePastHistory x y hx hhist
    exact hsep.specializes.not_disjoint
      (Filter.disjoint_of_disjoint_of_mem hUV (hU.mem_nhds hxU) (hV.mem_nhds hyV))
  · intro hhist
    exact r1_separation (fun hsep => hhist (F.samePastHistory_of_inseparable x y hsep))
/-- A one-sided open-set distinction gives the same history criterion. -/
theorem exists_open_mem_notMem_iff_not_samePastHistory (F : MetricFlow.{u} I)
    (x y : F.SpaceTime) (hx : IsLeftAccumulationTime I x.time) :
    (∃ U : Set F.SpaceTime, IsOpen U ∧ x ∈ U ∧ y ∉ U) ↔ ¬ F.SamePastHistory x y := by
  constructor
  · rintro ⟨U, hU, hxU, hyU⟩ hhist
    exact hyU ((inseparable_iff_forall_isOpen.mp
      (F.inseparable_of_samePastHistory x y hx hhist) U hU).mp hxU)
  · intro hhist
    obtain ⟨U, V, hU, _, hxU, hyV, hUV⟩ :=
      (F.exists_disjoint_open_iff_not_samePastHistory x y hx).mpr hhist
    exact ⟨U, hU, hxU, fun hyU => Set.disjoint_left.mp hUV hyU hyV⟩
/-- Hausdorffness is exactly injectivity of past histories at left-accumulation times. -/
theorem t2Space_iff_pastHistory_separates (F : MetricFlow.{u} I) :
    T2Space F.SpaceTime ↔ ∀ (x y : F.SpaceTime),
      IsLeftAccumulationTime I x.time → F.SamePastHistory x y → x = y := by
  rw [R1Space.t2Space_iff_t0Space, t0Space_iff_inseparable]
  constructor
  · intro h x y hx hhist
    exact h x y (F.inseparable_of_samePastHistory x y hx hhist)
  · intro h x y hsep
    rcases (F.inseparable_iff_eq_or_samePastHistory x y).mp hsep with heq | ⟨hx, hhist⟩
    · exact heq
    · exact h x y hx hhist

end Bamler.MetricFlow
