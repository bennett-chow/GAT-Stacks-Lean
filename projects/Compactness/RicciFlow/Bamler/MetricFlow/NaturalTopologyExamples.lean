/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NaturalTopology
/-! # Isolated-time boundary examples
The one-time real slice detects the need for the journal's left-accumulation
condition in 3.34(b). Distinct isolated points have equal empty strict-past
histories, a counterexample to unrestricted journal Proposition 3.34(e).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
open TopologicalSpace

/-- An arbitrary complete separable metric slice at one time, with identity kernels. -/
noncomputable abbrev singleTime (t : ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    MetricFlow ({t} : Set ℝ) where
  Slice _ := X
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel _ _ _ := ProbabilityTheory.Kernel.id
  markov _ _ _ := inferInstance
  kernel_refl _ := rfl
  kernel_comp _ _ _ _ _ := by simp
  gaussian_regularization s v hsv := by
    have hs : (s : ℝ) = t := s.property
    have hv : (v : ℝ) = t := v.property
    have h : (s : ℝ) < v := hsv
    exact False.elim (by linarith)

/-- The sole time of a singleton time domain is not approached from the left. -/
theorem not_isLeftAccumulationTime_singleton (t : ℝ) :
    ¬ IsLeftAccumulationTime ({t} : Set ℝ) t := by
  intro h
  obtain ⟨s, hs, _, hlt⟩ := h 1 (by norm_num)
  have : s = t := hs
  subst s
  exact lt_irrefl t hlt

/-- Every point in a one-time metric flow is isolated in its natural topology. -/
theorem singleTime_isOpen_singleton (t : ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (x : X) :
    IsOpen ({(⟨⟨t, mem_singleton t⟩, x⟩ : (singleTime t X).SpaceTime)} :
      Set (singleTime t X).SpaceTime) :=
  (singleTime t X).isOpen_singleton_of_not_leftAccumulation _
    (not_isLeftAccumulationTime_singleton t)

/-- All strict-past histories in a one-time flow have the same empty domain. -/
theorem singleTime_strictPastHistories_eq (t : ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (x y : X)
    (s : ({t} : Set ℝ)) (hs : s < (⟨t, mem_singleton t⟩ : ({t} : Set ℝ))) :
    (singleTime t X).kernelProbability s ⟨t, mem_singleton t⟩ hs.le x =
      (singleTime t X).kernelProbability s ⟨t, mem_singleton t⟩ hs.le y := by
  have heq : (s : ℝ) = t := s.property
  have hlt : (s : ℝ) < t := hs
  exact False.elim (by linarith)

/-- Distinct one-time points have disjoint open singleton neighborhoods. -/
theorem singleTime_disjoint_open_singletons (t : ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (x y : X) (hxy : x ≠ y) :
    ∃ U V : Set (singleTime t X).SpaceTime, IsOpen U ∧ IsOpen V ∧
      (⟨⟨t, mem_singleton t⟩, x⟩ : (singleTime t X).SpaceTime) ∈ U ∧
      (⟨⟨t, mem_singleton t⟩, y⟩ : (singleTime t X).SpaceTime) ∈ V ∧ Disjoint U V := by
  refine ⟨{⟨⟨t, mem_singleton t⟩, x⟩}, {⟨⟨t, mem_singleton t⟩, y⟩},
    singleTime_isOpen_singleton t X x, singleTime_isOpen_singleton t X y,
    mem_singleton _, mem_singleton _, ?_⟩
  rw [disjoint_singleton_left]
  intro heq
  have h : (⟨⟨t, mem_singleton t⟩, x⟩ : (singleTime t X).SpaceTime) =
      ⟨⟨t, mem_singleton t⟩, y⟩ := mem_singleton_iff.mp heq
  have := congrArg (fun z : (singleTime t X).SpaceTime => (z.point : X)) h
  exact hxy this

/-- The real slice inclusion fails continuity when the time has no strict past. -/
theorem singleTime_real_sliceInclusion_not_continuous (t : ℝ) :
    ¬ Continuous (fun x : ℝ =>
      (⟨⟨t, mem_singleton t⟩, x⟩ : (singleTime t ℝ).SpaceTime)) := by
  intro hc
  have ho := (singleTime_isOpen_singleton t ℝ 0).preimage hc
  have heq : (fun x : ℝ => (⟨⟨t, mem_singleton t⟩, x⟩ : (singleTime t ℝ).SpaceTime)) ⁻¹'
      {⟨⟨t, mem_singleton t⟩, 0⟩} = ({0} : Set ℝ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact congrArg (fun z : (singleTime t ℝ).SpaceTime => (z.point : ℝ)) h
    · intro h
      subst x
      rfl
  rw [heq] at ho
  exact not_isOpen_singleton (0 : ℝ) ho


/-- The unique point at a specified real time of the one-point flow. -/
def onePointSpaceTime (t : ℝ) : (onePoint Set.univ).SpaceTime :=
  ⟨⟨t, mem_univ t⟩, PUnit.unit⟩

/-- A positive-radius parabolic ball need not be open, because its time bounds are closed. -/
theorem onePoint_parabolicBall_not_isOpen :
    ¬ IsOpen ((onePoint Set.univ).parabolicBall (onePointSpaceTime 0) 1 (by simp)) := by
  intro hU
  have hmem : onePointSpaceTime 1 ∈
      (onePoint Set.univ).parabolicBall (onePointSpaceTime 0) 1 (by simp) := by
    refine ⟨by norm_num [onePointSpaceTime], by norm_num [onePointSpaceTime], ?_⟩
    change wassersteinOnePrimal (Measure.dirac PUnit.unit).toProbabilityMeasure
      (Measure.dirac PUnit.unit).toProbabilityMeasure < (1 : ℝ≥0∞)
    rw [wassersteinOnePrimal_self]
    norm_num
  obtain ⟨r, hr, hUr⟩ := (isOpen_natural_iff _ _).mp hU (onePointSpaceTime 1) hmem
  have hy : onePointSpaceTime (1 + (r : ℝ) ^ 2 / 2) ∈
      (onePoint Set.univ).parabolicBall (onePointSpaceTime 1) r (by simp) := by
    refine ⟨?_, ?_, ?_⟩
    · change (1 : ℝ) - (r ^ 2 : ℝ≥0) ≤ 1 + (r : ℝ) ^ 2 / 2
      simp only [NNReal.coe_pow]
      nlinarith [sq_nonneg (r : ℝ)]
    · change 1 + (r : ℝ) ^ 2 / 2 ≤ (1 : ℝ) + (r ^ 2 : ℝ≥0)
      simp only [NNReal.coe_pow]
      nlinarith [sq_nonneg (r : ℝ)]
    · change wassersteinOnePrimal (Measure.dirac PUnit.unit).toProbabilityMeasure
        (Measure.dirac PUnit.unit).toProbabilityMeasure < (r : ℝ≥0∞)
      rw [wassersteinOnePrimal_self]
      exact_mod_cast hr
  obtain ⟨_, hupper, _⟩ := hUr r hr le_rfl (by simp) hy
  change 1 + (r : ℝ) ^ 2 / 2 ≤ (0 : ℝ) + ((1 : ℝ≥0) ^ 2 : ℝ≥0) at hupper
  norm_num at hupper
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  nlinarith

end Bamler.MetricFlow
