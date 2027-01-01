/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Separation
import RicciFlow.Bamler.MetricFlow.Concentration
/-! # Instantaneous collapse and non-Hausdorff space-time
This generalizes the collapse-kernel construction in Claude's independent
fixed-commit KR audit probe. It provides actual zero-concentrated metric
flows with distinct points having the same strict-past history.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow

/-- Identity at equal times and the constant point-mass kernel at distinct times. -/
noncomputable def collapseKernel (I : Set ℝ) (X : Type u)
    [MeasurableSpace X] (z : X) (s t : I) : Kernel X X :=
  if s = t then Kernel.id else Kernel.const X (Measure.dirac z)
/-- Every row of the collapse kernel is a probability measure. -/
instance collapseKernel_isMarkov {_I : Set ℝ} (X : Type u) [MeasurableSpace X]
    (z : X) (s t : _I) : IsMarkovKernel (collapseKernel _I X z s t) := by
  unfold collapseKernel
  split <;> infer_instance
/-- A complete separable pointed slice with instantaneous collapse of strict-past kernels. -/
noncomputable abbrev instantCollapse (I : Set ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (z : X) :
    MetricFlow I where
  Slice _ := X
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t _ := collapseKernel I X z s t
  markov _ _ _ := inferInstance
  kernel_refl t := by simp [collapseKernel]
  kernel_comp r s t hrs hst := by
    by_cases hrs' : r = s
    · subst s
      simp [collapseKernel]
    · by_cases hst' : s = t
      · subst t
        simp [collapseKernel]
      · have hrt : r ≠ t := by
          intro heq
          subst t
          exact hrs' (le_antisymm hrs hst)
        simp [collapseKernel, hrs', hst', hrt]
  gaussian_regularization s t hst T f hf hb hi := by
    left
    refine ⟨f z, fun x => ?_⟩
    simp [collapseKernel, ne_of_lt hst]
/-- Instantaneous collapse satisfies zero concentration. -/
theorem instantCollapse_isHConcentrated (I : Set ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (z : X) :
    (instantCollapse I X z).IsHConcentrated 0 := by
  intro s t hst x y
  by_cases heq : s = t
  · subst t
    simp [instantCollapse, collapseKernel, Kernel.id_apply]
  · simp [instantCollapse, collapseKernel, heq]
/-- All points of a collapse slice have the same strict-past history. -/
theorem instantCollapse_samePastHistory (I : Set ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (z : X) (t : I) (x y : X) :
    (instantCollapse I X z).SamePastHistory ⟨t, x⟩ ⟨t, y⟩ := by
  refine ⟨rfl, fun s hsx _ => ?_⟩
  apply Subtype.ext
  change collapseKernel I X z s t x = collapseKernel I X z s t y
  simp [collapseKernel, ne_of_lt hsx]
/-- At left-accumulation times all points of a collapse slice are indistinguishable. -/
theorem instantCollapse_inseparable (I : Set ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (z : X) (t : I) (ht : IsLeftAccumulationTime I t) (x y : X) :
    Inseparable (⟨t, x⟩ : (instantCollapse I X z).SpaceTime) ⟨t, y⟩ :=
  (instantCollapse I X z).inseparable_of_samePastHistory _ _ ht
    (instantCollapse_samePastHistory I X z t x y)
/-- Zero concentration and a left-open interval do not imply Hausdorff space-time. -/
theorem instantCollapse_real_not_t2Space :
    ¬ T2Space (instantCollapse univ ℝ 0).SpaceTime := by
  intro h
  have heq := (instantCollapse_inseparable univ ℝ 0 ⟨0, mem_univ _⟩ (by
    intro ε hε
    exact ⟨-ε / 2, mem_univ _, by linarith, by linarith⟩) 0 1).eq
  have hp := congrArg (fun z : (instantCollapse univ ℝ 0).SpaceTime => z.point) heq
  norm_num at hp

end Bamler.MetricFlow
