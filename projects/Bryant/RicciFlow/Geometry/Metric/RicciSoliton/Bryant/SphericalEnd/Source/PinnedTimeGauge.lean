/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Simultaneous first-order time control from countably many scalar observations

The proof first takes a common full-measure set of good times. The finite
observations needed to recover a given parameter are chosen *after* that
full-measure set. In particular, smooth functions of the recovered parameter can
be chosen after the time, with no additional exceptional set.
-/
noncomputable section
open Set Filter MeasureTheory Topology Asymptotics
open scoped Topology Asymptotics
namespace BryantBlueprint

/-- Scalar one-sided linear distortion on a measurable retained time set gives
a finite ordinary derivative relative to that set almost everywhere. -/
theorem ae_differentiableWithinAt_of_backward_linear_distortion (h : ℝ → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (C : ℝ)
    (hd : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → h s ≤ h t + C * (t - s)) :
    ∀ᵐ t ∂volume.restrict S, DifferentiableWithinAt ℝ h S t := by
  have hm : MonotoneOn (fun t => h t + C * t) S := by
    intro s hs t ht hst
    linarith only [hd s hs t ht hst]
  filter_upwards [hm.ae_differentiableWithinAt hS] with t ht
  have hlin : DifferentiableAt ℝ (fun z : ℝ => C * z) t := (differentiableAt_const (c := C)).mul
    (differentiableAt_id (x := t))
  simpa only [show ((fun z => h z + C * z) - (fun z => C * z)) = h from
    funext (fun z => add_sub_cancel_right (h z) (C * z))] using ht.sub hlin.differentiableWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A family separating all tangent vectors admits a finite subfamily with
injective joint differential. This includes a zero-dimensional parameter space. -/
theorem exists_finite_injective_differentials {ι : Type*} (L : ι → E →L[ℝ] ℝ)
    (h : ∀ v : E, v ≠ 0 → ∃ i, L i v ≠ 0) :
    ∃ J : Finset ι, Function.Injective (ContinuousLinearMap.pi (fun i : J => L i) :
      E →L[ℝ] (J → ℝ)) := by
  let V := fun i => {v | L i v ≠ 0}
  have hop (i) : IsOpen (V i) := isOpen_ne_fun (L i).continuous continuous_const
  have hcov : Metric.sphere (0 : E) 1 ⊆ ⋃ i, V i := by
    intro v hv
    have hn : v ≠ 0 := fun he => by simp [he] at hv
    exact mem_iUnion.mpr (h v hn)
  obtain ⟨J,hJ⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover V hop hcov
  refine ⟨J,?_⟩
  intro v w hEq
  by_contra hne
  have hn : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hs : NormedSpace.normalize (v - w) ∈ Metric.sphere (0 : E) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hn
  obtain ⟨i,hi,hiv⟩ := mem_iUnion₂.mp (hJ hs)
  have he := congrFun hEq ⟨i,hi⟩
  change L i v = L i w at he
  apply hiv
  simp [NormedSpace.normalize, map_sub, he]

/-- A chart-valued curve with countably many backward semimonotone observations
has linear time displacement at every simultaneous good time where its local
observation differentials separate all tangent directions. The continuity input
can be imposed only on a smaller retained set of times. -/
theorem ae_linear_displacement_of_separating_observations {ι : Type*} [Countable ι]
    (obs : ι → E → ℝ) (p : ℝ → E) {S : Set ℝ} (hS : MeasurableSet S) (C : ι → ℝ)
    (hobs : ∀ i s, s ∈ S → ∀ t ∈ S, s ≤ t → obs i (p s) ≤ obs i (p t) + C i * (t - s)) :
    ∀ᵐ t ∂volume.restrict S, ∀ {B : Set ℝ}, B ⊆ S → ContinuousWithinAt p B t →
      ∀ L : ι → E →L[ℝ] ℝ, (∀ i, HasFDerivAt (obs i) (L i) (p t)) →
      (∀ v : E, v ≠ 0 → ∃ i, L i v ≠ 0) →
      (fun s => p s - p t) =O[𝓝[B] t] (fun s => s - t) := by
  have hgood : ∀ᵐ t ∂volume.restrict S, ∀ i,
      DifferentiableWithinAt ℝ (fun s => obs i (p s)) S t := by
    exact ae_all_iff.mpr fun i => ae_differentiableWithinAt_of_backward_linear_distortion _
      hS (C i) (hobs i)
  filter_upwards [hgood] with t ht
  intro B hB hp L hd hsep
  obtain ⟨J,hJ⟩ := exists_finite_injective_differentials L hsep
  let F : E → J → ℝ := fun z i => obs i z
  let D := ContinuousLinearMap.pi (fun i : J => L i)
  have hF : HasFDerivAt F D (p t) := hasFDerivAt_pi.mpr fun i => hd i
  have hD : Topology.IsInducing D :=
    (LinearMap.isClosedEmbedding_of_injective (f := D.toLinearMap)
      (LinearMap.ker_eq_bot.mpr hJ)).isEmbedding.isInducing
  have hinv := (hF.isTheta_sub hD).symm.isBigO.comp_tendsto hp
  apply hinv.trans
  exact isBigO_pi.mpr fun i => ((ht i).mono hB).isBigO_sub

end BryantBlueprint
