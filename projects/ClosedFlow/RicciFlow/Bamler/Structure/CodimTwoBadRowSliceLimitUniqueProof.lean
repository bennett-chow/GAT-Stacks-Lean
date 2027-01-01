/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmBallCompactProof
import RicciFlow.Bamler.MetricFlow.PointConvergesWithinHistory
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance

/-! # Limits within `C` at points of `ℛ_{-a}` are unique

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`: the child
`CodimTwoBadRowSliceLimitUniqueStatementGen E n` of `CodimTwoTdrrmBallCompactProof.lean` is
proved here (`codimTwoBadRowSliceLimitUnique`), with no hypothesis.

Route. Both limits are within-limits of the same row space-time points, so they have the same
time and the same backward kernels at every earlier time
(`samePastHistory_of_pointConvergesWithin_extend`: the ambient slices of the limit
correspondence are complete and separable, the limit times are `Iic 0`). At the
left-accumulation time `-a` this makes them inseparable in the natural topology, and a regular
point is inseparable only from itself (`IsRegularPoint.eq_of_inseparable`). In particular the
uniqueness does not use the kernel concentration of the regular charts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlow
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Limits within `C` at points of `ℛ_{-a}` are unique** (the child
`CodimTwoBadRowSliceLimitUniqueStatementGen`). -/
theorem codimTwoBadRowSliceLimitUnique {n : ℕ} :
    CodimTwoBadRowSliceLimitUniqueStatementGen.{u} E n := by
  intro _ _ Y X _ φ R C hRC a _ κ _ x z z' hz hz'
  obtain ⟨xs, hxs, hc⟩ := hz
  obtain ⟨xs', hxs', hc'⟩ := hz'
  have hxx : xs = xs' := funext fun k => by
    have h1 := hxs k
    have h2 := hxs' k
    generalize xs k = q1 at h1 ⊢
    generalize xs' k = q2 at h2 ⊢
    obtain ⟨t1, p1⟩ := q1
    obtain ⟨t2, p2⟩ := q2
    obtain rfl : t1 = t2 := Subtype.ext (h1.1.trans h2.1.symm)
    obtain rfl : p1 = p2 := Subtype.ext (h1.2.trans h2.2.symm)
    rfl
  subst hxx
  have hR : R.times = Iic 0 := hRC.2.1
  have hord : R.times.OrdConnected := by
    rw [hR]
    exact ordConnected_Iic
  have hnt : R.times.Nontrivial := by
    rw [hR]
    exact ⟨-1, by norm_num, 0, by simp, by norm_num⟩
  have hhist : R.flow.SamePastHistory (sliceManifoldInclusion R.flow (-a) n z)
      (sliceManifoldInclusion R.flow (-a) n z') :=
    samePastHistory_of_pointConvergesWithin_extend
      (P := fun o => limitRowFamily (fun i => (X i).toLimitRow) φ R (o.map κ))
      (C := C.reindex (Option.map κ))
      (fun t => hRC.2.2.2.2.2.1 t) (fun t => hRC.2.2.2.2.2.2.1 t) hord R.subset hc hc'
  have hacc : IsLeftAccumulationTime R.times
      ((sliceManifoldInclusion R.flow (-a) n z).time : ℝ) := by
    rw [show ((sliceManifoldInclusion R.flow (-a) n z).time : ℝ) = -a from z.2.1]
    exact SliceManifold.isLeftAccumulationTime_of_ordConnected hord hnt z
  have hins := R.flow.inseparable_of_samePastHistory _ _ hacc hhist
  have heq := IsRegularPoint.eq_of_inseparable (z : R.flow.regularPart).2 hins
  exact (SliceManifold.ext (Subtype.ext heq)).symm

end RicciFlow.Bamler.Structure
