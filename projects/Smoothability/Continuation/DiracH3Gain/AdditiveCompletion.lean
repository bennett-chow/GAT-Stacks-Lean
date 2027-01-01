import Continuation.DiracSupportedGraph.FiniteJetConvergence
import Mathlib.Analysis.Normed.Operator.Basic

/-! The smooth completion argument needs only the original additive maps and continuity. -/
noncomputable section
namespace IndexTheory.Index.SmoothGraphCompletionEstimate
open Filter
open scoped Topology

/-- A uniform smooth graph bound constructs a higher-domain lift and its norm
estimate from the SAME sequence, without a pre-existing bounded higher-domain
operator or any reverse weak-domain realization theorem. -/
theorem exists_additive_lift_tendsto_norm
    {S E L W : Type*} [AddCommGroup S]
    [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedAddCommGroup W]
    (e : S →+ E) (J : E →+ L) (cJ : Continuous J) (B : S →+ W)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s, ‖e s‖ ≤ C * (‖B s‖ + ‖J (e s)‖))
    (s : ℕ → S) (u : L) (f : W)
    (hu : Tendsto (fun n => J (e (s n))) atTop (𝓝 u))
    (hf : Tendsto (fun n => B (s n)) atTop (𝓝 f)) :
    ∃ v : E, J v = u ∧ Tendsto (fun n => e (s n)) atTop (𝓝 v) ∧
      ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  have hc : CauchySeq (fun n => e (s n)) := by
    apply FiniteJetConvergence.cauchySeq_of_finite_jet_bound
      (fun n => e (s n)) (fun n => B (s n))
      (fun (_ : Unit) n => J (e (s n))) C hC
    · intro m n
      simpa only [map_sub, ← dist_eq_norm, Finset.univ_unique, Finset.sum_singleton]
        using hbound (s m - s n)
    · exact hf.cauchySeq
    · intro _
      exact hu.cauchySeq
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, tendsto_nhds_unique ((cJ.tendsto v).comp hv) hu, hv, ?_⟩
  exact le_of_tendsto_of_tendsto' hv.norm (tendsto_const_nhds.mul (hf.norm.add hu.norm))
    (fun n => hbound (s n))

/-- Faithfulness identifies the higher lift; the estimate keeps input-before-image order. -/
theorem exists_unique_additive_lift_norm
    {S E L W : Type*} [AddCommGroup S]
    [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedAddCommGroup W]
    (e : S →+ E) (J : E →+ L) (cJ : Continuous J) (hJ : Function.Injective J)
    (B : S →+ W) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s, ‖e s‖ ≤ C * (‖B s‖ + ‖J (e s)‖))
    (s : ℕ → S) (u : L) (f : W)
    (hu : Tendsto (fun n => J (e (s n))) atTop (𝓝 u))
    (hf : Tendsto (fun n => B (s n)) atTop (𝓝 f)) :
    ∃! v : E, J v = u ∧ ‖v‖ ≤ C * (‖u‖ + ‖f‖) := by
  obtain ⟨v, hv, _, hnorm⟩ := exists_additive_lift_tendsto_norm e J cJ B C hC hbound s u f hu hf
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · exact hnorm.trans_eq (congrArg (fun r : ℝ => C * r) (add_comm ‖f‖ ‖u‖))
  · intro w hw
    exact hJ (hw.1.trans hv.symm)

end IndexTheory.Index.SmoothGraphCompletionEstimate
