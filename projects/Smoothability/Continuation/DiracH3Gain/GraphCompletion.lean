import Continuation.DiracSupportedGraph.FiniteJetConvergence
import Mathlib.Analysis.Normed.Operator.Basic

/-! Complete a smooth graph from a lower estimate without assuming a bounded
higher-domain operator. The true smooth output is a linear map on the original
smooth carrier; the output limit and the lower-carrier limit are independent. -/
noncomputable section
namespace IndexTheory.Index.SmoothGraphCompletionEstimate
open Filter
open scoped Topology

/-- A uniform smooth graph bound constructs a higher-domain lift and its norm
estimate from the SAME sequence, without a pre-existing bounded higher-domain
operator or any reverse weak-domain realization theorem. -/
theorem exists_lift_tendsto_norm
    {𝕜 S E L W : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup S] [Module 𝕜 S]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : S →ₗ[𝕜] E) (J : E →L[𝕜] L) (B : S →ₗ[𝕜] W)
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
  refine ⟨v, tendsto_nhds_unique ((J.continuous.tendsto v).comp hv) hu, hv, ?_⟩
  exact le_of_tendsto_of_tendsto' hv.norm (tendsto_const_nhds.mul (hf.norm.add hu.norm))
    (fun n => hbound (s n))

end IndexTheory.Index.SmoothGraphCompletionEstimate
