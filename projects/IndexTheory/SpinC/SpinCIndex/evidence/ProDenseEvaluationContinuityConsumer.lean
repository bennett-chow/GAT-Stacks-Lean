import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Continuity of completed evaluations from dense continuous inputs and one
uniform difference estimate. This is a local chart lemma; it does not assume
that the completed sections were already continuous. -/

noncomputable section
open Filter Set
open scoped Topology
namespace IndexTheory.SpinCIndex.ProDenseEvaluationContinuityConsumer

/-- Uniformly bounded evaluation differences transfer continuity on a set
from a dense family of regularity vectors to every completed vector. -/
theorem continuousOn_of_dense_evaluation
    {X S W F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedAddCommGroup F]
    (lift : S → W) (hd : DenseRange lift) (ev : W → X → F)
    (U : Set X) (A : ℝ)
    (hbound : ∀ w v x, x ∈ U → ‖ev w x - ev v x‖ ≤ A * ‖w - v‖)
    (hs : ∀ s, ContinuousOn (ev (lift s)) U) (w : W) :
    ContinuousOn (ev w) U := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd w)
  choose s hsu using hu
  have htzero : Tendsto (fun n => A * ‖w - u n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := w)).sub ht).norm.const_mul A
  have hunif : TendstoUniformlyOn (fun n => ev (u n)) (ev w) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [htzero.eventually (gt_mem_nhds hε)] with n hn x hx
    simpa only [dist_eq_norm] using (hbound w (u n) x hx).trans_lt hn
  apply hunif.continuousOn
  apply Filter.Eventually.frequently
  filter_upwards [] with n
  rw [← hsu n]
  exact hs (s n)

#check @continuousOn_of_dense_evaluation
#print axioms continuousOn_of_dense_evaluation

end IndexTheory.SpinCIndex.ProDenseEvaluationContinuityConsumer
