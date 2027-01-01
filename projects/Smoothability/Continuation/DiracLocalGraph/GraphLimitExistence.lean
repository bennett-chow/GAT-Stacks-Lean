import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-! Complete-space limits with identification through the actual continuous inclusion. -/
namespace Smoothability.DiracLocalGraph
open Filter
open scoped Topology

/-- A simultaneous local graph sequence, retaining the supplied original maps and weaker image. -/
def HasLocalizedGraphApproximation
    {S A B L : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : S → A) (d : S → B) (i : A → L) (U : L) : Prop :=
  ∃ (ψ : ℕ → S) (v : A) (w : B),
    Tendsto (fun n => e (ψ n)) atTop (𝓝 v) ∧
    Tendsto (fun n => d (ψ n)) atTop (𝓝 w) ∧ i v = U

/-- Two genuine Cauchy sequences have limits, and a continuous inclusion identifies
an already known limit of the first sequence in the weaker space. -/
theorem exists_graph_limits_of_cauchy
    {S A B L : Type*} [MetricSpace A] [CompleteSpace A]
    [MetricSpace B] [CompleteSpace B] [TopologicalSpace L] [T2Space L]
    (e : S → A) (d : S → B) (i : A → L) (hi : Continuous i)
    (ψ : ℕ → S) (U : L)
    (hv : CauchySeq (fun n => e (ψ n)))
    (hw : CauchySeq (fun n => d (ψ n)))
    (hU : Tendsto (fun n => i (e (ψ n))) atTop (𝓝 U)) :
    ∃ v : A, ∃ w : B,
      Tendsto (fun n => e (ψ n)) atTop (𝓝 v) ∧
      Tendsto (fun n => d (ψ n)) atTop (𝓝 w) ∧ i v = U := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hw
  exact ⟨v, w, hv, hw, tendsto_nhds_unique ((hi.tendsto v).comp hv) hU⟩

end Smoothability.DiracLocalGraph
