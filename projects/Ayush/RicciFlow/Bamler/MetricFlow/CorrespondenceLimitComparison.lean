/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCompactKernelBound
import RicciFlow.Bamler.MetricFlow.CorrespondenceCouplingTransfer
import RicciFlow.MeasureTheory.Measure.CommonMarginalApproximation
/-! # Backward-row cost bound for every fixed coupling to an approaching flow -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u2 v2 w2
variable {ι : Type w2} {I : ι → Set ℝ} {F : ∀ n, MetricFlow.{u2} (I n)} {A J : Set ℝ}
/-- EVERY fixed actual terminal coupling to an approaching flow has backward
kernel cost at most its terminal ambient cost plus twice an eventual uniform
within-distance bound from the fixed old flow to the approximating flows.
Actual terminal couplings with vanishing spatial cost and actual point/row
approximations suffice; compact restrictions are removed in the proof. -/
theorem lintegral_kernelTransportCost_le_of_approaching_flows
    (C : Correspondence.{u2, v2} F A) (φ : ℕ → ι) (i j : ι)
    (μ : ∀ n, (F n).ConjugateHeatFlow) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)] [SeparableSpace (C.Space t)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (φ n)) (ht : ∀ n, (t : ℝ) ∈ C.times (φ n))
    (hsi : (s : ℝ) ∈ C.times i) (hti : (t : ℝ) ∈ C.times i)
    (hsj : (s : ℝ) ∈ C.times j) (htj : (t : ℝ) ∈ C.times j)
    (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    {q : Measure ((F i).Slice ⟨t, C.subset_domain i hti⟩ ×
      (F j).Slice ⟨t, C.subset_domain j htj⟩)}
    (hq : q.IsCoupling ((μ i).probability ⟨t, C.subset_domain i hti⟩)
      ((μ j).probability ⟨t, C.subset_domain j htj⟩))
    (p : ∀ n, Measure ((F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩ ×
      (F j).Slice ⟨t, C.subset_domain j htj⟩))
    (hp : ∀ n, (p n).IsCoupling ((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩)
      ((μ j).probability ⟨t, C.subset_domain j htj⟩))
    (hlim : Tendsto (fun n => ∫⁻ z, edist (C.embedding (φ n) ⟨t, ht n⟩ z.1)
      (C.embedding j ⟨t, htj⟩ z.2) ∂p n) atTop (𝓝 0))
    (ha : ∀ y : (F j).Slice ⟨t, C.subset_domain j htj⟩,
      ∃ xn : ∀ n, (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩,
      Tendsto (fun n => C.embedding (φ n) ⟨t, ht n⟩ (xn n)) atTop
        (𝓝 (C.embedding j ⟨t, htj⟩ y)) ∧
      Tendsto (fun n => C.kernelTransportCost (φ n) j
        ⟨s, hs n, hsj⟩ ⟨t, ht n, htj⟩ hst (xn n, y)) atTop (𝓝 0))
    (D : ℝ≥0∞)
    (hD : ∀ᶠ n in atTop, C.fDistanceWithin i (φ n) (μ i) (μ (φ n)) J ≤ D) :
    (∫⁻ z, C.kernelTransportCost i j ⟨s, hsi, hsj⟩ ⟨t, hti, htj⟩ hst z ∂q) ≤
      (∫⁻ z, edist (C.embedding i ⟨t, hti⟩ z.1) (C.embedding j ⟨t, htj⟩ z.2) ∂q) + 2 * D := by
  apply Measure.IsCoupling.lintegral_le_of_common_marginal_approximation
    ((μ i).probability ⟨t, C.subset_domain i hti⟩)
    (fun n => ((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩ : Measure _))
    ((μ j).probability ⟨t, C.subset_domain j htj⟩) hq p hp
    (C.embedding i ⟨t, hti⟩) (C.measurable_embedding i ⟨t, hti⟩)
    (fun n => C.embedding (φ n) ⟨t, ht n⟩)
    (fun n => C.measurable_embedding (φ n) ⟨t, ht n⟩)
    (C.embedding j ⟨t, htj⟩) (C.measurable_embedding j ⟨t, htj⟩)
    (C.kernelTransportCost i j ⟨s, hsi, hsj⟩ ⟨t, hti, htj⟩ hst)
    (C.measurable_kernelTransportCost i j _ _ hst)
    (fun n => C.kernelTransportCost (φ n) j ⟨s, hs n, hsj⟩ ⟨t, ht n, htj⟩ hst)
    (fun n => C.measurable_kernelTransportCost (φ n) j _ _ hst)
    (fun n => C.kernelTransportCost i (φ n) ⟨s, hsi, hs n⟩ ⟨t, hti, ht n⟩ hst)
    (fun n => C.measurable_kernelTransportCost i (φ n) _ _ hst) (2 * D) ?_ ?_ hlim ?_
  · intro n x y z
    exact C.kernelTransportCost_triangle i (φ n) j
      ⟨s, ⟨hsi, hs n⟩, hsj⟩ ⟨t, ⟨hti, ht n⟩, htj⟩ hst x y z
  · filter_upwards [hD] with n hn r hr
    exact (C.lintegral_kernelTransportCost_le_cost_add_twice_fDistanceWithin i (φ n)
      ⟨s, hsi, hs n⟩ ⟨t, hti, ht n⟩ hst (μ i) (μ (φ n)) hsJ htJ hr).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl hn))
  · intro K hK ε hε
    exact C.eventually_kernelTransportCost_le_edist_add_on_compact
      φ j s t hs ht hsj htj hst ha hK hε
end Bamler.MetricFlow.Correspondence
