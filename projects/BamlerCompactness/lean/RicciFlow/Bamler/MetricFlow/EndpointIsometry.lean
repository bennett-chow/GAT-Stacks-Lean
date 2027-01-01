/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CommonEndpointIsometry
import RicciFlow.Bamler.MetricFlow.EndpointIsometryLaws
import RicciFlow.Topology.Order.RightLimitClosure
/-! # The unique compatible isometry at a missing right-limit time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Two continuous full-support extensions have a unique endpoint isometry at
a missing right-limit time with a nonempty original future. It preserves every
incoming original row and every outgoing row to an earlier original slice. -/
theorem existsUnique_endpoint_isometry
    {I J K : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    (Q : MetricFlow.{u} K) {HP HQ : ℝ≥0}
    (hP : P.IsHConcentrated HP) (hQ : Q.IsHConcentrated HQ)
    (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (f : FlowIsometricEmbedding F P hIJ) (g : FlowIsometricEmbedding F Q hIK)
    {a : ℝ} (haJ : a ∈ J) (haK : a ∈ K)
    (haR : a ∈ rightLimitClosure I) (haI : a ∉ I)
    (hcP : P.IsFutureContinuousAt ⟨a, haJ⟩) (hcQ : Q.IsFutureContinuousAt ⟨a, haK⟩)
    (hsP : P.sliceSupport ⟨a, haJ⟩ = univ) (hsQ : Q.sliceSupport ⟨a, haK⟩ = univ)
    (hfuture : ∃ T : I, a < (T : ℝ) ∧ Nonempty (F.Slice T)) :
    ∃! j : P.Slice ⟨a, haJ⟩ ≃ᵢ Q.Slice ⟨a, haK⟩,
      (∀ (T : I) (haT : a < (T : ℝ)) (w : F.Slice T),
        (P.kernel ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w)).map j =
          Q.kernel ⟨a, haK⟩ ⟨T, hIK T.property⟩ haT.le (g.slice T w)) ∧
      (∀ (S : I) (hSa : (S : ℝ) < a) (x : P.Slice ⟨a, haJ⟩),
        (P.kernel ⟨S, hIJ S.property⟩ ⟨a, haJ⟩ hSa.le x).map
          ((f.slice S).symm.trans (g.slice S)) =
            Q.kernel ⟨S, hIK S.property⟩ ⟨a, haK⟩ hSa.le (j x)) := by
  obtain ⟨T₀, haT₀, ⟨w₀⟩⟩ := hfuture
  obtain ⟨r, hrI, _, hr, hrlim⟩ := exists_strictAnti_seq_of_mem_rightLimitClosure haR haI
  let rI (n : ℕ) : I := ⟨r n, hrI n⟩
  obtain ⟨j, hj⟩ := exists_endpoint_isometry_of_common_original_slices F P Q hP hQ
    hIJ hIK f g haJ haK hcP hcQ hsP hsQ T₀ haT₀ w₀ rI hr hrlim
  refine ⟨j, ⟨hj, ?_⟩, ?_⟩
  · intro S hSa x
    exact f.map_outgoing_kernel_of_incoming_map F P Q hP hIJ hIK g haJ haK hcP
      T₀ haT₀ w₀ rI hr hrlim j hj S hSa x (hsP ▸ mem_univ x)
  · intro j' hj'
    exact f.endpoint_isometry_eq F P Q hP hIJ hIK g haJ haK hcP hsP
      T₀ haT₀ w₀ rI hr hrlim j' j hj'.1 hj
end Bamler.MetricFlow
