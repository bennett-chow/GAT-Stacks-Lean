import Continuation.DiracSupportedGraph.SupportedLinearCauchy
import Continuation.DiracH2SupportedGraph.SecondJetSum

/-! Transfer two finite additive jet families through an unchanged supported norm bound. -/
namespace Smoothability.DiracH2SupportedGraph

/-- First and ordered second coordinate Cauchy families control the original supported sequence. -/
theorem cauchy_of_supported_twoJet_bound
    {S E V W J : Type*} [AddGroup S] [NormedAddCommGroup E]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [Fintype J]
    (p : S → Prop) (hp : ∀ s t, p s → p t → p (s - t))
    (H : S → E) (Q : S → V) (T : J → S → W) (R : J → J → S → W)
    (hH : ∀ s t, H (s - t) = H s - H t)
    (hQ : ∀ s t, Q (s - t) = Q s - Q t)
    (hT : ∀ j s t, T j (s - t) = T j s - T j t)
    (hR : ∀ i j s t, R i j (s - t) = R i j s - R i j t)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, p s →
      ‖H s‖ ≤ C * (‖Q s‖ + ∑ j, ‖T j s‖ + ∑ i, ∑ j, ‖R i j s‖))
    (s : ℕ → S) (hs : ∀ n, p (s n))
    (hv : CauchySeq (fun n => Q (s n)))
    (hd : ∀ j, CauchySeq (fun n => T j (s n)))
    (hdd : ∀ i j, CauchySeq (fun n => R i j (s n))) :
    CauchySeq (fun n => H (s n)) := by
  let jets : J ⊕ (J × J) → S → W := Sum.elim T (fun ij => R ij.1 ij.2)
  apply DiracSupportedGraph.cauchy_of_supported_linear_bound
    p hp H Q jets hH hQ
  · intro k x y
    cases k with
    | inl j => exact hT j x y
    | inr ij => exact hR ij.1 ij.2 x y
  · obtain ⟨C, hC, hbound⟩ := hb
    refine ⟨C, hC, fun x hx => ?_⟩
    simpa only [jets, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using
      bound_with_twoJet_sum _ C _ (fun j => T j x) (fun i j => R i j x) (hbound x hx)
  · exact hs
  · exact hv
  · intro k
    cases k with
    | inl j => exact hd j
    | inr ij => exact hdd ij.1 ij.2

end Smoothability.DiracH2SupportedGraph
