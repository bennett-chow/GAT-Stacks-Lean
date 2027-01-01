import Continuation.DiracSupportedGraph.FiniteJetConvergence

/-! Transfer supported coordinate Cauchy data through the original additive maps. -/
namespace Smoothability.DiracSupportedGraph
/-- A supported finite-jet estimate yields Cauchy convergence after any original additive maps. -/
theorem cauchy_of_supported_linear_bound
    {S E V W J : Type*} [AddGroup S] [NormedAddCommGroup E]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [Fintype J]
    (p : S → Prop) (hp : ∀ s t, p s → p t → p (s - t))
    (H : S → E) (Q : S → V) (T : J → S → W)
    (hH : ∀ s t, H (s - t) = H s - H t)
    (hQ : ∀ s t, Q (s - t) = Q s - Q t)
    (hT : ∀ j s t, T j (s - t) = T j s - T j t)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, p s →
      ‖H s‖ ≤ C * (‖Q s‖ + ∑ j, ‖T j s‖))
    (s : ℕ → S) (hs : ∀ n, p (s n))
    (hv : CauchySeq (fun n => Q (s n))) (hd : ∀ j, CauchySeq (fun n => T j (s n))) :
    CauchySeq (fun n => H (s n)) := by
  obtain ⟨C, hC, hc⟩ := hb
  apply IndexTheory.Index.FiniteJetConvergence.cauchySeq_of_finite_jet_bound
    (fun n => H (s n)) (fun n => Q (s n)) (fun j n => T j (s n)) C hC _ hv hd
  intro m n
  simpa only [dist_eq_norm, hH, hQ, hT] using hc (s m - s n) (hp _ _ (hs m) (hs n))
end Smoothability.DiracSupportedGraph
