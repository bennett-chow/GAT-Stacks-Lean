/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.SpacetimeExtension

/-! # Compactness on an exhausting sequence of moving spacetime charts -/

noncomputable section
open Set Filter Topology
open scoped Topology ContDiff
namespace BryantLaw
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem jets_eq_of_agree {g f : ℝ × E → F} {O : Set (ℝ × E)} (hO : IsOpen O)
    (h : EqOn g f O) {p : ℝ × E} (hp : p ∈ O) (k : ℕ) :
    iteratedFDeriv ℝ k (fun x => g (p.1,x)) p.2 =
    iteratedFDeriv ℝ k (fun x => f (p.1,x)) p.2 := by
  have he : (fun x => g (p.1,x)) =ᶠ[𝓝 p.2] fun x => f (p.1,x) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hp)] with x hx
    exact h hx
  exact (he.iteratedFDeriv ℝ k).self_of_nhds

/-- Compactness on varying domains. The actual maps need only be smooth on
their own domains, which exhaust each compact subset of the limit domain.
The returned convergence is for the original maps and their derivatives. -/
theorem exists_spatial_jet_subsequence_on_exhausting_domains {D : Set (ℝ × E)} (hD : IsOpen D)
    (U : ℕ → Set (ℝ × E)) (hU : ∀ n, IsOpen (U n)) (f : ℕ → ℝ → E → F)
    (hs : ∀ n, ContDiffOn ℝ ∞ (fun p : ℝ × E => f n p.1 p.2) (U n))
    (hcover : ∀ K : Set (ℝ × E), IsCompact K → K ⊆ D → ∀ᶠ n in atTop, K ⊆ U n)
    (hB : SpacetimeSpatialBounds D f) (ht : TimeEquicontinuousValues D f) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → E → F), StrictMono φ ∧
      (∀ t, ContDiffOn ℝ ∞ (u t) {x | (t,x) ∈ D}) ∧
      (∀ p ∈ D, Tendsto (fun q : ℕ × (ℝ × E) => f (φ q.1) q.2.1 q.2.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (u p.1 p.2))) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ k (u p.1) p.2) D ∧
        ∀ p ∈ D, Tendsto (fun q : ℕ × (ℝ × E) => iteratedFDeriv ℝ k (f (φ q.1) q.2.1) q.2.2)
          (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ k (u p.1) p.2)) := by
  obtain ⟨σ,g,hσ,hg,he⟩ := smooth_extensions_on_exhausting_domains hD U hU
    (fun n p => f n p.1 p.2) hs hcover
  let G n t x := g n (t,x)
  have hG n : ContinuousOn (fun p : ℝ × E => G n p.1 p.2) D := (hg n).continuous.continuousOn
  have hS n t : ContDiffOn ℝ ∞ (G n t) {x | (t,x) ∈ D} :=
    ((hg n).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hb : SpacetimeSpatialBounds D G := by
    intro k K hK hKD
    obtain ⟨C,hC⟩ := hB k K hK hKD
    obtain ⟨O,hO,hKO,_,heq⟩ := he K hK hKD
    refine ⟨C,?_⟩
    filter_upwards [hσ.tendsto_atTop hC,heq] with n hn hn'
    intro p hp
    exact (jets_eq_of_agree hO hn' (hKO hp) k) ▸ hn p hp
  have hm : TimeEquicontinuousValues D G := by
    intro p hp ε hε
    obtain ⟨O,hO,hpO,_,heq⟩ := he {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    have hp' := singleton_subset_iff.mp hpO
    have hq : ∀ᶠ t in 𝓝 p.1, (t,p.2) ∈ O :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hp')
    have htf := (hσ.tendsto_atTop.prodMap (tendsto_id : Tendsto id (𝓝 p.1) (𝓝 p.1))) (ht p hp ε hε)
    filter_upwards [htf,tendsto_fst heq,tendsto_snd hq] with q hn hn' hq'
    change dist (g q.1 (q.2,p.2)) (g q.1 p) < ε
    rw [hn' hq',hn' hp']
    exact hn
  obtain ⟨τ,u,hτ,hsu,hv,hj⟩ := exists_spacetime_spatially_smooth_subsequence hD G hG hS hb hm
  refine ⟨σ ∘ τ,u,hσ.comp hτ,hsu,fun p hp => ?_,fun k => ⟨(hj k).1,fun p hp => ?_⟩⟩
  · obtain ⟨O,hO,hpO,_,heq⟩ := he {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    apply (hv p hp).congr'
    filter_upwards [tendsto_fst (hτ.tendsto_atTop heq),
      tendsto_snd (hO.mem_nhds (singleton_subset_iff.mp hpO))] with q hn hq
    exact hn hq
  · obtain ⟨O,hO,hpO,_,heq⟩ := he {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    apply ((hj k).2 p hp).congr'
    filter_upwards [tendsto_fst (hτ.tendsto_atTop heq),
      tendsto_snd (hO.mem_nhds (singleton_subset_iff.mp hpO))] with q hn hq
    exact jets_eq_of_agree hO hn hq k

end BryantLaw
