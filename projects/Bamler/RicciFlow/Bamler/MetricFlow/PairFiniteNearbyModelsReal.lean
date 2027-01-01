/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairFiniteNearbyModels
/-! # Actual finite nearby models with real time subsets -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Bamler.MetricFlowPair
universe u
/-- Real-time formulation of the compact nearby-model producer. The finite
set, sampler, original source times and actual canonical costs are retained. -/
theorem exists_eventual_finite_nearby_models_on_real_set
    {I K : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    (hK : IsCompact K) (hKI : K ⊆ I) (D : I → ℝ)
    (hD : ContinuousOn D {t : I | (t : ℝ) ∈ K})
    (hlim : ∀ t : K, Tendsto (fun n => (P n).conjugate.meanDistance
      ⟨t, (hP n).fully (hKI t.2)⟩) atTop (𝓝 (D ⟨t,hKI t.2⟩)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, ∃ hS : ∀ t ∈ S, t ∈ K,
      ∃ τ : K → (S : Set ℝ), Monotone τ ∧
        ∃ hge : ∀ t : K, (t : ℝ) ≤ τ t,
        (∀ t : K, (t : ℝ) ∈ S → (τ t : ℝ) = t) ∧
        (∀ t : K, (τ t : ℝ) - t < δ) ∧
        ∀ᶠ n in atTop, ∀ t : K,
          ∃ e : Metric.CommonEmbedding
              ((P n).flow.Slice ⟨t,(hP n).fully (hKI t.2)⟩)
              ((P n).flow.Slice ⟨τ t,(hP n).fully (hKI (hS _ (τ t).2))⟩),
            (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
              ∂(P n).flow.kernel ⟨t,(hP n).fully (hKI t.2)⟩
                ⟨τ t,(hP n).fully (hKI (hS _ (τ t).2))⟩ (hge t) y
              ∂((P n).conjugate.probability ⟨τ t,(hP n).fully (hKI (hS _ (τ t).2))⟩ :
                Measure _)) ≤ ENNReal.ofReal (ε * r) := by
  classical
  let K' : Set I := {t | (t : ℝ) ∈ K}
  have himage : (Subtype.val : I → ℝ) '' K' = K := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩; exact hs
    · intro ht; exact ⟨⟨t,hKI ht⟩,ht,rfl⟩
  have hK' : IsCompact K' := Subtype.isCompact_iff.mpr (himage ▸ hK)
  obtain ⟨S,hS,τ,hτ,hge,hfix,hgap,hmodels⟩ := exists_eventual_finite_nearby_models
    hI hbounded hr hb P hP hK' D hD (fun t ht => hlim ⟨t,ht⟩) hε hδ
  let S' := S.image (Subtype.val : I → ℝ)
  have hS' : ∀ t ∈ S', t ∈ K := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact hS s hs
  let lift (t : K) : K' := ⟨⟨t,hKI t.2⟩,t.2⟩
  let τ' (t : K) : (S' : Set ℝ) :=
    ⟨(τ (lift t) : I),Finset.mem_image_of_mem _ (τ (lift t)).2⟩
  have hτ' : Monotone τ' := fun s t hst => hτ (show lift s ≤ lift t from hst)
  have hge' (t : K) : (t : ℝ) ≤ τ' t := hge (lift t)
  refine ⟨S',hS',τ',hτ',hge',?_,fun t => hgap (lift t),?_⟩
  · intro t ht
    have htS : ((lift t : K') : I) ∈ S := by
      obtain ⟨s,hs,heq⟩ := Finset.mem_image.mp ht
      have hs' : s = (lift t : I) := Subtype.ext heq
      simpa only [← hs'] using hs
    exact congrArg (Subtype.val : I → ℝ) (hfix (lift t) htS)
  · filter_upwards [hmodels] with n hn
    intro t
    exact hn (lift t)
end Bamler.MetricFlowPair
