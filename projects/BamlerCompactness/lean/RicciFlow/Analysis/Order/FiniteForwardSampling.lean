/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Order.UniformPointwiseConvergence
import RicciFlow.Order.FiniteForwardSelection
/-! # One finite forward sampling before an eventual sequence tail -/
open Set Filter TopologicalSpace
open scoped Topology
/-- On a compact continuity set for a pointwise limit with a common one-sided modulus,
choose ONE finite set of actual times and its monotone LEAST future selector before
the sequence index. It fixes sampled times, has the prescribed time accuracy and
controls every original function increment uniformly on one common tail. -/
theorem IsCompact.exists_eventual_finite_forward_sampling
    {I : Set ℝ} {K : Set I} (hK : IsCompact K) (f : ℕ → I → ℝ) (D : I → ℝ)
    (hD : ContinuousOn D K) (ω : ℝ → ℝ)
    (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ n, ∀ s ∈ K, ∀ t ∈ K, s ≤ t → f n s ≤ f n t + ω ((t : ℝ) - s))
    (hlim : ∀ t ∈ K, Tendsto (fun n => f n t) atTop (𝓝 (D t)))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ S : Finset I, (∀ t ∈ S, t ∈ K) ∧
      ∃ τ : K → (S : Set I), Monotone τ ∧
        (∀ t : K, (t : I) ≤ (τ t : I)) ∧
        (∀ (t : K) (s : (S : Set I)), (t : I) ≤ (s : I) → (τ t : I) ≤ s) ∧
        (∀ t : K, (t : I) ∈ S → (τ t : I) = t) ∧
        (∀ t : K, ((τ t : I) : ℝ) - (t : I) < δ) ∧
        ∀ᶠ n in atTop, ∀ t : K, f n (τ t) - f n t < η := by
  have hconv := Filter.tendstoUniformlyOn_of_pointwise_of_order_modulus
    hK f D hD ω hω hω0 hmod hlim
  obtain ⟨d,hd,hDc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hD) (η / 3) (by positivity)
  obtain ⟨S,hSK,hbr⟩ := hK.exists_finset_order_bracketing (lt_min hδ hd)
  have hcover : ∀ t ∈ K, ∃ q ∈ (S : Set I), t ≤ q := by
    intro t ht
    obtain ⟨_,_,q,hq,_,htq,_⟩ := hbr t ht
    exact ⟨q,hq,htq⟩
  obtain ⟨τ,hτ,hge,hmin,hfix⟩ := S.finite_toSet.exists_monotone_least_future hcover
  have hgap (t : K) : ((τ t : I) : ℝ) - (t : I) < min δ d := by
    obtain ⟨p,_,q,hq,hpt,htq,hwidth⟩ := hbr t t.2
    have hmq := hmin t ⟨q,hq⟩ htq
    have hmq' : ((τ t : I) : ℝ) ≤ q := hmq
    have hpt' : (p : ℝ) ≤ (t : I) := hpt
    linarith
  refine ⟨S,hSK,τ,hτ,hge,hmin,hfix,fun t => (hgap t).trans_le (min_le_left _ _),?_⟩
  have hu := Metric.tendstoUniformlyOn_iff.mp hconv (η / 3) (by positivity)
  filter_upwards [hu] with n hn
  intro t
  have hτK := hSK (τ t) (τ t).2
  have hdist : dist (τ t : I) (t : I) < d := by
    rw [Subtype.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show ((t : I) : ℝ) ≤ ((τ t : I) : ℝ) from hge t))]
    exact (hgap t).trans_le (min_le_right _ _)
  have hdd := hDc (τ t) hτK t t.2 hdist
  have hleft := hn (τ t) hτK
  have hright := hn t t.2
  rw [Real.dist_eq,abs_lt] at hdd hleft hright
  linarith [hdd.2,hleft.1,hright.2]
