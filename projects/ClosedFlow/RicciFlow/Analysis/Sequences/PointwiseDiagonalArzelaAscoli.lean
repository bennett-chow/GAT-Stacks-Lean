/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.Sequences
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A pointwise diagonal Arzelà–Ascoli selection (J668, (Q2b))

On a separable topological space, a sequence of real functions that is eventually bounded at
each point and eventually equicontinuous at each point has, below every subsequence, a further
subsequence converging pointwise to a continuous limit.

Proof: clamp the values on a countable dense set into a compact box of `D → ℝ` (first countable
since `D` is countable), extract a convergent subsequence there, then propagate the convergence
to every point by equicontinuity (the sequence is Cauchy) and pass the equicontinuity bound to
the limit. No compactness or local compactness of the domain is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace RicciFlow.Analysis.Sequences

/-- **Pointwise diagonal Arzelà–Ascoli.** Below every subsequence `κ`, a sequence of real
functions on a separable space that is eventually bounded and eventually equicontinuous at each
point has a further subsequence `κ'` converging pointwise to a continuous `G`. -/
theorem exists_subseq_tendsto_continuous_of_eventually_equicontinuous {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (g : ℕ → X → ℝ)
    (hb : ∀ x, ∃ B : ℝ, ∀ᶠ k in atTop, |g k x| ≤ B)
    (he : ∀ x, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ V, |g k z - g k x| < ε)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) :
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ G : X → ℝ, Continuous G ∧
      ∀ x, Tendsto (fun m => g (κ (κ' m)) x) atTop (𝓝 (G x)) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDc.to_subtype
  choose B hB using hb
  let v : ℕ → D → ℝ := fun m d => max (-|B d|) (min |B d| (g (κ m) d))
  have hbox : IsCompact (Set.pi univ fun d : D => Icc (-|B d|) |B d|) :=
    isCompact_univ_pi fun d => isCompact_Icc
  have hmem : ∀ m, v m ∈ Set.pi univ fun d : D => Icc (-|B d|) |B d| := by
    intro m d _
    exact ⟨le_max_left _ _,
      max_le (by linarith [abs_nonneg (B d)]) (min_le_left _ _)⟩
  have hev : ∀ d : D, ∀ᶠ m in atTop, v m d = g (κ m) d := by
    intro d
    filter_upwards [hκ.tendsto_atTop.eventually (hB d)] with m hm
    obtain ⟨h1, h2⟩ := abs_le.1 hm
    have h3 : B d ≤ |B d| := le_abs_self _
    simp only [v]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hbox.tendsto_subseq hmem
  have hκφ : StrictMono (fun m => κ (φ m)) := hκ.comp hφ
  have hconvD : ∀ d : D, Tendsto (fun m => g (κ (φ m)) d) atTop (𝓝 (a d)) := by
    intro d
    have h1 : Tendsto (fun m => v (φ m) d) atTop (𝓝 (a d)) := tendsto_pi_nhds.1 hlim d
    exact h1.congr' ((hφ.tendsto_atTop.eventually (hev d)).mono fun m hm => hm)
  have hcauchy : ∀ x, CauchySeq (fun m => g (κ (φ m)) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨V, hV, N0, hN0⟩ := he x (ε / 3) (by positivity)
    obtain ⟨d, hdV, hdD⟩ := mem_closure_iff_nhds.1 (hDd x) V hV
    obtain ⟨N1, hN1⟩ :=
      Metric.cauchySeq_iff.1 (hconvD ⟨d, hdD⟩).cauchySeq (ε / 3) (by positivity)
    refine ⟨max N0 N1, fun m hm n hn => ?_⟩
    have h1 := hN0 (κ (φ m)) (le_trans (le_of_max_le_left hm) (hκφ.id_le m)) d hdV
    have h2 := hN0 (κ (φ n)) (le_trans (le_of_max_le_left hn) (hκφ.id_le n)) d hdV
    have h3 := hN1 m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [Real.dist_eq] at h3 ⊢
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  let G : X → ℝ := fun x => limUnder atTop (fun m => g (κ (φ m)) x)
  have hG : ∀ x, Tendsto (fun m => g (κ (φ m)) x) atTop (𝓝 (G x)) :=
    fun x => (hcauchy x).tendsto_limUnder
  refine ⟨φ, hφ, G, ?_, hG⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV, N, hN⟩ := he x (ε / 2) (by positivity)
  filter_upwards [hV] with z hz
  have hle : dist (G z) (G x) ≤ ε / 2 := by
    refine le_of_tendsto ((hG z).dist (hG x)) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [Real.dist_eq]
    exact (hN _ (le_trans hm (hκφ.id_le m)) z hz).le
  linarith

end RicciFlow.Analysis.Sequences
