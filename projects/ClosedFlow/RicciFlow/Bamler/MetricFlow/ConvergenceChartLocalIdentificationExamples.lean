/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentification
/-! # Non-vacuity of `ConvergenceChart.local_identification` (lane B3)

Bamler, Theorem 9.24, Claim 9.24.1 (TeX l.6232–6275), S-924B §2 "B3": an atlas member, shifted
past the stages where its maps are embeddings, is a second local limit of itself, so all
hypotheses of `ConvergenceChart.local_identification` hold jointly for every `Setting` with an
atlas member and a point at an interior chart time.
-/
open Set Filter Topology
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Non-vacuity of Claim 9.24.1's local core** (Theorem 9.24, Claim 9.24.1, TeX l.6232–6275;
S-924B §2 "B3"). For an atlas member `K` of a `Setting`, a point `p₀` and an interior chart time
`t₀`, the shift `K' = K.comp (· + N)` past the stages where `K`'s maps are embeddings is a second
local limit of itself (`Q = K.lim`, `g' = K.lim.metric`, `ι' = K'.toCarrier`, `τ = 0`, base point
`(p₀, t₀)`), so every hypothesis of `ConvergenceChart.local_identification` holds; its conclusion
gives a smooth injective `χ` near `p₀` with `χ p₀ = p₀`, isometric for `g^∞_{t₀}`. V-9 (Claim 2):
`t₀` is an interior time. Label **P**. -/
theorem ConvergenceChart.local_identification_self {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) (p₀ : K.lim.Carrier) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior K.lim.times) :
    ∃ W : Set K.lim.Carrier, IsOpen W ∧ p₀ ∈ W ∧ ∃ χ : K.lim.Carrier → K.lim.Carrier,
      χ p₀ = p₀ ∧ ContMDiffOn (𝓡 K.lim.dim) (𝓡 K.lim.dim) ∞ χ W ∧ InjOn χ W ∧
      ∀ y ∈ W, ∀ e : TangentSpace (𝓡 K.lim.dim) y, (K.lim.metric t₀).inner (χ y)
        (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) χ y e) (mfderiv (𝓡 K.lim.dim) (𝓡 K.lim.dim) χ y e) =
        (K.lim.metric t₀).inner y e e := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp K.eventually_embedding
  have hκ : StrictMono (· + N) := fun _ _ h => Nat.add_lt_add_right h N
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
  have hab : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ K.lim.times := fun s hs => interior_subset (hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hs.1, hs.2]))
  have hint : 0 + t₀ ∈ interior K.lim.times := by rwa [zero_add]
  have ht : ∀ k, 0 + t₀ ∈ (K.chart (k + N)).times := fun k =>
    (hN _ (Nat.le_add_left N k)).1 (interior_subset hint)
  obtain ⟨_, _, W, hWo, hp₀, δ, hδ, _, _, χ, hχ0, hχs, hχi, hiso, _, _⟩ :=
    (K.comp hκ).local_identification (a := t₀ - ε / 2) (b := t₀ + ε / 2)
      (hS.comp_strictMono hκ) (fun σ => K.lim.metric σ)
      (fun _ => 0) 0 tendsto_const_nhds (K.comp hκ).chart (K.comp hκ).toCarrier
      (fun k σ hσ => by rw [zero_add]; exact (hN _ (Nat.le_add_left N k)).1 (hab hσ))
      (fun k => (hN _ (Nat.le_add_left N k)).2.1) (fun k => (hN _ (Nat.le_add_left N k)).2.2)
      (fun L hL j ε' hε' => ((K.comp hκ).metric_tendsto L hL _ _ hab j ε' hε').mono
        fun _ ⟨_, h⟩ σ hσ => by rw [zero_add]; exact h σ hσ)
      p₀ p₀ t₀ ⟨by linarith, by linarith⟩ hint
      ⟨fun k => (K.chart (k + N)).toSpaceTime (K.toCarrier (k + N) p₀, ⟨_, ht k⟩),
        fun _ _ => rfl, ((K.comp hκ).convergesIff_self p₀ ⟨_, interior_subset hint⟩ _).2
          ⟨fun _ => (p₀, 0 + t₀), Eventually.of_forall fun k => ⟨ht k, interior_subset hint, rfl⟩,
            tendsto_const_nhds⟩⟩
  refine ⟨W, hWo, hp₀, χ, hχ0, hχs, hχi, fun y hy e => ?_⟩
  have h := hiso t₀ ⟨sub_lt_self t₀ hδ, lt_add_of_pos_right t₀ hδ⟩ y hy e e
  rw [zero_add] at h
  exact h

end Bamler.MetricFlow.SmoothConvergence
