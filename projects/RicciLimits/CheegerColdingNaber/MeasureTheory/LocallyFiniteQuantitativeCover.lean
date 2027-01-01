/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.PowerRatioQuantitativeCover
import CheegerColdingNaber.MeasureTheory.LocallyFiniteDiscretePreparation

/-! Quantitative local covers without restricting the doubling hypothesis. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace MeasureTheory

/-- Keep the original locally finite doubling measure for differentiation.
A finite buffer is used only for the greedy mass budget. Exact containment
transfers its ball comparison and final cover loss; no doubling of the
restricted measure is assumed. Cover parameters precede all later tolerances. -/
theorem exists_locallyFinite_quantitative_slope_energy_cover
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A : ℝ≥0}
    (hF : LipschitzWith A F) {G U : Set X} (hG : MeasurableSet G)
    (hGb : TotallyBounded G) (hU : MeasurableSet U) (hUfin : μ U ≠ ∞)
    (K : X → ℝ) (hKm : Measurable K) (hK : ∀ x ∈ G, 0 ≤ K x)
    (hKI : LocallyIntegrable (fun x => K x ^ 2) μ)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K x * dist x y)
    (d : ℕ) {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (hbuffer : ∀ z ∈ G, closedBall z S ⊆ U)
    (hcomp : ∀ z ∈ G, ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ d) * μ (closedBall z a)) :
    ∃ N : ℕ, 0 < N ∧ ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      ∀ ξ χ : ℝ≥0, 0 < ξ → 0 < χ → ∀ ψ Rmax : ℝ, 0 < ψ → 0 < Rmax →
      ∀ r : ℕ → ℝ≥0, (∀ m, 0 < r m) → Tendsto (fun m => (r m : ℝ)) atTop (𝓝 0) →
      ∃ m : ℕ, (r m : ℝ) < Rmax ∧
        ∃ P : ℕ → Set X, (∀ n, P n ⊆ G ∧ (P n).Finite) ∧
          ∃ s : (Σ n : Fin N, P n) → ℝ,
            (∀ j, ((δ / 4) ^ N * r m : ℝ≥0) / 2 < s j ∧
              0 < s j ∧ s j < (r m * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) ∧
              (r m * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) ≤ r m ∧
              μ (sphere j.2.val (s j)) = 0) ∧
            (∀ j : (Σ n : Fin N, P n), ∀ x ∈ closedBall j.2.val (r m * (δ / 4) ^ (j.1 : ℕ)),
              ∀ y ∈ closedBall j.2.val (r m * (δ / 4) ^ (j.1 : ℕ)),
              (ξ : ℝ) * (r m * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) < dist x y →
                |F x - F y| ≤ (K j.2.val + χ) * dist x y) ∧
            (∀ j : (Σ n : Fin N, P n), (⨍ y in closedBall j.2.val
              (3 * ((r m * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) : ℝ)),
              |K y ^ 2 - K j.2.val ^ 2| ∂μ) < ψ) ∧
            (∀ j k, j ≠ k → ∀ x ∈ closedBall j.2.val (s j),
              ∀ y ∈ closedBall k.2.val (s k), min (s j) (s k) ≤ dist x y) ∧
            μ (G \ ⋃ j, ball j.2.val (s j)) < ENNReal.ofReal ε := by
  let ν := μ.restrict U
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hUfin.lt_top⟩
  have hGU : G ⊆ U := fun z hz => hbuffer z hz (mem_closedBall_self hS.le)
  have hGfin : μ G ≠ ∞ := ne_top_of_le_ne_top hUfin (measure_mono hGU)
  have hball (z : X) (hz : z ∈ G) (a : ℝ) (ha : a ≤ S) :
      ν (closedBall z a) = μ (closedBall z a) := by
    dsimp only [ν]
    rw [Measure.restrict_apply' hU,
      inter_eq_left.mpr ((closedBall_subset_closedBall ha).trans (hbuffer z hz))]
  have hεhalf : 0 < ε / 2 := div_pos hε (by norm_num)
  obtain ⟨N, hN, δ, hδ, hδone, hcover⟩ :=
    exists_uniform_power_cover_parameters ν d hεhalf
  refine ⟨N, hN, δ, hδ, hδone, ?_⟩
  intro ξ χ hξ hχ ψ Rmax hψ hRmax r hr hrzero
  let q (k : Fin N) : ℝ := ((δ / 4) ^ (k : ℕ) : ℝ≥0)
  have hq (k : Fin N) : 0 < q k := by
    exact_mod_cast pow_pos (div_pos hδ (by norm_num)) (k : ℕ)
  obtain ⟨G', hsub, hG', hsmall, m₀, htail⟩ :=
    exists_uniform_discrete_slope_energy_subset_of_locallyFinite μ hF hξ hχ
      hG hGfin K hKm hK hKI hlocal (fun m => (r m : ℝ))
      (fun m => by exact_mod_cast hr m) hrzero q hq hψ (ENNReal.ofReal_pos.mpr hεhalf)
  obtain ⟨m, hm, hmax, hmargin⟩ :=
    ((eventually_ge_atTop m₀).and
      ((hrzero.eventually (gt_mem_nhds hRmax)).and
        (hrzero.eventually (gt_mem_nhds (div_pos hS (by norm_num : (0 : ℝ) < 4)))))).exists
  obtain ⟨P, hP, s, hs, hgap, hmass⟩ := hcover G' (hGb.subset hsub) hG' S
    (fun z hz a b ha hab hb => by
      rw [hball z (hsub hz) b hb.le, hball z (hsub hz) a (hab.trans hb.le)]
      exact hcomp z (hsub hz) a b ha hab hb) (r m) (hr m) (by linarith)
  have hloss : μ (G' \ ⋃ j, ball j.2.val (s j)) < ENNReal.ofReal (ε / 2) := by
    simpa only [ν, Measure.restrict_apply' hU,
      inter_eq_left.mpr (sdiff_subset.trans (hsub.trans hGU))] using hmass
  have htotal : μ (G \ ⋃ j, ball j.2.val (s j)) < ENNReal.ofReal ε := by
    have hsplit : (G \ ⋃ j, ball j.2.val (s j)) ⊆
        (G \ G') ∪ (G' \ ⋃ j, ball j.2.val (s j)) := by
      intro x hx
      by_cases hx' : x ∈ G'
      · exact Or.inr ⟨hx', hx.2⟩
      · exact Or.inl ⟨hx.1, hx'⟩
    have hsum := ENNReal.add_lt_add hsmall hloss
    rw [← ENNReal.ofReal_add hεhalf.le hεhalf.le] at hsum
    have heq : ε / 2 + ε / 2 = ε := by ring
    rw [heq] at hsum
    exact ((measure_mono hsplit).trans (measure_union_le _ _)).trans_lt hsum
  refine ⟨m, hmax, P, fun n => ⟨(hP n).1.trans hsub, (hP n).2⟩, s, ?_, ?_, ?_, hgap, htotal⟩
  · intro j
    refine ⟨(hs j).1, (hs j).2.1, (hs j).2.2.1, (hs j).2.2.2.1, ?_⟩
    have hmax' : ((r m * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) : ℝ) ≤ r m := by
      exact_mod_cast (hs j).2.2.2.1
    have hsmall' : s j ≤ S := by linarith [(hs j).2.2.1]
    have hinside : sphere j.2.val (s j) ⊆ U := sphere_subset_closedBall.trans
      ((closedBall_subset_closedBall hsmall').trans
        (hbuffer j.2.val (hsub ((hP j.1).1 j.2.property))))
    simpa only [ν, Measure.restrict_apply' hU, inter_eq_left.mpr hinside] using (hs j).2.2.2.2
  · intro j
    have hh := (htail j.2.val ((hP j.1).1 j.2.property) m hm j.1).1
    simpa only [q, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat] using hh
  · intro j
    have hh := (htail j.2.val ((hP j.1).1 j.2.property) m hm j.1).2
    simpa only [q, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat] using hh
end MeasureTheory
