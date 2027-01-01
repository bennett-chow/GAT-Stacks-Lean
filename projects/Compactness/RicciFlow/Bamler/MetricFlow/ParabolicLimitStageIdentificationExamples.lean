/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitStageIdentification
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingExamples

/-!
# Examples for the SI bridge (Theorem 9.24, Claim 9.24.1 (a), (b) to B8's bundle)

Consumers of `ParabolicLimitStageIdentification` (Bamler, *Compactness theory of the space of
super Ricci flows*, Inventiones 2023, §9.4, Theorem 9.24, Claim 9.24.1, TeX l.6236–6256; scout
S-924D §2).

- **The headline, unfolded.** `exists_stageIdentification`'s statement written out in full and
  proved by `exact`.
- **The conclusion is not the empty bundle.** Under the bridge's hypotheses the bundle's set `Y₀`
  is nonempty: the survival of `x_∞` to `t(x_∞) + T*/2` (from `hU`) has a preimage under
  `χ(T*/2, ·)` by `slice_eq`. So the bundle is not `emptyStageIdentification`, which needs
  `D' ≤ 0`, while the bridge has `0 < D'`.
- **The slice bridge.** Both sides of `mem_openParabolicNbhd_and_time_eq_iff` hold at `v = z`,
  `σ = 0` in every Ricci flow spacetime, in particular in the regular spacetime of the constant
  one-point sequence at its regular point.

Non-vacuity of the bridge's hypotheses jointly is not exercised: they involve a
`ParabolicStage`, and the library has no concrete stage (review R-AIR23 A9, R-B8P item 5;
stages come from `exists_parabolicStage` under its hypotheses). For the same reason Air's examples
for `claim9241_ab` do not instantiate it either (review R-AIR24: non-vacuity in principle).

Labels: examples only. No D, no K.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.StageIdentificationExamples

open RicciFlow.Geometry

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **The SI bridge, unfolded** (Theorem 9.24, Claim 9.24.1 (a), (b), TeX l.6236–6256; scout
S-924D §2): the statement of `exists_stageIdentification` written out, by `exact`. -/
example {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {D' a' Tstar : ℝ} (hD' : 0 < D') (hD'r : D' < r) (ha : a ≤ a') (ha'0 : a' < 0)
    (hT0 : 0 < Tstar) (hTb : Tstar ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) + a')
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + Tstar ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D' (-a') Tstar)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
        D' (-a') Tstar ⊆
      smoothSet (P := fun o => P (o.map (St.sub ∘ θ))) (C.reindex (Option.map (St.sub ∘ θ))) J
        (fun o => hI (o.map (St.sub ∘ θ))) (fun o => hIn (o.map (St.sub ∘ θ)))
        (fun o => hcompat (o.map (St.sub ∘ θ)))) :
    ∃ κ : ℕ → ℕ, ∃ hκ : StrictMono κ,
      Nonempty (StageIdentification C J (St.reindex (θ ∘ κ) (hθ.comp hκ)) xInf hx D' a' Tstar) := by
  exact exists_stageIdentification hS St hconv hx hθ hD' hD'r ha ha'0 hT0 hTb hbot htop hU hR

/-- **The delivered bundle is not empty** (Theorem 9.24, Claim 9.24.1, TeX l.6244–6248): under
the hypotheses of `exists_stageIdentification`, the bundle's `Y₀` contains a preimage of the
survival of `x_∞` to `t(x_∞) + T*/2`, which exists since `P°(x_∞; D', a', T*)` is unscathed and
`t(x_∞) + T*/2` lies between `t(x_∞)` and a time of `I^∞`. -/
example {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {D' a' Tstar : ℝ} (hD' : 0 < D') (hD'r : D' < r) (ha : a ≤ a') (ha'0 : a' < 0)
    (hT0 : 0 < Tstar) (hTb : Tstar ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) + a')
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + Tstar ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D' (-a') Tstar)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
        D' (-a') Tstar ⊆
      smoothSet (P := fun o => P (o.map (St.sub ∘ θ))) (C.reindex (Option.map (St.sub ∘ θ))) J
        (fun o => hI (o.map (St.sub ∘ θ))) (fun o => hIn (o.map (St.sub ∘ θ)))
        (fun o => hcompat (o.map (St.sub ∘ θ)))) :
    ∃ κ : ℕ → ℕ, ∃ hκ : StrictMono κ,
      ∃ X : StageIdentification C J (St.reindex (θ ∘ κ) (hθ.comp hκ)) xInf hx D' a' Tstar,
        X.Y₀.Nonempty := by
  obtain ⟨κ, hκ, ⟨X⟩⟩ :=
    exists_stageIdentification hS St hconv hx hθ hD' hD'r ha ha'0 hT0 hTb hbot htop hU hR
  have ht : (regularSpacetime hI hIn hcompat none).time ⟨xInf, hx⟩ = (xInf.time : ℝ) := rfl
  obtain ⟨s, hs, hTs⟩ := htop
  have hσI : (xInf.time : ℝ) + Tstar / 2 ∈ (P none).times :=
    (hI none).out xInf.time.2 (hS.fullyDefined none hs) ⟨by linarith, by linarith⟩
  have hT : (xInf.time : ℝ) + Tstar / 2 ∈
      (regularSpacetime hI hIn hcompat none).survivalTimes ⟨xInf, hx⟩ :=
    hU.2 ⟨xInf, hx⟩ ((regularSpacetime hI hIn hcompat none).mem_sliceBall_self hD')
      ⟨⟨by rw [ht]; linarith, by rw [ht]; linarith⟩, hσI⟩
  have hsurv := RicciFlowSpacetime.survivesTo_survivalPoint hT
  obtain ⟨y, hy, -⟩ := (X.slice_eq (Tstar / 2) ⟨by linarith, by linarith⟩ _).1
    ⟨_, (regularSpacetime hI hIn hcompat none).mem_sliceBall_self hD', hsurv⟩
  exact ⟨κ, hκ, X, y, hy⟩

/-- **The slice bridge, both sides** (Theorem 9.24, Claim 9.24.1, TeX l.6244–6248): in every Ricci
flow spacetime, at `v = z` and `σ = 0`, `z` lies in `P°(z; ρ, -T⁻, T⁺)` at its own time and is the
survival of a point of `B(z, ρ)` (itself) to `t(z)`. -/
example {I : Set ℝ} {M : Type*} [TopologicalSpace M] (𝓢 : RicciFlowSpacetime I M) (z : M)
    {ρ Tm Tp : ℝ} (hρ : 0 < ρ) (hTm : 0 < Tm) (hTp : 0 < Tp) :
    (z ∈ 𝓢.openParabolicNbhd z ρ Tm Tp ∧ 𝓢.time z = 𝓢.time z + 0) ∧
      ∃ w ∈ 𝓢.sliceBall z ρ, 𝓢.SurvivesTo w (𝓢.time z + 0) z := by
  have h : ∃ w ∈ 𝓢.sliceBall z ρ, 𝓢.SurvivesTo w (𝓢.time z + 0) z :=
    ⟨z, 𝓢.mem_sliceBall_self hρ, by rw [add_zero]; exact 𝓢.survivesTo_self z⟩
  exact ⟨(𝓢.mem_openParabolicNbhd_and_time_eq_iff z z ⟨neg_lt_zero.2 hTm, hTp⟩).2 h, h⟩

open Lemma923Map.Examples RegularClausesExamples MetricFlowPair.FullExtensionExample
  VanishingExamples in
/-- **The slice bridge on concrete data**: in the regular spacetime of the constant one-point
sequence (`pointPair_setting`), at its regular point `x₀`, with `ρ = T⁻ = T⁺ = 1` and `σ = 0`,
the right side holds, and the slice bridge gives the left side. -/
example : x₀ ∈ (regularSpacetime (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
      (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible'
      none).openParabolicNbhd x₀ 1 1 1 :=
  (((regularSpacetime (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
      (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible'
      none).mem_openParabolicNbhd_and_time_eq_iff x₀ x₀ ⟨neg_lt_zero.2 one_pos, one_pos⟩).2
    ⟨x₀, RicciFlowSpacetime.mem_sliceBall_self _ one_pos, by
      rw [add_zero]; exact RicciFlowSpacetime.survivesTo_self _ x₀⟩).1

end Bamler.MetricFlow.SmoothConvergence.StageIdentificationExamples

end
