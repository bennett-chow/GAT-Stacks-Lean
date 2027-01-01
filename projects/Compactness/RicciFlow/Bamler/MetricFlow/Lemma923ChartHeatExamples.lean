/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatLift

/-!
# Examples for the heat-flow lifts of Lemma 9.23

Examples for `Lemma923ChartHeatTools`, `Lemma923ChartHeatLimit` and `Lemma923ChartHeatLift`
(Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.23, Claim 9.23.4(d), arXiv v2 `synthflow31-arxiv-2.tex` l.5663–5680, and Claim 9.23.8(b),
l.5918–5923). Lane L6b, checkpoint CP-H3.

* **The gap at TeX l.5665–5668, on the unit interval.** For the datum `f(x) = x` on
  `[0, 1] ⊆ ℝ` (`1`-Lipschitz, `|f| ≤ 1`), the printed infimal extension
  `u*(z) = inf_{x ∈ [0, 1]} (x + |z - x|)` is `z` for every `z ≥ 1`, so it is not bounded above
  (`mcShane_unitInterval_eq`, `not_bddAbove_mcShane_unitInterval`), while the clamped extension
  of `exists_boundedLipschitz_extension` is bounded by `1` and still `1`-Lipschitz and equal to
  `f` on `[0, 1]` (`exists_boundedLipschitz_extension_unitInterval`).
* **Heat flows started at a time on the one-point flow** keep their datum
  (`heatFlowFrom_onePoint_value`), and the Lipschitz conclusion of
  `HeatFlow.exists_lipschitzWith_of_abs_le` is reached for constant flows
  (`exists_lipschitzWith_onePoint_const`).
* **`spaceTimeHeat` vanishes before `t*` and where `t*` is not embedded**
  (`spaceTimeHeat_eq_zero_of_lt`, `spaceTimeHeat_eq_zero_of_notMem`): the lifts are `0` there, as
  used for the finitely many bad indices of `chartFlowHeat`.

## Main results

* `MetricFlow.mcShane_unitInterval_eq`, `MetricFlow.not_bddAbove_mcShane_unitInterval`,
  `MetricFlow.exists_boundedLipschitz_extension_unitInterval`.
* `MetricFlow.heatFlowFrom_onePoint_value`, `MetricFlow.exists_lipschitzWith_onePoint_const`.
* `Lemma923Map.spaceTimeHeat_eq_zero_of_lt`, `Lemma923Map.spaceTimeHeat_eq_zero_of_notMem`.

All examples are **P** (illustrations); there is no new K.
-/

open Set Filter MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

universe u v

namespace Bamler.MetricFlow

/-! ### The printed extension is unbounded; the clamped one is not -/

/-- **The printed infimal extension on the unit interval** (TeX l.5666, `L = 1`, datum
`f(x) = x` on `[0, 1]`): `inf_{x ∈ [0, 1]} (x + |z - x|) = z` for every `z ≥ 1`. -/
theorem mcShane_unitInterval_eq {z : ℝ} (hz : 1 ≤ z) :
    ⨅ x : Icc (0 : ℝ) 1, ((x : ℝ) + 1 * |z - x|) = z := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have h : ∀ x : Icc (0 : ℝ) 1, (x : ℝ) + 1 * |z - x| = z := fun x => by
    rw [abs_of_nonneg (by linarith [x.2.2]), one_mul]
    ring
  simp only [h, ciInf_const]

/-- **The printed infimal extension is not bounded above** (the gap at TeX l.5665–5668): for the
datum `f(x) = x` on `[0, 1]`, the values `u*(z)`, `z ∈ ℝ`, are unbounded above, so the heat
flows started from `u*` need not satisfy the bound `|u_i| ≤ C` of Claim 9.23.4(b). -/
theorem not_bddAbove_mcShane_unitInterval :
    ¬BddAbove (range fun z : ℝ => ⨅ x : Icc (0 : ℝ) 1, ((x : ℝ) + 1 * |z - x|)) := by
  rintro ⟨b, hb⟩
  have h : ⨅ x : Icc (0 : ℝ) 1, ((x : ℝ) + 1 * |(max b 1 + 1) - x|) ≤ b :=
    hb ⟨max b 1 + 1, rfl⟩
  rw [mcShane_unitInterval_eq (by linarith [le_max_right b 1])] at h
  linarith [le_max_left b 1]

/-- **The clamped extension on the unit interval** (`exists_boundedLipschitz_extension` with the
clamp active): `f(x) = x` on `[0, 1]` extends to a `1`-Lipschitz bounded continuous function on
`ℝ` of norm at most `1`. -/
theorem exists_boundedLipschitz_extension_unitInterval :
    ∃ G : ℝ →ᵇ ℝ, LipschitzWith 1 G ∧ ‖G‖ ≤ 1 ∧ ∀ x : Icc (0 : ℝ) 1, G x = x :=
  exists_boundedLipschitz_extension isometry_subtype_coe (LipschitzWith.subtype_val _)
    zero_le_one fun x => abs_le.2 ⟨by linarith [x.2.1], x.2.2⟩

/-! ### The one-point flow -/

/-- **Heat flows started at a time on the one-point flow keep their datum** (`heatFlowFrom` with
the point-mass kernels). -/
theorem heatFlowFrom_onePoint_value {I J : Set ℝ} (s : I) (hJI : J ⊆ I)
    (hsJ : ∀ t (ht : t ∈ J), s ≤ (⟨t, hJI ht⟩ : I)) (f : (onePoint I).Slice s → ℝ)
    (hf : Measurable f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) (t : J)
    (x : (onePoint I).Slice ⟨t, hJI t.2⟩) :
    ((onePoint I).heatFlowFrom s hJI hsJ f hf C hb).value t x = f PUnit.unit := by
  have : IsProbabilityMeasure ((onePoint I).kernel s ⟨t, hJI t.2⟩ (hsJ t t.2) x) :=
    ((onePoint I).markov s ⟨t, hJI t.2⟩ (hsJ t t.2)).isProbabilityMeasure x
  rw [heatFlowFrom_value]
  calc ∫ y, f y ∂(onePoint I).kernel s ⟨t, hJI t.2⟩ (hsJ t t.2) x
      = ∫ _, f PUnit.unit ∂(onePoint I).kernel s ⟨t, hJI t.2⟩ (hsJ t t.2) x :=
        integral_congr_ae (ae_of_all _ fun _ => rfl)
    _ = f PUnit.unit := by simp

/-- **The Lipschitz conclusion for constant flows** (the hypotheses of
`HeatFlow.exists_lipschitzWith_of_abs_le` are met by every constant heat flow). -/
theorem exists_lipschitzWith_onePoint_const {I : Set ℝ} (c : ℝ) (s t : I) (hst : s < t) :
    ∃ K : ℝ≥0, LipschitzWith K ((HeatFlow.const (onePoint I) c).value t) :=
  HeatFlow.exists_lipschitzWith_of_abs_le _ _ s t hst (C := |c|) fun _ => le_rfl

end Bamler.MetricFlow

/-! ### `spaceTimeHeat` before `t*` -/

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **`spaceTimeHeat` vanishes before `t*`.** -/
theorem spaceTimeHeat_eq_zero_of_lt {tStar : ℝ} (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ)
    (o : Option ℕ) (z : (P o).flow.SpaceTime) (hz : (z.time : ℝ) < tStar) :
    spaceTimeHeat C hA G o z = 0 := by
  unfold spaceTimeHeat
  exact dite_eq_right fun h => absurd h.2 (not_le.2 hz)

/-- **`spaceTimeHeat` vanishes on a flow at which `t*` is not embedded.** -/
theorem spaceTimeHeat_eq_zero_of_notMem {tStar : ℝ} (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) {o : Option ℕ} (hc : tStar ∉ C.times o)
    (z : (P o).flow.SpaceTime) : spaceTimeHeat C hA G o z = 0 := by
  unfold spaceTimeHeat
  exact dite_eq_right fun h => hc h.1

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
