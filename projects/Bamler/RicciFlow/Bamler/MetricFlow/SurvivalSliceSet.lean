/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.Bamler.Spacetime.FlowBox
import RicciFlow.Bamler.Spacetime.SliceTopology

/-!
# The slices of a flowed ball in the limit flow

Lane B8a of Theorem 9.24 (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, `Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`), planned by scout
S-924B (§2, B8a; probe l.425–454). Part (b) of Theorem 9.24 (TeX l.6209–6212; proof
l.6274–6287) compares masses of the time-`s` slices `(B(x_∞, D'))(s)` of the ball `B(x_∞, D')`
of `R^∞` flowed along `∂_𝔱`. This file defines that slice as a subset of the metric slice
`X^∞_s` and shows that it is open there, hence measurable, whenever `s` has an earlier time.

The slice `X^∞_s` carries the measurable structure field `Bamler.MetricFlow.measurableSpace`
(Borel by `MetricFlow.borelSpace`); this file does not use the local instance `borelOf`.

## Main results

- `survivalSliceSet`: the slice `(B(x, D'))(s) ⊆ X^∞_s`. Label D.
- `isOpen_survivalSliceSet`, `measurableSet_survivalSliceSet`: it is open, hence measurable, if
  some time of `X^∞` precedes `s`. Label P.
- `measurableSet_survivalSliceSet_of_setting`: the same in the setting of Section 9.4, whose
  intervals are left-open. Label P.

## Deviation from S-924B

The probe states `measurableSet_survivalSliceSet` without `hs : ∃ s' ∈ (P none).times, s' < s`.
At an initial time `s` the space-time points of time `s` are isolated in the natural topology,
so openness in `X^∞_s` does not follow from openness of `R^∞`; the hypothesis `hs` is the
missing input. It holds in the application by `Setting.leftOpen` (the corollary
`measurableSet_survivalSliceSet_of_setting`).
-/

open Set Filter Topology RicciFlow.Geometry
open scoped NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

universe u v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-- **The time-`s` slice of the flowed ball `B(x, D')`** (Theorem 9.24(b), the sets
`(B(x_∞, D'))(t)` of TeX l.6209–6212 and l.6274–6287; scout S-924B's lane B8a, probe statement
verbatim): the points `p` of the metric slice `X^∞_s` with `(s, p)` regular that are reached at
time `s` by the worldline in `R^∞` of a point `y` of the slice ball `B(x, D')` of `R^∞`. V-9's
corrections of part (b) concern its times and integrand, not these sets. Label D. -/
def survivalSliceSet (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (x : (P none).flow.regularPart) (D' : ℝ)
    (s : (P none).times) : Set ((P none).flow.Slice s) :=
  {p | ∃ hz : (⟨s, p⟩ : (P none).flow.SpaceTime) ∈ (P none).flow.regularPart,
    ∃ y ∈ (regularSpacetime hI hIn hcompat none).sliceBall x D',
      (regularSpacetime hI hIn hcompat none).SurvivesTo y s ⟨⟨s, p⟩, hz⟩}

/-- **The flowed slice is open** (Theorem 9.24(b), TeX l.6274–6287; scout S-924B's lane B8a):
`survivalSliceSet` is open in `X^∞_s` if some time of `X^∞` precedes `s`. Route: with
`t = 𝔱(x)`, the points `z` of the slice `R^∞_s` with `z(t) ∈ B(x, D')` form an open set of
`R^∞_s` (survival domains are open and survival maps continuous, `FlowBox.lean`); worldlines are
symmetric, so this set is the flowed slice inside `R^∞`; `R^∞` is open and `p ↦ (s, p)` is
continuous at a left-accumulation time. Label P. -/
theorem isOpen_survivalSliceSet (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (x : (P none).flow.regularPart) (D' : ℝ) (s : (P none).times)
    (hs : ∃ s' ∈ (P none).times, s' < (s : ℝ)) :
    IsOpen (survivalSliceSet hI hIn hcompat x D' s) := by
  set 𝓢 := regularSpacetime hI hIn hcompat none
  set t := 𝓢.time x
  have hacc : IsLeftAccumulationTime (P none).times s := by
    obtain ⟨s', hs', hs's⟩ := hs
    intro ε hε
    exact ⟨max s' (s - ε / 2), (hI none).out hs' s.2 ⟨le_max_left _ _,
      max_le hs's.le (by linarith)⟩, by linarith [le_max_right s' (s - ε / 2)],
      max_lt hs's (by linarith)⟩
  have hsymm : ∀ {a b : (P none).flow.regularPart} {t' : ℝ}, 𝓢.SurvivesTo a t' b →
      𝓢.SurvivesTo b (𝓢.time a) a := by
    intro a b t' h
    have hb : 𝓢.time b = t' := h.time_eq
    obtain ⟨γ, hγ, ha, hb'⟩ := h
    exact ⟨γ, by rw [hb, uIcc_comm]; exact hγ, by rw [hb]; exact hb', ha⟩
  set W : Set (𝓢.slice s) := {z | t ∈ 𝓢.survivalTimes z}
  have hf : ContinuousOn (fun z : 𝓢.slice s => 𝓢.survivalPoint z t) W :=
    (RicciFlowSpacetime.continuousOn_survivalPoint (S := Subtype.val '' W)
      (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by rintro _ ⟨z, hz, rfl⟩; exact hz)).comp
      continuous_subtype_val.continuousOn (mapsTo_image _ _)
  obtain ⟨OB, hOB, hOBe⟩ := isOpen_induced_iff.1 (𝓢.isOpen_sliceBall x D')
  have hmemB : ∀ y, 𝓢.time y = t → (y ∈ OB ↔ y ∈ 𝓢.sliceBall x D') := fun y hy =>
    Set.ext_iff.1 hOBe ⟨y, hy⟩
  obtain ⟨O₁, hO₁, hO₁e⟩ := isOpen_induced_iff.1 (hf.isOpen_inter_preimage
    (RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes (s : ℝ) t) hOB)
  have heq : survivalSliceSet hI hIn hcompat x D' s =
      (fun p : (P none).flow.Slice s => (⟨s, p⟩ : (P none).flow.SpaceTime)) ⁻¹'
        (Subtype.val '' O₁) := by
    ext p
    constructor
    · rintro ⟨hz, y, hyB, hsy⟩
      have hzy := hsymm hsy
      rw [hyB.1] at hzy
      have hmem : (⟨⟨⟨s, p⟩, hz⟩, hsy.time_eq⟩ : 𝓢.slice s) ∈ Subtype.val ⁻¹' O₁ := by
        rw [hO₁e]
        refine ⟨hzy.mem_survivalTimes, ?_⟩
        change 𝓢.survivalPoint _ t ∈ OB
        rw [hzy.survivalPoint_eq]
        exact (hmemB y hyB.1).2 hyB
      exact ⟨_, hmem, rfl⟩
    · rintro ⟨⟨w, hw⟩, hzO, hzp⟩
      change w = ⟨s, p⟩ at hzp
      subst hzp
      have hzs : (⟨⟨s, p⟩, hw⟩ : (P none).flow.regularPart) ∈ 𝓢.slice s := rfl
      have hmem : (⟨⟨⟨s, p⟩, hw⟩, hzs⟩ : 𝓢.slice s) ∈ Subtype.val ⁻¹' O₁ := hzO
      rw [hO₁e] at hmem
      have hsurv := RicciFlowSpacetime.survivesTo_survivalPoint hmem.1
      exact ⟨hw, _, (hmemB _ hsurv.time_eq).1 hmem.2, hsymm hsurv⟩
  rw [heq]
  exact ((P none).flow.isOpen_regularPart.isOpenMap_subtype_val O₁ hO₁).preimage
    ((P none).flow.continuous_sliceInclusion s hacc)

/-- **The flowed slice is measurable** (Theorem 9.24(b), TeX l.6274–6287; scout S-924B's lane
B8a, probe statement plus `hs`): `survivalSliceSet` is a measurable set of `X^∞_s` (for the
structure field `MetricFlow.measurableSpace`) if some time of `X^∞` precedes `s`. Deviation:
the probe omits `hs`; at an initial time `s` the route through openness fails (see the module
docstring). In part (b) this is the measurability of the events `B(t)` behind the indicator
`u = 1_{B(t)}` in V-9's explicit Def 3.1(6) step (`the project notes`, Claim 2, steps 1–5), at
the times `t ↗ t(x_∞) + T*` of V-9's time shift; such `t > t(x_∞)` satisfy `hs`. Label P. -/
theorem measurableSet_survivalSliceSet (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (x : (P none).flow.regularPart) (D' : ℝ) (s : (P none).times)
    (hs : ∃ s' ∈ (P none).times, s' < (s : ℝ)) :
    MeasurableSet (survivalSliceSet hI hIn hcompat x D' s) :=
  (isOpen_survivalSliceSet hI hIn hcompat x D' s hs).measurableSet

/-- **The flowed slice is measurable in the setting of Section 9.4** (Theorem 9.24(b), TeX
l.6274–6287; scout S-924B's lane B8a): `measurableSet_survivalSliceSet` with `hs` supplied by
the left-open intervals of the setting (`Setting.leftOpen`, `Setting.fullyDefined`). The
probe's other binders are unchanged. Label P. -/
theorem measurableSet_survivalSliceSet_of_setting {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
    (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (x : (P none).flow.regularPart) (D' : ℝ) (s : (P none).times) :
    MeasurableSet (survivalSliceSet hI hIn hcompat x D' s) := by
  obtain ⟨s', hs', hs's⟩ := hS.leftOpen none s ((P none).subset s.2)
  exact measurableSet_survivalSliceSet hI hIn hcompat x D' s ⟨s', hS.fullyDefined none hs', hs's⟩

end Bamler.MetricFlow.SmoothConvergence

end
