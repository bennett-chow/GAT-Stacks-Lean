/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofConsumers

/-!
# The unscathed Proposition 9.16(b) in the paper's form

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.3,
Proposition 9.16(b) (`Prop_HK_regular`) and Lemma 9.19(b) (`Lem_HK_regular_weak`). Companion of
`RicciFlow.Bamler.MetricFlow.ChartRealizationProofConsumers`. Its unscathed Proposition 9.16(b),
`RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed`, is stated in chart form:
the `H`-centre hypothesis is placed at the chart point `ψ_{t₁}(p)`. Here that chart point is
identified with the survival point `x(t₁)` of the journal, which gives the journal's form (R-FB9's
advisory A1; the first three results below are ported from R-FB9's consumer, the next two from
R-HY6A's consumer). The paper form of Proposition 9.16(a) is obtained in the same way.

## Main results

- `RegularChart.mem_openTimes_of_isRegularPoint`: a chart time at which a regular chart passes
  through a regular point is a relatively open time of the chart.
- `RegularChart.survivalPoint_eq_toSpaceTime`: if a regular chart passes through the regular point
  `x = ψ(p, t(x))` and `t₁` is a relatively open chart time, then the survival point `x(t₁)` in
  `R` is `ψ(p, t₁)`.
- `RegularChart.exists_isRegularPoint_edist_le_mul_sqrt_of_isUnscathed`: **Proposition 9.16(b) in
  the paper's form.** For an unscathed `P(x; r, -(t₂ - t₁))` with `|Rm| ≤ r⁻²` on it and
  `t₂ - t₁ ≤ c r²`, if `x(t₁)` is an `H`-centre of `y ∈ X_{t₂}`, then `y` is a regular point and
  `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`.
- `RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed`: **Proposition 9.16(b)
  in the paper's form, with the journal's literal conclusion** `y ∈ P(x; r, -(t₂ - t₁))`: under
  the same hypotheses, `y` is a regular point, the point `y` of `R` lies in the parabolic
  neighbourhood `P(x; r, -(t₂ - t₁))` of `R`, and `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`.
- `RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed_of_isHConcentrated`:
  the same over the regular part spacetime `IsHConcentrated.regularPartSpacetime` of an
  `H`-concentrated flow, with no compatibility hypothesis.
- `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isUnscathed`:
  **Proposition 9.16(a) in the paper's form.** For an unscathed `P(x; r, -(t₂ - t₁))` with
  `|Rm| ≤ r⁻²` on it and `t₂ - t₁ ≤ A r²`, `d_{W₁}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C(H, A) √(t₂ - t₁)`.

## The literal `y ∈ P`

The chart form gives `y = ψ_{t₂}(q)` with `d_{g'_{t₂}}(p, q) < r/2`, where `x = ψ_{t₂}(p)`. The
slice distance of `R` is at most the chart distance (`RicciFlowSpacetime.sliceEDist_le`), so `y`
lies in the slice ball `B(x, r)` of `R`, and the slice ball lies in `P(x; r, -(t₂ - t₁))`
(`RicciFlowSpacetime.sliceBall_subset_parabolicNbhd`). This is
`RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed`.

## What is not stated

- A separate paper form of Lemma 9.19(b). The journal's Lemma 9.19 is Proposition 9.16 with `C`
  also allowed to depend on `dim x` (and, for (b), an intrinsicness assumption). The chart forms
  of `ChartRealizationProofConsumers` have constants depending on `H` only, so the paper form of
  Lemma 9.19(b), obtained in the same way from
  `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isUnscathed`, has exactly the type of
  `RegularChart.exists_isRegularPoint_edist_le_mul_sqrt_of_isUnscathed`, which therefore covers it.
  Likewise `RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed` is the paper
  form of Lemma 9.19(b) with its literal conclusion `y ∈ P(x; r, -(t₂ - t₁))`, and
  `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isUnscathed` (constant
  `C(H, A)`) that of Lemma 9.19(a).
-/

open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace Bamler.MetricFlow

open RicciFlow.Geometry

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **A chart time at a regular point is a relatively open chart time.** If the regular chart `ψ`
sends `p` to a regular point, then the chart time `p.2` lies in the relative interior
`ψ.openTimes` of the chart interval in `I`. The regular point lies on a regular chart `φ` whose
interval is a neighbourhood of `p.2` in `I`; the image of `ψ` is open and contains the point, so
the worldline of `φ` through it stays in the image of `ψ` for times near `p.2`, and those times
are times of `ψ`. -/
theorem RegularChart.mem_openTimes_of_isRegularPoint (ψ : F.RegularChart)
    (p : ψ.Carrier × ψ.times) (hreg : F.IsRegularPoint (ψ.toSpaceTime p)) :
    (p.2 : ℝ) ∈ ψ.openTimes := by
  obtain ⟨φ, hφ, q, hq⟩ := hreg
  have hqt : (q.2 : ℝ) = p.2 := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq
  have hc : Continuous fun s : φ.times => φ.toSpaceTime (q.1, s) := by
    have := φ.isOpenEmbedding_toSpaceTime.continuous
    fun_prop
  have hU := ψ.isOpen_range_toSpaceTime.preimage hc
  have hmem : q.2 ∈ (fun s : φ.times => φ.toSpaceTime (q.1, s)) ⁻¹' range ψ.toSpaceTime :=
    ⟨p, hq.symm⟩
  obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.1 hU
  have hsW : (p.2 : ℝ) ∈ W := by
    have h : q.2 ∈ ((↑) : φ.times → ℝ) ⁻¹' W := by rw [hWV]; exact hmem
    rw [← hqt]
    exact h
  have hsub : W ∩ φ.times ⊆ ψ.times := by
    rintro s' ⟨hs'W, hs'φ⟩
    have h : (⟨s', hs'φ⟩ : φ.times) ∈ ((↑) : φ.times → ℝ) ⁻¹' W := hs'W
    rw [hWV] at h
    obtain ⟨⟨a, b⟩, hab⟩ := h
    have hb : (b : ℝ) = s' := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hab
    rw [← hb]
    exact b.2
  exact ⟨p.2.2, mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hsW)) hφ)
    hsub⟩

/-- **The chart point at `t₁` is the survival point `x(t₁)`.** If a regular chart `ψ` passes
through the regular point `x = ψ(p, t(x))` and `t₁` is a relatively open time of `ψ`, then `x`
survives until `t₁` in `R = F.regularPartSpacetime hI hIn hcompat` with `x(t₁) = ψ(p, t₁)`:
`t(x)` is relatively open too (`mem_openTimes_of_isRegularPoint`), so the segment between the two
times lies in the relatively open times, along which the chart worldline of `p` is the survival
worldline (`RicciFlowSpacetime.survivesTo_chart`). -/
theorem RegularChart.survivalPoint_eq_toSpaceTime (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (ψ : F.RegularChart) (p : ψ.Carrier) {t₁ : ℝ} (h₁ : t₁ ∈ ψ.openTimes) (x : F.regularPart)
    (h₂ : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times) (hx : ψ.toSpaceTime (p, ⟨_, h₂⟩) = x) :
    (((F.regularPartSpacetime hI hIn hcompat).survivalPoint x t₁ : F.regularPart) :
      F.SpaceTime) = ψ.toSpaceTime (p, ⟨t₁, h₁.1⟩) := by
  have h₂' : ((x : F.SpaceTime).time : ℝ) ∈ ψ.openTimes :=
    ψ.mem_openTimes_of_isRegularPoint (p, ⟨_, h₂⟩) (by rw [hx]; exact x.2)
  have hseg : uIcc ((x : F.SpaceTime).time : ℝ) t₁ ⊆ ψ.openTimes :=
    ψ.ordConnected_openTimes.uIcc_subset h₂' h₁
  have hs := RicciFlowSpacetime.survivesTo_chart (𝓢 := F.regularPartSpacetime hI hIn hcompat)
    ⟨ψ, rfl⟩ p h₂' h₁ hseg
  have hx' : ψ.toRegularPartChart (p, ⟨_, h₂'⟩) = x := Subtype.ext hx
  rw [hx'] at hs
  rw [hs.survivalPoint_eq]
  rfl

/-- **Proposition 9.16(b) from an unscathed neighbourhood, in the paper's form** (Bamler,
Inventiones 2023, `Prop_HK_regular`, assertion (b); R-FB9 A1). For `H` there are `c, C > 0` with
the following property. Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over
a left-open interval `I` with compatible regular charts, `x` a regular point of time `t₂ = t(x)`,
`t₁ ≤ t₂` a time of `I` and `r > 0`, with `P(x; r, -(t₂ - t₁))` unscathed in
`R = F.regularPartSpacetime hI hIn hcompat`, `|Rm| ≤ r⁻²` on it and `t₂ - t₁ ≤ c r²`. If
`x(t₁)` (that is, any `z ∈ X_{t₁}` with `(t₁, z)` the survival point of `x` at `t₁` in `R`) is an
`H`-centre of `y ∈ X_{t₂}`, then `y` is a regular point and `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`.

This is the chart form `RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed` at
the journal window `T = t₂ - t₁`, with the same constants, read through
`survivalPoint_eq_toSpaceTime` (the chart point `ψ_{t₁}(p)` is `x(t₁)`); `y` is regular because it
is a chart point at the relatively open time `t₂`. The journal's literal "`y ∈ P`" is not part of
this conclusion; it is stated, with the same hypotheses, by
`RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed`, which passes from the
chart image `ψ_{t₂}(B_{g'_{t₂}}(p, r/2))` to `P(x; r, -(t₂ - t₁))` through the comparison of slice
and chart distances `RicciFlowSpacetime.sliceEDist_le` and
`RicciFlowSpacetime.sliceBall_subset_parabolicNbhd`. As the constants depend on `H` only, this is
also the paper form of Lemma 9.19(b) (Proposition 9.16(b) with `C` allowed to depend on
`dim x`). -/
theorem RegularChart.exists_isRegularPoint_edist_le_mul_sqrt_of_isUnscathed (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
        (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart),
        (∀ t ∈ I, ∃ s ∈ I, s < t) → F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
        ∀ (x : F.regularPart) {r : ℝ} (t₁ : I) (h₁₂ : t₁ ≤ (x : F.SpaceTime).time), 0 < r →
        (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r
          ((x : F.SpaceTime).time - t₁) 0 →
        (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
          ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
            ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹ →
        ((x : F.SpaceTime).time : ℝ) - t₁ ≤ c * r ^ 2 →
        ∀ (y : F.Slice (x : F.SpaceTime).time) (z : F.Slice t₁),
          (⟨t₁, z⟩ : F.SpaceTime) =
            (((F.regularPartSpacetime hI hIn hcompat).survivalPoint x t₁ : F.regularPart) :
              F.SpaceTime) →
          F.IsHCenter H t₁ (x : F.SpaceTime).time h₁₂ y z →
          F.IsRegularPoint ⟨(x : F.SpaceTime).time, y⟩ ∧
            edist (x : F.SpaceTime).point y ≤
              ENNReal.ofReal (C * Real.sqrt (((x : F.SpaceTime).time : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed.{u} H
  refine ⟨c, C, hc, hC, ?_⟩
  intro I F hI hIn hcompat hIl hH hai x r t₁ h₁₂ hr hunsc hRm hA y z hz hcen
  obtain ⟨ψ, p, h₁, h₂, hx, hopen, hconc⟩ :=
    hb F hI hIn hcompat hIl hH hai x hr hunsc t₁ h₁₂ (sub_sub_cancel _ _).le hRm hA
  have hsp := RegularChart.survivalPoint_eq_toSpaceTime hI hIn hcompat ψ p hopen x h₂ hx
  have hzp : z = ψ.slice ⟨t₁, h₁⟩ p := eq_of_heq (SpaceTime.mk.inj (hz.trans hsp)).2
  subst hzp
  obtain ⟨⟨q, -, hq⟩, hd⟩ := hconc y hcen
  have hxp : ψ.slice ⟨_, h₂⟩ p = (x : F.SpaceTime).point :=
    (ψ.eq_slice_of_toSpaceTime_eq (t := ⟨_, h₂⟩) (y := (x : F.SpaceTime).point) hx).2
  have h₂' : ((x : F.SpaceTime).time : ℝ) ∈ ψ.openTimes :=
    ψ.mem_openTimes_of_isRegularPoint (p, ⟨_, h₂⟩) (by rw [hx]; exact x.2)
  refine ⟨?_, by rw [← hxp]; exact hd⟩
  have hreg := ψ.isRegularPoint (q, ⟨_, h₂⟩) h₂'.2
  have heq : ψ.toSpaceTime (q, ⟨_, h₂⟩) = ⟨(x : F.SpaceTime).time, y⟩ := by
    subst hq
    rfl
  rw [heq] at hreg
  exact hreg

/-- **Proposition 9.16(b) from an unscathed neighbourhood, in the paper's form, with the literal
conclusion `y ∈ P(x; r, -(t₂ - t₁))`** (Bamler, Inventiones 2023, `Prop_HK_regular`,
assertion (b); R-HY6A F1). For `H` there are `c, C > 0` with the following property. Let `𝒳` be
an `H`-concentrated, almost always intrinsic metric flow over a left-open interval `I` with
compatible regular charts, `x` a regular point of time `t₂ = t(x)`, `t₁ ≤ t₂` a time of `I` and
`r > 0`, with `P(x; r, -(t₂ - t₁))` unscathed in `R = F.regularPartSpacetime hI hIn hcompat`,
`|Rm| ≤ r⁻²` on it and `t₂ - t₁ ≤ c r²`. If `x(t₁)` (any `z ∈ X_{t₁}` with `(t₁, z)` the survival
point of `x` at `t₁` in `R`) is an `H`-centre of `y ∈ X_{t₂}`, then `y` is a regular point, the
point `(t₂, y)` of `R` lies in `P(x; r, -(t₂ - t₁))`, and `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`.

The chart form `RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed` at the
journal window `T = t₂ - t₁` gives `y = ψ_{t₂}(q)` with `d_{g'_{t₂}}(p, q) < r/2`, where
`x = ψ_{t₂}(p)` and `ψ_{t₁}(p) = x(t₁)` (`survivalPoint_eq_toSpaceTime`). The slice distance of
`R` is at most the chart distance (`RicciFlowSpacetime.sliceEDist_le`), so `y` lies in the slice
ball `B(x, r)` of `R`, which lies in `P(x; r, -(t₂ - t₁))`
(`RicciFlowSpacetime.sliceBall_subset_parabolicNbhd`). Ported from R-HY6A's consumer.

As the constants depend on `H` only, this is also the paper form of Lemma 9.19(b), literal
`y ∈ P(x; r, -(t₂ - t₁))` included (the journal's Lemma 9.19(b) is Proposition 9.16(b) with an
extra hypothesis and `C` allowed to depend on `dim x`). -/
theorem RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
        (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart),
        (∀ t ∈ I, ∃ s ∈ I, s < t) → F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
        ∀ (x : F.regularPart) {r : ℝ} (t₁ : I) (h₁₂ : t₁ ≤ (x : F.SpaceTime).time), 0 < r →
        (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r
          ((x : F.SpaceTime).time - t₁) 0 →
        (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
          ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
            ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹ →
        ((x : F.SpaceTime).time : ℝ) - t₁ ≤ c * r ^ 2 →
        ∀ (y : F.Slice (x : F.SpaceTime).time) (z : F.Slice t₁),
          (⟨t₁, z⟩ : F.SpaceTime) =
            (((F.regularPartSpacetime hI hIn hcompat).survivalPoint x t₁ : F.regularPart) :
              F.SpaceTime) →
          F.IsHCenter H t₁ (x : F.SpaceTime).time h₁₂ y z →
          ∃ hy : F.IsRegularPoint ⟨(x : F.SpaceTime).time, y⟩,
            (⟨⟨(x : F.SpaceTime).time, y⟩, hy⟩ : F.regularPart) ∈
              (F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
                ((x : F.SpaceTime).time - t₁) 0 ∧
            edist (x : F.SpaceTime).point y ≤
              ENNReal.ofReal (C * Real.sqrt (((x : F.SpaceTime).time : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed.{u} H
  refine ⟨c, C, hc, hC, ?_⟩
  intro I F hI hIn hcompat hIl hH hai x r t₁ h₁₂ hr hunsc hRm hA y z hz hcen
  obtain ⟨ψ, p, h₁, h₂, hx, hopen, hconc⟩ :=
    hb F hI hIn hcompat hIl hH hai x hr hunsc t₁ h₁₂ (sub_sub_cancel _ _).le hRm hA
  have hsp := RegularChart.survivalPoint_eq_toSpaceTime hI hIn hcompat ψ p hopen x h₂ hx
  obtain rfl : z = ψ.slice ⟨t₁, h₁⟩ p := eq_of_heq (SpaceTime.mk.inj (hz.trans hsp)).2
  obtain ⟨⟨q, hpq, rfl⟩, hd⟩ := hconc y hcen
  have h₂' := ψ.mem_openTimes_of_isRegularPoint (p, ⟨_, h₂⟩) (by rw [hx]; exact x.2)
  have hxp : ψ.slice ⟨_, h₂⟩ p = (x : F.SpaceTime).point :=
    (ψ.eq_slice_of_toSpaceTime_eq (t := ⟨_, h₂⟩) (y := (x : F.SpaceTime).point) hx).2
  have hreg : F.IsRegularPoint (ψ.toSpaceTime (q, ⟨_, h₂⟩)) := ψ.isRegularPoint _ h₂'.2
  refine ⟨hreg, ?_, by rw [← hxp]; exact hd⟩
  have hpq' : DifferentialGeometry.riemannianEDistOf (ψ.metric ((x : F.SpaceTime).time : ℝ)) p q <
      ENNReal.ofReal (r / 2) := hpq
  have hxR : ψ.toRegularPartChart (p, ⟨_, h₂'⟩) = x := Subtype.ext hx
  have hlt := ((F.regularPartSpacetime hI hIn hcompat).sliceEDist_le
    (φ := ψ.toRegularPartChart) ⟨ψ, rfl⟩ p q ⟨_, h₂'⟩ rfl).trans_lt
    (hpq'.trans_le (ENNReal.ofReal_le_ofReal (show r / 2 ≤ r by linarith)))
  rw [hxR] at hlt
  exact (F.regularPartSpacetime hI hIn hcompat).sliceBall_subset_parabolicNbhd
    (sub_nonneg.mpr (Subtype.coe_le_coe.mpr h₁₂)) le_rfl ⟨rfl, hlt⟩

/-- **The literal paper form of Proposition 9.16(b) for `H`-concentrated flows, with no
compatibility hypothesis** (R-HY6A A1). The statement of
`RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed` over the regular part
spacetime `IsHConcentrated.regularPartSpacetime` of an `H`-concentrated flow: `H`-concentration
makes the regular charts compatible
(`RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent` with
`IsHConcentrated.transitionsTimeIndependent`). -/
theorem RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed_of_isHConcentrated
    (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial),
        (∀ t ∈ I, ∃ s ∈ I, s < t) → ∀ hH : F.IsHConcentrated H, F.IsAlmostAlwaysIntrinsic →
        ∀ (x : F.regularPart) {r : ℝ} (t₁ : I) (h₁₂ : t₁ ≤ (x : F.SpaceTime).time), 0 < r →
        (hH.regularPartSpacetime hI hIn).IsUnscathed x r ((x : F.SpaceTime).time - t₁) 0 →
        (hH.regularPartSpacetime hI hIn).RmBoundedOn
          ((hH.regularPartSpacetime hI hIn).parabolicNbhd x r
            ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹ →
        ((x : F.SpaceTime).time : ℝ) - t₁ ≤ c * r ^ 2 →
        ∀ (y : F.Slice (x : F.SpaceTime).time) (z : F.Slice t₁),
          (⟨t₁, z⟩ : F.SpaceTime) =
            (((hH.regularPartSpacetime hI hIn).survivalPoint x t₁ : F.regularPart) :
              F.SpaceTime) →
          F.IsHCenter H t₁ (x : F.SpaceTime).time h₁₂ y z →
          ∃ hy : F.IsRegularPoint ⟨(x : F.SpaceTime).time, y⟩,
            (⟨⟨(x : F.SpaceTime).time, y⟩, hy⟩ : F.regularPart) ∈
              (hH.regularPartSpacetime hI hIn).parabolicNbhd x r
                ((x : F.SpaceTime).time - t₁) 0 ∧
            edist (x : F.SpaceTime).point y ≤
              ENNReal.ofReal (C * Real.sqrt (((x : F.SpaceTime).time : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    RegularChart.exists_mem_parabolicNbhd_edist_le_mul_sqrt_of_isUnscathed.{u} H
  exact ⟨c, C, hc, hC, fun F hI hIn hIl hH hai =>
    hb F hI hIn (RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      hH.transitionsTimeIndependent) hIl hH hai⟩

open MeasureTheory MeasureTheory.ProbabilityMeasure in
/-- **Proposition 9.16(a) from an unscathed neighbourhood, in the paper's form** (Bamler,
Inventiones 2023, `Prop_HK_regular`, assertion (a)). For `H` and `A` there is `C = C(H, A) > 0`
with the following property. Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow
over a left-open interval `I` with compatible regular charts, `x` a regular point of time
`t₂ = t(x)`, `t₁ ≤ t₂` a time of `I` and `r > 0`, with `P(x; r, -(t₂ - t₁))` unscathed in
`R = F.regularPartSpacetime hI hIn hcompat`, `|Rm| ≤ r⁻²` on it and `t₂ - t₁ ≤ A r²`. Then for
`x(t₁)` (any `z ∈ X_{t₁}` with `(t₁, z)` the survival point of `x` at `t₁` in `R`),
`d_{W₁}^{𝒳_{t₁}}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C √(t₂ - t₁)`.

The bridge `exists_kernelSpeedChart_mem_openTimes_of_unscathed` gives a regular chart `ψ` through
`x = ψ_{t₂}(p)`, admissible at `t₁`, with the hypotheses of the chart form at scale `r/2` and
`t₂ - t₁ ≤ 4A (r/2)²`; the chart form
`exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated` at `4A` applies, and
`ψ_{t₁}(p) = x(t₁)` (`survivalPoint_eq_toSpaceTime`). The hypothesis conventions are those of
`exists_isRegularPoint_edist_le_mul_sqrt_of_isUnscathed`. As `C` depends on `H` and `A` only,
this is also the paper form of Lemma 9.19(a). -/
theorem RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isUnscathed
    (H : ℝ≥0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
        (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart),
        (∀ t ∈ I, ∃ s ∈ I, s < t) → F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
        ∀ (x : F.regularPart) {r : ℝ} (t₁ : I) (h₁₂ : t₁ ≤ (x : F.SpaceTime).time), 0 < r →
        (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r
          ((x : F.SpaceTime).time - t₁) 0 →
        (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
          ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
            ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹ →
        ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2 →
        ∀ z : F.Slice t₁,
          (⟨t₁, z⟩ : F.SpaceTime) =
            (((F.regularPartSpacetime hI hIn hcompat).survivalPoint x t₁ : F.regularPart) :
              F.SpaceTime) →
          wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
              (F.kernelProbability t₁ (x : F.SpaceTime).time h₁₂ (x : F.SpaceTime).point) ≤
            ENNReal.ofReal (C * Real.sqrt (((x : F.SpaceTime).time : ℝ) - t₁)) := by
  obtain ⟨C, hC, hW⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u} H
      (4 * A)
  refine ⟨C, hC, ?_⟩
  intro I F hI hIn hcompat hIl hH hai x r t₁ h₁₂ hr hunsc hRm hA z hz
  obtain ⟨ψ, p, h₁, h₂, hx, hopen, hcpt, hcurv, hA'⟩ :=
    RegularChart.exists_kernelSpeedChart_mem_openTimes_of_unscathed F hI hIn hcompat x hr hunsc t₁
      h₁₂ (sub_sub_cancel _ _).le hRm hA
  have hsp := RegularChart.survivalPoint_eq_toSpaceTime hI hIn hcompat ψ p hopen x h₂ hx
  obtain rfl : z = ψ.slice ⟨t₁, h₁⟩ p := eq_of_heq (SpaceTime.mk.inj (hz.trans hsp)).2
  have hxp : ψ.slice ⟨_, h₂⟩ p = (x : F.SpaceTime).point :=
    (ψ.eq_slice_of_toSpaceTime_eq (t := ⟨_, h₂⟩) (y := (x : F.SpaceTime).point) hx).2
  rw [← hxp]
  exact hW F hI hIl hH hai ψ p t₁ _ h₁ h₂ h₁₂ (half_pos hr) hA' hcpt hcurv

end Bamler.MetricFlow

end
