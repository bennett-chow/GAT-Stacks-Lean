/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-!
# Proposition 9.17(b) without kept assumptions

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Proposition 9.17
(`Prop_RR_intrinsic`, arXiv 2008.09298v2): statement of (b) TeX l.5164, its proof l.5338–5355.
The corrected (b) of IC-16, `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist` (module
`RegularPartIntrinsic`), takes two hypotheses `hlsc`, `hcpt` in place of the printed ones. Here
both are derived, so (b) holds with no kept assumption, in the ball form of the review R-917
(the printed path form is vacuous when `d_t < d_{g_t}`, R-917 findings 1–2).

## Main results

- **`hc₁`, `hc₂` of `lowerSemicontinuity_of_chart_worldlines`**:
  `RicciFlow.Geometry.eventually_riemannianEDistOf_lt_of_continuousOn` (for a continuous family
  of metrics, `d_{G_s}(a, b) → 0` as `(s, b) → (t, a)`) and its chart instance
  `RegularChart.eventually_riemannianEDistOf_metric_lt`; hence `lowerSemicontinuity_of_worldlines`,
  the derivation of `hlsc` from the printed limit hypothesis along chart worldlines.
- **The margin of R-917 A1**: `exists_pos_regularBall_add_subset`. If `B_{g_t}(x, R)` lies in a
  compact subset of `R_t`, so does `B_{g_t}(x, R + η)` for some `η > 0`. It uses compact chart
  pieces, a Lebesgue number in `(X_t, d_t)`, and the intermediate point property of `d_{g_t}`
  (`exists_regularSliceEDist_lt_lt_of_lt_add`, from that of Riemannian distances,
  `RicciFlow.Geometry.exists_riemannianEDistOf_lt_lt_of_lt_add`).
- **The openness argument (TeX l.5351)**: `exists_mem_nhds_regularBall_subset`. From the ball form
  at time `t` (radius `R`, no margin), balls `B_{g_s}(y, R + ε)` around points `y` near `x` at
  intrinsic times `s < t` lie in compact subsets of `R_s`: the hypothesis `hcpt`. A `d_s`-path is
  transported to time `t` along chart worldlines (`exists_flowBack`,
  `exists_rel_le_mul_eLength_of_path`, module `RegularPartIntrinsicBall`).
- **Proposition 9.17(b), corrected, no K**:
  `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_worldlines`.
- **The limit hypothesis is redundant (R-917 A7)**:
  `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_regularBall`, from the margin and (c).

Worldlines are read in a chart, `s ↦ φ_s(a)`, where they agree with the Def 9.3 worldlines of
`regularPartSpacetime` (review R-917K, A6).
V-9 records no correction to Proposition 9.17. Route: R-917 (A1, A3, A7) and the lane brief.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `eventually_inner_le_one_add_mul_inner_of_continuousOn`
from `eventually_metric_quad_bounds` in `Geometry/Metric/FamilyComparison.lean`. Changes: the other
of the two bounds, on a compact set `K`, for a family continuous on a set `T ⊆ ℝ`.
-/

open Set Filter Topology Bundle Manifold
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RicciFlow.Geometry

section FamilyDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **A continuous family of metrics is uniformly close from above on a compact set** (the upper
companion of `eventually_one_sub_mul_inner_le_inner_of_continuousOn`): if `(s, v) ↦ G_s(v, v)`
is continuous on `T × TM` and `t ∈ T`, then `G_s ≤ (1 + ε) G_t` over a compact `K` for `s ∈ T`
near `t`. Used for the continuity of chart distances in Proposition 9.17(b) (TeX l.5354). -/
theorem eventually_inner_le_one_add_mul_inner_of_continuousOn
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {T : Set ℝ} {t : ℝ} (ht : t ∈ T)
    (hG : ContinuousOn (fun p : ℝ × TangentBundle 𝓘(ℝ, E) M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2) (T ×ˢ univ))
    {K : Set M} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[T] t, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (G s).inner x v v ≤ (1 + ε) * (G t).inner x v v := by
  set S : Set (MetricUnitTangent (G t)) := {u | MetricUnitTangent.base u ∈ K}
  have hS : IsCompact S := metricUnitOn_compact (G t) hK
  have hcont : Continuous (fun p : T × MetricUnitTangent (G t) =>
      (G p.1).inner (MetricUnitTangent.base p.2) (MetricUnitTangent.vec p.2)
        (MetricUnitTangent.vec p.2)) :=
    hG.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p => ⟨p.1.2, mem_univ _⟩
  have hu : ∀ᶠ s : T in 𝓝 ⟨t, ht⟩, ∀ u ∈ S,
      (G (s : ℝ)).inner (MetricUnitTangent.base u) (MetricUnitTangent.vec u)
        (MetricUnitTangent.vec u) < 1 + ε := by
    refine hS.eventually_forall_of_forall_eventually fun u _ => ?_
    apply (hcont.continuousAt (x := (⟨t, ht⟩, u))).eventually_lt_const
    simp only [MetricUnitTangent.unit]
    linarith
  rw [nhdsWithin_eq_map_subtype_coe ht, Filter.eventually_map]
  filter_upwards [hu] with s hs x hx v
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, mul_zero, le_refl]
  set r := Real.sqrt ((G t).inner x v v)
  have hr : 0 < r := Real.sqrt_pos.mpr ((G t).pos x v hv)
  have hrr : r * r = (G t).inner x v v := Real.mul_self_sqrt ((G t).pos x v hv).le
  have hunit : (G t).inner x (r⁻¹ • v) (r⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hrr]
    field_simp
  let u : MetricUnitTangent (G t) := ⟨TotalSpace.mk' E x (r⁻¹ • v), hunit⟩
  have hb := hs u hx
  have heq : (G s).inner x v v = r * r * (G s).inner (MetricUnitTangent.base u)
      (MetricUnitTangent.vec u) (MetricUnitTangent.vec u) := by
    change (G s).inner x v v = r * r * (G s).inner x (r⁻¹ • v) (r⁻¹ • v)
    rw [metric_smul2]
    field_simp
  rw [heq, ← hrr]
  have hmul := mul_le_mul_of_nonneg_left hb.le (mul_nonneg hr.le hr.le)
  nlinarith only [hmul]

/-- **Distances of a continuous family of metrics are continuous at the diagonal**: if
`(s, v) ↦ G_s(v, v)` is continuous on `T × TM` and `t ∈ T`, then `d_{G_s}(a, b) → 0` as
`(s, b) → (t, a)` with `s ∈ T`. Short `G_t`-paths from `a` stay in a compact neighbourhood `W` of
`a`, where `G_s ≤ 2 G_t` for `s` near `t`. This is the continuity of chart distances assumed as
`hc₁`, `hc₂` in `lowerSemicontinuity_of_chart_worldlines` (Proposition 9.17(b), TeX l.5354). -/
theorem eventually_riemannianEDistOf_lt_of_continuousOn
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {T : Set ℝ} {t : ℝ} (ht : t ∈ T)
    (hG : ContinuousOn (fun p : ℝ × TangentBundle 𝓘(ℝ, E) M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2) (T ×ˢ univ)) (a : M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[T] t ×ˢ 𝓝 a, riemannianEDistOf (G q.1) a q.2 < ε := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds a
  obtain ⟨ρ, hρ, hball⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds (G t) a hW
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  set ρ' := min ρ (e / 2)
  have hρ' : 0 < ρ' := lt_min hρ (by positivity)
  have hN : {b | riemannianEDistOf (G t) a b < ENNReal.ofReal ρ'} ∈ 𝓝 a := by
    refine (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist (G t) a)
      continuous_const).mem_nhds ?_
    change riemannianEDistOf (G t) a a < ENNReal.ofReal ρ'
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ'
  filter_upwards [(eventually_inner_le_one_add_mul_inner_of_continuousOn G ht hG hWc
    one_pos).prod_mk hN] with q ⟨hq, hb⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_riemannianPathELength_lt (G t) a q.2 _ hb
  have hstay : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ W := fun u hu => by
    apply hball
    have h' := riemannianEDistOf_le_riemannianPathELength (G t) γ
      (.of_contMDiffOn hγ.contMDiffOn) hu.1.le
    rw [h0] at h'
    change riemannianEDistOf (G t) a (γ u) ≤ ENNReal.ofReal ρ
    exact h'.trans ((riemannianPathELength_mono (G t) γ le_rfl hu.2.le).trans
      (hlen.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  have hlenh := riemannianPathELength_le_of_quad (G q.1) (G t) (Q := 1 + 1) (by norm_num) γ 0 1
    fun u hu v => hq _ (hstay u hu) v
  have hd := riemannianEDistOf_le_riemannianPathELength (G q.1) γ
    (.of_contMDiffOn hγ.contMDiffOn) zero_le_one
  rw [h0, h1] at hd
  have h2 : Real.sqrt (1 + 1) * ρ' < e := by
    have hs : Real.sqrt (1 + 1) < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    nlinarith [min_le_right ρ (e / 2)]
  calc riemannianEDistOf (G q.1) a q.2
      ≤ ENNReal.ofReal (Real.sqrt (1 + 1)) * riemannianPathELength (G t) γ 0 1 := hd.trans hlenh
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + 1)) * ENNReal.ofReal ρ' := by gcongr
    _ = ENNReal.ofReal (Real.sqrt (1 + 1) * ρ') := (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
    _ < e := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff he').2 h2
    _ < ε := heε

end FamilyDistance

section Split

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **Intermediate points for a Riemannian distance**: if `d_g(a, b) < α + β` with `α, β > 0`,
some `w` has `d_g(a, w) < α` and `d_g(w, b) < β` (intermediate value theorem along a `C¹` path
of length `< α + β`). Input of the margin of R-917 A1 for Proposition 9.17(b) (TeX l.5164). -/
theorem exists_riemannianEDistOf_lt_lt_of_lt_add (g : SmoothRiemannianMetric I M) {a b : M}
    {α β : ℝ≥0∞} (hα : 0 < α) (hβ : 0 < β) (h : riemannianEDistOf g a b < α + β) :
    ∃ w, riemannianEDistOf g a w < α ∧ riemannianEDistOf g w b < β := by
  by_cases hab : riemannianEDistOf g a b < α
  · exact ⟨b, hab, by rwa [riemannianEDistOf_self]⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_riemannianPathELength_lt g a b _ h
  have hdist : ∀ u ∈ Icc (0 : ℝ) 1, riemannianEDistOf g a (γ u) +
      riemannianEDistOf g (γ u) b ≤ riemannianPathELength g γ 0 1 := fun u hu => by
    have e1 := riemannianEDistOf_le_riemannianPathELength g γ
      (.of_contMDiffOn hγ.contMDiffOn) hu.1
    have e2 := riemannianEDistOf_le_riemannianPathELength g γ
      (.of_contMDiffOn hγ.contMDiffOn) hu.2
    rw [h0] at e1
    rw [h1] at e2
    rw [← riemannianPathELength_add g γ hu.1 hu.2]
    exact add_le_add e1 e2
  by_cases hℓβ : riemannianPathELength g γ 0 1 < β
  · refine ⟨a, by rwa [riemannianEDistOf_self], ?_⟩
    have h' := hdist 1 (right_mem_Icc.2 zero_le_one)
    rw [h1, riemannianEDistOf_self, add_zero] at h'
    exact h'.trans_lt hℓβ
  push Not at hab hℓβ
  have hβtop : β ≠ ⊤ := ne_top_of_le_ne_top hlen.ne_top hℓβ
  obtain ⟨α', hα'1, hα'2⟩ :=
    exists_between ((ENNReal.sub_lt_iff_lt_right hβtop hℓβ).2 hlen)
  have hc : ContinuousOn (fun u => riemannianEDistOf g a (γ u)) (Icc 0 1) :=
    ((Geometry.Riemannian.continuous_riemannianEDist g a).comp hγ.continuous).continuousOn
  obtain ⟨u, hu, hua⟩ := intermediate_value_Icc zero_le_one hc
    (show α' ∈ Icc (riemannianEDistOf g a (γ 0)) (riemannianEDistOf g a (γ 1)) from
      ⟨by rw [h0, riemannianEDistOf_self]; exact zero_le,
        by rw [h1]; exact (hα'2.trans_le hab).le⟩)
  have hua' : riemannianEDistOf g a (γ u) = α' := hua
  refine ⟨γ u, by rw [hua']; exact hα'2, ?_⟩
  refine (ENNReal.add_lt_add_iff_right hα'2.ne_top).1 ?_
  calc riemannianEDistOf g (γ u) b + α' = riemannianEDistOf g a (γ u) +
        riemannianEDistOf g (γ u) b := by rw [hua', add_comm]
    _ ≤ riemannianPathELength g γ 0 1 := hdist u hu
    _ < α' + β := (ENNReal.sub_lt_iff_lt_right hβtop hℓβ).1 hα'1
    _ = β + α' := add_comm _ _

end Split

end RicciFlow.Geometry

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

section Worldlines

/-- **The continuity of chart distances** (`hc₁`, `hc₂` of
`lowerSemicontinuity_of_chart_worldlines`, review R-917 A3): for a regular chart `φ`, a time
`t ∈ φ.times` and `a ∈ M'`, `d_{g'_s}(a, b) → 0` as `(s, b) → (t, a)` with `s ≤ t` a time of `φ`.
The chart Ricci flow is a continuous family of metrics on every `[c, t] ⊆ φ.times`. Proposition
9.17(b), the step applying the limit hypothesis to `H`-centers (TeX l.5354). -/
theorem RegularChart.eventually_riemannianEDistOf_metric_lt (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ φ.times) (a : φ.Carrier) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[Iic t ∩ φ.times] t ×ˢ 𝓝 a,
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric q.1) a q.2 < ε := by
  obtain ⟨c, hc, hct, hmem⟩ : ∃ c ∈ φ.times, c ≤ t ∧ Icc c t ∈ 𝓝[Iic t ∩ φ.times] t := by
    by_cases h : ∃ c ∈ φ.times, c < t
    · obtain ⟨c, hc, hct⟩ := h
      exact ⟨c, hc, hct.le,
        mem_nhdsWithin.2 ⟨Ioi c, isOpen_Ioi, hct, fun r hr => ⟨hr.1.le, hr.2.1⟩⟩⟩
    · push Not at h
      exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin fun r hr => ⟨h r hr.2, hr.1⟩⟩
  have hcont := ((φ.isRicciFlowOn.locallySmooth c hc t ht hct).metricFamilySmoothOn
    hct).metricQuadratic_continuousOn_carrier
  exact (RicciFlow.Geometry.eventually_riemannianEDistOf_lt_of_continuousOn φ.metric
    (T := Icc c t) ⟨hct, le_rfl⟩ hcont a hε).filter_mono
      (prod_mono (nhdsWithin_le_iff.2 hmem) le_rfl)

/-- **The printed limit hypothesis of Proposition 9.17(b), read along chart worldlines, implies
the corrected hypothesis `hlsc`** (TeX l.5164, applied at l.5354): the statement of
`lowerSemicontinuity_of_chart_worldlines` without its hypotheses `hc₁`, `hc₂`, which are
`RegularChart.eventually_riemannianEDistOf_metric_lt`. Here `x_j = φ_{j,t}(a_j)`, the worldline is
`s ↦ φ_{j,s}(a_j)`, and `hworld` is the `liminf` half of the printed hypothesis. -/
theorem lowerSemicontinuity_of_worldlines {t : I} (φ₁ φ₂ : F.RegularChart)
    (ht₁ : (t : ℝ) ∈ φ₁.openTimes) (ht₂ : (t : ℝ) ∈ φ₂.openTimes) (a₁ : φ₁.Carrier)
    (a₂ : φ₂.Carrier)
    (hworld : ∀ δ : ℝ≥0∞, 0 < δ → ∃ τ < (t : ℝ), ∀ s : I, τ < s → s < t →
      ∀ (hs₁ : (s : ℝ) ∈ φ₁.times) (hs₂ : (s : ℝ) ∈ φ₂.times),
        F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) ≤
          F.regularSliceEDist s (φ₁.slice ⟨s, hs₁⟩ a₁) (φ₂.slice ⟨s, hs₂⟩ a₂) + δ)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ U₁ ∈ 𝓝 (⟨t, φ₁.slice ⟨t, ht₁.1⟩ a₁⟩ : F.SpaceTime),
      ∃ U₂ ∈ 𝓝 (⟨t, φ₂.slice ⟨t, ht₂.1⟩ a₂⟩ : F.SpaceTime), ∀ s : I, s < t →
        ∀ y₁ y₂ : F.Slice s, (⟨s, y₁⟩ : F.SpaceTime) ∈ U₁ → (⟨s, y₂⟩ : F.SpaceTime) ∈ U₂ →
          F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) ≤
            F.regularSliceEDist s y₁ y₂ + δ :=
  lowerSemicontinuity_of_chart_worldlines φ₁ φ₂ ht₁ ht₂ a₁ a₂
    (fun _ hε => φ₁.eventually_riemannianEDistOf_metric_lt ht₁.1 a₁ hε)
    (fun _ hε => φ₂.eventually_riemannianEDistOf_metric_lt ht₂.1 a₂ hε) hworld δ hδ

end Worldlines

section Margin

variable {t : I}

/-- One chart link of a chain splits at an intermediate point (the margin of R-917 A1 for
Proposition 9.17(b), TeX l.5164). -/
private theorem exists_lt_lt_of_regularChartSliceEDist_lt {x z : F.Slice t} {α β : ℝ≥0∞}
    (hα : 0 < α) (hβ : 0 < β) (h : F.regularChartSliceEDist t x z < α + β) :
    ∃ w, F.regularSliceEDist t x w < α ∧ F.regularSliceEDist t w z < β := by
  obtain ⟨φ, h₁⟩ := iInf_lt_iff.1 h
  obtain ⟨ht, h₂⟩ := iInf_lt_iff.1 h₁
  obtain ⟨a, h₃⟩ := iInf_lt_iff.1 h₂
  obtain ⟨b, h₄⟩ := iInf_lt_iff.1 h₃
  obtain ⟨hax, h₅⟩ := iInf_lt_iff.1 h₄
  obtain ⟨hbz, hd⟩ := iInf_lt_iff.1 h₅
  subst hax hbz
  obtain ⟨w, hw₁, hw₂⟩ := RicciFlow.Geometry.exists_riemannianEDistOf_lt_lt_of_lt_add _ hα hβ hd
  exact ⟨φ.slice ⟨t, ht.1⟩ w, (F.regularSliceEDist_le_riemannianEDistOf φ ht a w).trans_lt hw₁,
    (F.regularSliceEDist_le_riemannianEDistOf φ ht w b).trans_lt hw₂⟩

/-- A chain splits at an intermediate point: walk to the first link at which the partial sum
reaches `α` and split that link (the margin of R-917 A1 for Proposition 9.17(b), TeX l.5164). -/
private theorem exists_lt_lt_of_regularChainEDist_lt (l : List (F.Slice t)) :
    ∀ (x z : F.Slice t) (α β : ℝ≥0∞), 0 < α → 0 < β → F.regularChainEDist t x l z < α + β →
      ∃ w, F.regularSliceEDist t x w < α ∧ F.regularSliceEDist t w z < β := by
  induction l with
  | nil => exact fun x z α β hα hβ h => exists_lt_lt_of_regularChartSliceEDist_lt hα hβ h
  | cons y l ih =>
    intro x z α β hα hβ h
    rw [regularChainEDist] at h
    have hcr := ENNReal.add_ne_top.1 (ne_top_of_lt h)
    have hxy := F.regularSliceEDist_le_regularChartSliceEDist x y
    have hyz : F.regularSliceEDist t y z ≤ F.regularChainEDist t y l z := iInf_le _ l
    by_cases hcα : F.regularChartSliceEDist t x y < α
    · have h' : F.regularChainEDist t y l z < α - F.regularChartSliceEDist t x y + β := by
        refine (ENNReal.add_lt_add_iff_left hcr.1).1 ?_
        rwa [← add_assoc, add_tsub_cancel_of_le hcα.le]
      obtain ⟨w, hw₁, hw₂⟩ := ih y z _ β (tsub_pos_of_lt hcα) hβ h'
      refine ⟨w, ?_, hw₂⟩
      calc F.regularSliceEDist t x w
          ≤ F.regularSliceEDist t x y + F.regularSliceEDist t y w :=
            F.regularSliceEDist_triangle _ _ _
        _ < F.regularChartSliceEDist t x y + (α - F.regularChartSliceEDist t x y) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hcr.1 hxy) hxy hw₁
        _ = α := add_tsub_cancel_of_le hcα.le
    · push Not at hcα
      have hrβ : F.regularChainEDist t y l z < β :=
        (ENNReal.add_lt_add_iff_left hcr.1).1 (h.trans_le (add_le_add hcα le_rfl))
      have h' : F.regularChartSliceEDist t x y < α + (β - F.regularChainEDist t y l z) := by
        refine (ENNReal.add_lt_add_iff_right hcr.2).1 ?_
        rwa [add_assoc, tsub_add_cancel_of_le hrβ.le]
      obtain ⟨w, hw₁, hw₂⟩ := exists_lt_lt_of_regularChartSliceEDist_lt hα (tsub_pos_of_lt hrβ) h'
      refine ⟨w, hw₁, ?_⟩
      calc F.regularSliceEDist t w z
          ≤ F.regularSliceEDist t w y + F.regularSliceEDist t y z :=
            F.regularSliceEDist_triangle _ _ _
        _ < (β - F.regularChainEDist t y l z) + F.regularChainEDist t y l z :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hcr.2 hyz) hw₂ hyz
        _ = β := tsub_add_cancel_of_le hrβ.le

/-- **Intermediate points for `d_{g_t}`**: if `d_{g_t}(x, z) < α + β` with `α, β > 0`, some `w`
has `d_{g_t}(x, w) < α` and `d_{g_t}(w, z) < β`. This is the length structure of `d_{g_t}` used
for the margin of R-917 A1 (Proposition 9.17(b), TeX l.5164). -/
theorem exists_regularSliceEDist_lt_lt_of_lt_add {x z : F.Slice t} {α β : ℝ≥0∞} (hα : 0 < α)
    (hβ : 0 < β) (h : F.regularSliceEDist t x z < α + β) :
    ∃ w, F.regularSliceEDist t x w < α ∧ F.regularSliceEDist t w z < β := by
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 h
  exact exists_lt_lt_of_regularChainEDist_lt l x z α β hα hβ hl

/-- **The margin of R-917 A1**: at a left-accumulation time `t`, if `x ∈ R_t` and the ball
`B_{g_t}(x, R)` lies in a compact `K ⊆ R_t`, then for some `η > 0` the ball `B_{g_t}(x, R + η)`
lies in a compact `K' ⊆ R_t`. Every point of `B_{g_t}(x, R + η)` is `d_{g_t}`-close to a point of
`K ∪ {x}` (`exists_regularSliceEDist_lt_lt_of_lt_add`), and `d_t`-balls of a Lebesgue radius
around `K ∪ {x}` lie in finitely many compact chart pieces. Proposition 9.17(b), the ball form of
the hypothesis at the paper's radius `d_t(x₁, x₂)` (TeX l.5164, l.5351). -/
theorem exists_pos_regularBall_add_subset (ht : IsLeftAccumulationTime I t) {x : F.Slice t}
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) {R : ℝ≥0∞} {K : Set (F.Slice t)}
    (hK : IsCompact K) (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart)
    (hball : ∀ z, F.regularSliceEDist t x z < R → z ∈ K) :
    ∃ η : ℝ, 0 < η ∧ ∃ K' : Set (F.Slice t), IsCompact K' ∧
      (∀ z ∈ K', (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ z, F.regularSliceEDist t x z < R + ENNReal.ofReal η → z ∈ K' := by
  classical
  have hK₀R : ∀ z ∈ insert x K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart := by
    rintro z (rfl | hz)
    exacts [hx, hKR z hz]
  have hch : ∀ z : ↥(insert x K), ∃ (φ : F.RegularChart) (hφ : (t : ℝ) ∈ φ.openTimes)
      (p : φ.Carrier), φ.slice ⟨t, hφ.1⟩ p = z := fun z =>
    F.exists_slice_eq_of_mem_regularPart (hK₀R z z.2)
  choose φ htφ p hp using hch
  have hD : ∀ z : ↥(insert x K), ∃ D : Set (φ z).Carrier, IsCompact D ∧ D ∈ 𝓝 (p z) :=
    fun z => by
      have : LocallyCompactSpace (φ z).Carrier :=
        Manifold.locallyCompact_of_finiteDimensional (𝓡 (φ z).dim)
      exact exists_compact_mem_nhds (p z)
  choose D hDc hDn using hD
  set V : ↥(insert x K) → Set (F.Slice t) := fun z =>
    (φ z).slice ⟨t, (htφ z).1⟩ '' interior (D z)
  have hVo : ∀ z, IsOpen (V z) := fun z =>
    (φ z).isOpenMap_slice (htφ z).1 ht _ isOpen_interior
  have hKV : insert x K ⊆ ⋃ z, V z := fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, p ⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hDn _), hp _⟩
  obtain ⟨fs, hfs⟩ := (hK.insert x).elim_finite_subcover V hVo hKV
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (hK.insert x)
    (c := fun z : fs => V z) (fun z => hVo z) fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hfs hy)
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hyz⟩
  refine ⟨δ, hδ, ⋃ z ∈ fs, (φ z).slice ⟨t, (htφ z).1⟩ '' D z,
    fs.isCompact_biUnion fun z _ => (hDc z).image ((φ z).continuous_slice _), ?_, ?_⟩
  · intro y hy
    obtain ⟨z, -, q, -, rfl⟩ := mem_iUnion₂.1 hy
    exact (φ z).slice_mem_regularPart (htφ z) q
  intro y hy
  obtain ⟨w, hw, hwy⟩ : ∃ w ∈ insert x K, edist w y < ENNReal.ofReal δ := by
    rcases eq_or_ne R 0 with hR | hR
    · rw [hR, zero_add] at hy
      exact ⟨x, mem_insert x K, (F.edist_le_regularSliceEDist x y).trans_lt hy⟩
    · obtain ⟨w, hw₁, hw₂⟩ := exists_regularSliceEDist_lt_lt_of_lt_add (pos_iff_ne_zero.2 hR)
        (ENNReal.ofReal_pos.2 hδ) hy
      exact ⟨w, mem_insert_of_mem x (hball w hw₁),
        (F.edist_le_regularSliceEDist w y).trans_lt hw₂⟩
  obtain ⟨z, hz⟩ := hleb w hw
  obtain ⟨q, hq, hqy⟩ : y ∈ V z := hz (by
    rw [Metric.mem_ball, dist_comm]
    exact edist_lt_ofReal.1 hwy)
  exact mem_iUnion₂.2 ⟨z, z.2, q, interior_subset hq, hqy⟩

end Margin

section Openness

/-- **The openness argument of Proposition 9.17(b)** (TeX l.5351): let slice transitions be time
independent (true for `H`-concentrated flows, `IsHConcentrated.transitionsTimeIndependent`), `I` an
interval without least element, `x ∈ R_t`, `R < ∞`, and let the ball `B_{g_t}(x, R)` lie in a
compact `K ⊆ R_t` (the ball form at the one time `t`, with the paper's radius when
`R = d_t(x₁, x₂)`). Then there are a neighbourhood `U ∋ x` in the natural topology and `ε > 0`
such that for every intrinsic time `s < t` and `y ∈ X_s ∩ U` the ball `B_{g_s}(y, R + ε)` lies in
a compact subset of `R_s`; at `R = d_t(x₁, x₂)` this is the hypothesis `hcpt` of
`IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist`. Proof: the margin
(`exists_pos_regularBall_add_subset`); a `d_s`-path of length `< R + ε` from `y` (`X_s` is a
length space, `d_s ≤ d_{g_s}`) is transported to time `t` along chart worldlines
(`exists_flowBack`, `exists_rel_le_mul_eLength_of_path`) without leaving the larger ball. -/
theorem exists_mem_nhds_regularBall_subset (hTI : F.TransitionsTimeIndependent)
    (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {t : I} {x : F.Slice t}
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) {R : ℝ≥0∞} (hR : R ≠ ⊤)
    {K : Set (F.Slice t)} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart)
    (hball : ∀ z, F.regularSliceEDist t x z < R → z ∈ K) :
    ∃ U ∈ 𝓝 (⟨t, x⟩ : F.SpaceTime), ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ s : I, s < t →
      F.IsIntrinsicAt s → ∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∈ U →
        ∃ K' : Set (F.Slice s), IsCompact K' ∧
          (∀ z ∈ K', (⟨s, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
          ∀ z, F.regularSliceEDist s y z < R + ε → z ∈ K' := by
  have hacc : ∀ s : I, IsLeftAccumulationTime I s := fun s =>
    isLeftAccumulationTime_of_ordConnected hI s
      (by obtain ⟨r, hr, hrs⟩ := hIl _ s.2; exact ⟨⟨r, hr⟩, hrs⟩)
  obtain ⟨η, hη, K₁, hK₁c, hK₁R, hball₁⟩ :=
    exists_pos_regularBall_add_subset (hacc t) hx hK hKR hball
  set r := R.toReal
  have hRr : R = ENNReal.ofReal r := (ENNReal.ofReal_toReal hR).symm
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  set L := (r + η / 2) / (r + η / 4)
  have hA : 0 < r + η / 4 := by positivity
  have hL : 1 < L := (one_lt_div hA).2 (by linarith)
  have hLA : L * (r + η / 4) = r + η / 2 := div_mul_cancel₀ _ hA.ne'
  have hsum : ENNReal.ofReal (η / 4) + ENNReal.ofReal (r + 3 * η / 4) = R + ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hRr,
      ← ENNReal.ofReal_add hr0 hη.le]
    congr 1
    ring
  obtain ⟨τ, hτt, Q, hQc, hQR, -, hfb⟩ := exists_flowBack hTI hI hacc hK₁c hK₁R hL
  obtain ⟨φ, htφ, p, rfl⟩ := F.exists_slice_eq_of_mem_regularPart hx
  obtain ⟨l, hl, hlsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (φ.eventually_Icc_subset_openTimes hI t.2 htφ)
  set N := {q | riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q < ENNReal.ofReal (η / 4)}
  set O : Set φ.times := {s | (s : ℝ) ∈ φ.openTimes ∧ max l (τ : ℝ) < s}
  have hN : N ∈ 𝓝 p := by
    refine (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ p)
      continuous_const).mem_nhds ?_
    change riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p p < ENNReal.ofReal (η / 4)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hτt' : (τ : ℝ) < t := hτt
  have hO : O ∈ 𝓝 (⟨t, htφ.1⟩ : φ.times) :=
    (φ.isOpen_preimage_openTimes.inter (isOpen_Ioi.preimage continuous_subtype_val)).mem_nhds
      ⟨htφ, max_lt hl hτt'⟩
  refine ⟨φ.toSpaceTime '' (N ×ˢ O), φ.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds
    (prod_mem_nhds hN hO), ENNReal.ofReal (η / 4), ENNReal.ofReal_pos.2 (by positivity), ?_⟩
  rintro s hst hsint y ⟨⟨q, s'⟩, ⟨hq, hs'O⟩, hqs⟩
  have hs's : (s' : ℝ) = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hqs
  have hs : (s : ℝ) ∈ φ.times := hs's ▸ s'.2
  obtain rfl : s' = ⟨s, hs⟩ := Subtype.ext hs's
  obtain rfl : φ.slice ⟨s, hs⟩ q = y :=
    (φ.eq_slice_of_toSpaceTime_eq (p := (q, ⟨s, hs⟩)) (t := ⟨s, hs⟩) (y := y) hqs).2
  have hIcc : Icc (s : ℝ) t ⊆ φ.openTimes :=
    hlsub ⟨lt_of_le_of_lt (le_max_left _ _) hs'O.2, hst⟩ s.2
  have hτs : (τ : ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs'O.2
  obtain ⟨hQ, S, hSc, hK₁S, hloc⟩ := hfb s hτs hst
  have hQcl : IsClosed {w : F.Slice s | (⟨s, w⟩ : F.SpaceTime) ∈ Q} :=
    (isClosed_of_isCompact_of_subset_regularPart hQc hQR).preimage
      (F.continuous_sliceInclusion s (hacc s))
  refine ⟨S ∩ {w | (⟨s, w⟩ : F.SpaceTime) ∈ Q}, hSc.inter_right hQcl, fun z hz => hQR hz.2,
    fun z hz => ?_⟩
  have hxa : F.regularSliceEDist t (φ.slice ⟨t, htφ.1⟩ p) (φ.slice ⟨t, htφ.1⟩ q) <
      ENNReal.ofReal (η / 4) := (F.regularSliceEDist_le_riemannianEDistOf φ htφ p q).trans_lt hq
  have hyz : edist (φ.slice ⟨s, hs⟩ q) z < ENNReal.ofReal (r + η / 4) := by
    rw [ENNReal.ofReal_add hr0 (by positivity), ← hRr]
    exact (F.edist_le_regularSliceEDist _ _).trans_lt hz
  obtain ⟨γ, hγ⟩ := IsLengthSpace.exists_eLength_lt hsint hyz
  have hρ : ENNReal.ofReal L * γ.eLength < ENNReal.ofReal (r + 3 * η / 4) := by
    calc ENNReal.ofReal L * γ.eLength ≤ ENNReal.ofReal L * ENNReal.ofReal (r + η / 4) := by
          gcongr
      _ = ENNReal.ofReal (r + η / 2) := by rw [← ENNReal.ofReal_mul (by positivity), hLA]
      _ < ENNReal.ofReal (r + 3 * η / 4) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨b, hb, hDb⟩ := RicciFlow.Geometry.exists_rel_le_mul_eLength_of_path
    (F.regularSliceEDist t) F.regularSliceEDist_triangle (F.WorldlineLink s t)
    (A := {a | F.regularSliceEDist t (φ.slice ⟨t, htφ.1⟩ p) a < R + ENNReal.ofReal η})
    hSc (fun a ha w hw => hK₁S a (hball₁ a ha) w hw) hloc
    (a₀ := φ.slice ⟨t, htφ.1⟩ q) (ρ := ENNReal.ofReal (r + 3 * η / 4))
    (fun a ha => (F.regularSliceEDist_triangle _ _ a).trans_lt
      ((ENNReal.add_lt_add hxa ha).trans_eq hsum))
    (F.regularSliceEDist_self (φ.slice_mem_regularPart htφ q))
    (φ.worldlineLink hIcc hs htφ.1 q) γ hρ
  have hbK : b ∈ K₁ := hball₁ b ((F.regularSliceEDist_triangle _ _ b).trans_lt
    ((ENNReal.add_lt_add hxa (hDb.trans_lt hρ)).trans_eq hsum))
  exact ⟨hK₁S b hbK z hb, hQ b hbK z hb⟩

end Openness

section PartB

/-- **Journal Proposition 9.17(b), corrected, with no kept assumption** (TeX l.5164, proof
l.5338–5355). Let `X` be an `H`-concentrated, almost always intrinsic metric flow over a
left-open interval `I`, `t ∈ I`, and `x_j = φ_{j,t}(a_j) ∈ R_t` for regular charts `φ_j`
admissible at `t`. Assume
- (ball form, R-917) the ball `B_{g_t}(x₁, d_t(x₁, x₂))` lies in a compact subset of `R_t`;
- (`hworld`, the printed limit hypothesis along the chart worldlines `s ↦ φ_{j,s}(a_j)`, its
  `liminf` half) for every `δ > 0`, `d_{g_t}(x₁, x₂) ≤ d_{g_s}(x₁(s), x₂(s)) + δ` for `s < t`
  near `t`.

Then `d_{g_t}(x₁, x₂) = d_t(x₁, x₂)`. The paper's proof, with `hlsc` from
`lowerSemicontinuity_of_worldlines` and `hcpt` from the openness argument
`exists_mem_nhds_regularBall_subset`, in `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist`.
**C**: the ball form replaces the printed path form (vacuous when `d_t < d_{g_t}`, R-917). -/
theorem IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_worldlines {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {t : I} (φ₁ φ₂ : F.RegularChart)
    (ht₁ : (t : ℝ) ∈ φ₁.openTimes) (ht₂ : (t : ℝ) ∈ φ₂.openTimes) (a₁ : φ₁.Carrier)
    (a₂ : φ₂.Carrier)
    (hK : ∃ K : Set (F.Slice t), IsCompact K ∧
      (∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ z, F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) z <
        edist (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) → z ∈ K)
    (hworld : ∀ δ : ℝ≥0∞, 0 < δ → ∃ τ < (t : ℝ), ∀ s : I, τ < s → s < t →
      ∀ (hs₁ : (s : ℝ) ∈ φ₁.times) (hs₂ : (s : ℝ) ∈ φ₂.times),
        F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) ≤
          F.regularSliceEDist s (φ₁.slice ⟨s, hs₁⟩ a₁) (φ₂.slice ⟨s, hs₂⟩ a₂) + δ) :
    F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) =
      edist (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) := by
  obtain ⟨K, hKc, hKR, hball⟩ := hK
  exact hai.regularSliceEDist_eq_edist hH hI hIl (φ₁.slice_mem_regularPart ht₁ a₁)
    (lowerSemicontinuity_of_worldlines φ₁ φ₂ ht₁ ht₂ a₁ a₂ hworld)
    (exists_mem_nhds_regularBall_subset hH.transitionsTimeIndependent hI hIl
      (φ₁.slice_mem_regularPart ht₁ a₁) (edist_ne_top _ _) hKc hKR hball)

/-- **The limit hypothesis of Proposition 9.17(b) is redundant under the ball form** (R-917 A7):
for an `H`-concentrated, almost always intrinsic metric flow over a left-open interval, if
`x₁ ∈ R_t` and `B_{g_t}(x₁, d_t(x₁, x₂))` lies in a compact subset of `R_t`, then
`d_{g_t}(x₁, x₂) = d_t(x₁, x₂)` (in particular `x₂ ∈ R_t`). The margin
(`exists_pos_regularBall_add_subset`) gives a relatively compact ball of radius
`d_t(x₁, x₂) + η`, and (c) (`regularBallsAgree_of_isHConcentrated`) applies to it. **C**: the
ball form replaces the printed path form, and the limit hypothesis (TeX l.5164) is dropped. -/
theorem IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_regularBall {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {t : I} {x₁ x₂ : F.Slice t}
    (hx₁ : (⟨t, x₁⟩ : F.SpaceTime) ∈ F.regularPart) {K : Set (F.Slice t)} (hKc : IsCompact K)
    (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart)
    (hball : ∀ z, F.regularSliceEDist t x₁ z < edist x₁ x₂ → z ∈ K) :
    F.regularSliceEDist t x₁ x₂ = edist x₁ x₂ := by
  obtain ⟨η, hη, K', hK'c, hK'R, hball'⟩ := exists_pos_regularBall_add_subset
    (isLeftAccumulationTime_of_ordConnected hI t
      (by obtain ⟨r, hr, hrt⟩ := hIl _ t.2; exact ⟨⟨r, hr⟩, hrt⟩)) hx₁ hKc hKR hball
  have hρ : edist x₁ x₂ + ENNReal.ofReal η = ENNReal.ofReal ((edist x₁ x₂).toReal + η) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le, ENNReal.ofReal_toReal (edist_ne_top _ _)]
  have hlt : edist x₁ x₂ < ENNReal.ofReal ((edist x₁ x₂).toReal + η) :=
    hρ ▸ ENNReal.lt_add_right (edist_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne'
  exact (regularBallsAgree_of_isHConcentrated hH hai hI hIl t x₁ _ (by positivity) hx₁
    ⟨K', hK'c, hK'R, fun z hz => hball' z (hρ ▸ hz)⟩ x₂).2 hlt

end PartB

end Bamler.MetricFlow

end
