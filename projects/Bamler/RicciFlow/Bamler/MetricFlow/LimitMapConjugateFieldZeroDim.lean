/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapConjugateField
import RicciFlow.Bamler.MetricFlow.LimitMapDensityAllTimes
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatLift
import RicciFlow.Bamler.MetricFlow.Lemma923ChartAssemblyExamples
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitZeroDim

/-!
# Claim 9.23.8(a) in dimension `0`: the conjugate field of the limit map

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`). Claim numbers
count the claim environments in that proof. Claim 9.23.8(a) (`Cl_chi_chart`) is Definition 9.11(5)
for the limit map `φ_∞` on `M' = D.spaceOpens`, Air's frozen `KernelExtension.ConjugateField`.
Lane S6 (`LimitMapConjugateField`) proves it for chart realizations in nonzero dimension; this
file (lane S7, part (a)) proves it in dimension `0` (Journal Definition 9.11 allows regular charts
of dimension `0`, IC-73), and assembles both into one statement for every dimension.

## Main results

* `KernelExtension.kernel_singleton_eq_one_of_heatField`: in dimension `0`, given `HeatField`
  (Claim 9.23.8(b)), for window times `w₁ < w₂` the conjugate heat kernel `ν_{x;w₁}` of **every**
  `x ∈ X^∞_{w₂}` is the point mass at `φ_{∞,w₁}(p)`, for every `p ∈ M'`.
* `KernelExtension.measure_singleton_eq_one_of_heatField`: every conjugate heat flow of `X^∞` has
  mass `1` at `φ_{∞,s}(p)` at every window time `s` with a later time in its domain.
* `KernelExtension.subsingleton_spaceOpens_of_heatField`: `M'` is a single point.
* `KernelExtension.conjugateField_of_heatField_zero`: `ConjugateField` from `HeatField` in
  dimension `0`, with the constant density `1 / vol(M')`.
* `KernelExtension.conjugateField_of_isChartRealization_zero`: **Claim 9.23.8(a) for chart
  realizations of dimension `0`**, `HeatField` being L6b's `heatField_of_isChartRealization`.
* `KernelExtension.conjugateField_of_isChartRealization_all`: **Claim 9.23.8(a) for chart
  realizations of every dimension**: S6's statement with `[NeZero n]` dropped.

## Proof

Fix window times `w₁ < w₂`, `p ∈ M'` and `z = φ_{∞,w₁}(p)`. In dimension `0` the point `p` is
isolated in `M'`, and `φ_{∞,w₁}` is an open embedding (Claim 9.23.7(b)), so `{z}` is open in
`X^∞_{w₁}`: `B(z, r) = {z}` for some `r > 0`. By the kernel bound of Claim 9.23.5(a) and Markov's
inequality for the first moment, `|ν_{x_t;w₁}{z} - 1| ≤ 2 |Cs| √(t - w₁) / r` for
`x_t = φ_{∞,t}(p)`. The function `t ↦ ν_{x_t;w₁}{z}` is the heat flow `x ↦ ν_{x;w₁}{z}` read
through the slice maps, so by `HeatField` it solves the heat equation of `g'` on the
`0`-dimensional `M'`, whose Laplacian vanishes: it is constant on `(w₁, hi)`, and letting
`t ↓ w₁` it is `1`. The Gaussian regularization law at `T = 0` (Definition 3.1(6)) makes
`x ↦ ν_{x;w₁}{z}` either constant on `X^∞_{w₂}` or valued in `(0, 1)`; the value `1` at
`x_{w₂}` excludes the second case. The rest follows by reproduction.

The stage input `HeatField` is needed by this route: a two-state flow (two points at distance `d`)
whose kernels are the semigroup of a symmetric chain with rate `λ` meets the limit-only inputs used
here (the kernel bound, isolated points, and the Gaussian regularization law at `T = 0` in its
Lipschitz form) when `λ d²` is large enough (numerically `λ d² ≥ 2` suffices for `gaussianProfile`;
slow rates violate the law), but its conjugate heat flows have non-constant point masses. So these
inputs alone do not give constant point masses (an informal check, not formalized); the lead's plan
used them, and `HeatField` (proved by L6b for chart realizations in every dimension) supplies them.

## Labels

`conjugateField_of_isChartRealization_zero` and `conjugateField_of_isChartRealization_all` are
**C** given their hypotheses, as S6: on statement-level grounds only (stated for `X` on the
corrected domain, the window `(lo, hi)` and `M' = D.spaceOpens`, and through `Φ`, which exists on
`MassPos`); `IsChartRealization`, `hb`, `hwk` and `n = 0` are given. The other results are **P**
(`conjugateField_of_heatField_zero` given `HeatField`). The paper's route for Claim 9.23.8(a)
(parabolic estimates after Claim 9.23.4) is replaced in dimension `0` by the route above, a proof
route, not a ground. There is no new K and no named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

section General

variable {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

/-- **Point masses of the limit kernels in dimension `0`** (the core of Claim 9.23.8(a) for
`n = 0`). Given `HeatField` (Claim 9.23.8(b), Definition 9.11(4) for `φ_∞`), for window times
`w₁ < w₂` and `p ∈ M'`, the conjugate heat kernel `ν_{x;w₁}` of every `x ∈ X^∞_{w₂}` has mass `1`
at `φ_{∞,w₁}(p)`. The point `φ_{∞,w₁}(p)` is isolated (`M'` is `0`-dimensional and `φ_{∞,w₁}` an
open embedding); Claim 9.23.5(a) with Markov's inequality, `HeatField` with the vanishing
Laplacian, and the Gaussian regularization law at `T = 0` (Definition 3.1(6)) give the claim. -/
theorem KernelExtension.kernel_singleton_eq_one_of_heatField (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) {w₁ w₂ : ℝ} (h₁ : w₁ ∈ Ioo D.lo D.hi)
    (h₂ : w₂ ∈ Ioo D.lo D.hi) (h : w₁ < w₂) (p : D.spaceOpens)
    (x : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩) :
    (P none).flow.kernel ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h.le x
      {X.map w₁ h₁ ⟨p.1, p.2⟩} = 1 := by
  subst h0
  classical
  set z := X.map w₁ h₁ ⟨p.1, p.2⟩ with hz
  -- `{z}` is open, so it contains a ball about `z`
  have hzopen : IsOpen ({z} : Set ((P none).flow.Slice ⟨w₁, D.times_none h₁⟩)) := by
    have := (X.isOpenEmbedding_map_spaceOpens h₁).isOpenMap {p}
      (isOpen_singleton_of_eq_zero rfl p)
    rwa [image_singleton] at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hzopen z rfl
  set f : (P none).flow.Slice ⟨w₁, D.times_none h₁⟩ → ℝ := ({z} : Set _).indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator (measurableSet_singleton z)
  have hfb : ∀ y, f y ∈ Icc (0 : ℝ) 1 := fun y => by
    by_cases hy : y = z <;> simp [hf, hy]
  have hfn : ∀ y, ‖f y‖ ≤ 1 := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb y).1]
    exact (hfb y).2
  -- Markov's inequality with Claim 9.23.5(a)
  have hmarkov : ∀ t (ht : t ∈ Ioo D.lo D.hi) (hwt : w₁ ≤ t),
      |∫ y, f y ∂(P none).flow.kernel ⟨w₁, D.times_none h₁⟩ ⟨t, D.times_none ht⟩ hwt
          (X.map t ht ⟨p.1, p.2⟩) - 1| ≤ 2 * 1 * (|Cs| * Real.sqrt (t - w₁) / ρ) := by
    intro t ht hwt
    have hW := (X.kernel_le ⟨p.1, p.2⟩ w₁ h₁ t ht hwt).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self Cs) (Real.sqrt_nonneg (t - w₁))))
    have key := abs_integral_sub_le_of_wassersteinOnePrimal_dirac_le (ε := 0) _ z hfm
      (fun y => (Real.norm_eq_abs _).symm.trans_le (hfn y)) hρ (by positivity)
      (fun y hy => by
        have hyz : y = z := hball (by rwa [Metric.mem_ball, dist_comm])
        rw [hyz, sub_self, abs_zero]) hW
    have hfz : f z = 1 := by simp [hf]
    rw [hfz, zero_add] at key
    exact key
  -- the heat flow `x ↦ ν_{x;w₁}{z}` on `(w₁, hi)`
  have hJ : Ioo w₁ D.hi ⊆ Ioo D.lo D.hi := fun t ht => ⟨h₁.1.trans ht.1, ht.2⟩
  have hK : Ico w₁ D.hi ⊆ (P none).times := fun t ht =>
    D.times_none ⟨h₁.1.trans_le ht.1, ht.2⟩
  let u₀ := ((P none).flow.restrict hK).heatFlowOfInitial ⟨w₁, left_mem_Ico.2 h₁.2⟩
    (fun t => t.2.1) f hfm 1 hfn
  let u : ((P none).flow.restrict (hJ.trans D.times_none)).HeatFlow :=
    ⟨fun t => u₀.value ⟨t.1, Ioo_subset_Ico_self t.2⟩,
      fun a b hab x => u₀.integrable ⟨a.1, Ioo_subset_Ico_self a.2⟩
        ⟨b.1, Ioo_subset_Ico_self b.2⟩ hab x,
      fun a b hab x => u₀.reproduction ⟨a.1, Ioo_subset_Ico_self a.2⟩
        ⟨b.1, Ioo_subset_Ico_self b.2⟩ hab x⟩
  have hbound : ∀ t (ht : t ∈ Ioo D.lo D.hi) (hwt : w₁ ≤ t)
      (x : (P none).flow.Slice ⟨t, D.times_none ht⟩),
      ‖∫ y, f y ∂(P none).flow.kernel ⟨w₁, D.times_none h₁⟩ ⟨t, D.times_none ht⟩ hwt x‖ ≤ 1 :=
    fun t ht hwt x => by
      simpa using norm_integral_le_of_norm_le_const (Eventually.of_forall hfn)
        (μ := (P none).flow.kernel ⟨w₁, D.times_none h₁⟩ ⟨t, D.times_none ht⟩ hwt x)
  have hub : ∀ a y, |u.value a y| ≤ 1 := fun a y => by
    rw [← Real.norm_eq_abs]
    exact hbound a.1 (hJ a.2) a.2.1.le y
  set v : ℝ → D.spaceOpens → ℝ := fun t y =>
    if ht : t ∈ Ioo w₁ D.hi then u.value ⟨t, ht⟩ (X.map t (hJ ht) ⟨y.1, y.2⟩) else 0 with hvdef
  have hv : ∀ (t : ℝ) (ht : t ∈ Ioo w₁ D.hi) (y : D.spaceOpens),
      v t y = u.value ⟨t, ht⟩ (X.map t (hJ ht) ⟨y.1, y.2⟩) := fun _ ht _ =>
    dite_eq_left ht
  have hleft : ∀ t ∈ Ioo w₁ D.hi, ∃ s ∈ Ioo w₁ D.hi, s < t := fun t ht =>
    ⟨(w₁ + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩, by linarith [ht.1]⟩
  -- `HeatField` and the vanishing Laplacian: `t ↦ v t p` is constant on `(w₁, hi)`
  have hconst : ∀ c ∈ Ioo w₁ D.hi, ∀ d ∈ Ioo w₁ D.hi, c < d → v d p = v c p := by
    intro c hc d hd hcd
    have hH := hheat (Ioo w₁ D.hi) hJ ordConnected_Ioo hleft u ⟨1, hub⟩ v hv c hc d hd hcd.le
    have hcont : ContinuousOn (fun s => v s p) (Icc c d) :=
      hH.jointCont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => mk_mem_prod hs (mem_univ p)
    obtain ⟨e, -, he⟩ := exists_hasDerivAt_eq_slope (fun s => v s p) (fun _ => 0) hcd hcont
      fun s hs => by
        have hd := hH.equation s hs p
        rw [Examples.laplacianAt_eq_zero_of_fin_zero] at hd
        simpa using hd
    have he' : (v d p - v c p) / (d - c) = 0 := he.symm
    rcases div_eq_zero_iff.1 he' with h' | h'
    · linarith
    · exact absurd h' (sub_ne_zero.2 hcd.ne')
  have hw₂ : w₂ ∈ Ioo w₁ D.hi := ⟨h, h₂.2⟩
  have hconst' : ∀ t ∈ Ioo w₁ D.hi, v t p = v w₂ p := fun t ht => by
    rcases lt_trichotomy t w₂ with htw | rfl | htw
    · exact (hconst t ht w₂ hw₂ htw).symm
    · rfl
    · exact hconst w₂ hw₂ t ht htw
  -- letting `t ↓ w₁`: the constant is `1`
  have hval : ∀ t (ht : t ∈ Ioo w₁ D.hi), v t p = ∫ y, f y ∂(P none).flow.kernel
      ⟨w₁, D.times_none h₁⟩ ⟨t, D.times_none (hJ ht)⟩ ht.1.le (X.map t (hJ ht) ⟨p.1, p.2⟩) :=
    fun t ht => hv t ht p
  have hG : v w₂ p = 1 := by
    have hlim : Tendsto (fun t => 2 * 1 * (|Cs| * Real.sqrt (t - w₁) / ρ)) (𝓝[>] w₁)
        (𝓝 0) := by
      have hc : Continuous fun t => 2 * 1 * (|Cs| * Real.sqrt (t - w₁) / ρ) := by fun_prop
      simpa using (hc.tendsto w₁).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] w₁, |v w₂ p - 1| ≤ 2 * 1 * (|Cs| * Real.sqrt (t - w₁) / ρ) := by
      filter_upwards [Ioo_mem_nhdsGT h₁.2] with t ht
      rw [← hconst' t ht, hval t ht]
      exact hmarkov t (hJ ht) ht.1.le
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hlim hev))
  have hG' : ∫ y, f y ∂(P none).flow.kernel ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h.le
      (X.map w₂ h₂ ⟨p.1, p.2⟩) = 1 := (hval w₂ hw₂).symm.trans hG
  -- the Gaussian regularization law at `T = 0`
  rcases (P none).flow.gaussian_regularization ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h 0 f
    hfm hfb (by norm_num) with ⟨c, hc⟩ | ⟨F, -, hF⟩
  · have hx := (hc x).trans ((hc (X.map w₂ h₂ ⟨p.1, p.2⟩)).symm.trans hG')
    rwa [hf, integral_indicator_one (measurableSet_singleton z), measureReal_def,
      ENNReal.toReal_eq_one_iff] at hx
  · have h1 := (hF (X.map w₂ h₂ ⟨p.1, p.2⟩)).symm.trans hG'
    exact absurd h1 (gaussianProfile_mem_Ioo _).2.ne

/-- **Point masses of conjugate heat flows in dimension `0`** (Claim 9.23.8(a) for `n = 0`, the
mass identity). Given `HeatField`, every conjugate heat flow `μ` of `X^∞` over `J'` has mass `1`
at `φ_{∞,t₁}(p)`, for every `p ∈ M'` and every window time `t₁ ∈ J'` with a later window time
`t₂ ∈ J'`: reproduction `μ_{t₁} = ∫ ν_{x;t₁} dμ_{t₂}(x)` and
`kernel_singleton_eq_one_of_heatField`. -/
theorem KernelExtension.measure_singleton_eq_one_of_heatField (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) {J' : Set ℝ} (hJ : J' ⊆ (P none).times)
    (μ : ((P none).flow.restrict hJ).ConjugateHeatFlow) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J')
    (ht₂ : t₂ ∈ J') (h₁₂ : t₁ < t₂) (hw₁ : t₁ ∈ Ioo D.lo D.hi) (hw₂ : t₂ ∈ Ioo D.lo D.hi)
    (p : D.spaceOpens) :
    (μ.probability ⟨t₁, ht₁⟩).toMeasure {X.map t₁ hw₁ ⟨p.1, p.2⟩} = 1 := by
  have hrep := μ.reproduction ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h₁₂.le
  calc (μ.probability ⟨t₁, ht₁⟩).toMeasure {X.map t₁ hw₁ ⟨p.1, p.2⟩}
      = ∫⁻ x, (P none).flow.kernel ⟨t₁, D.times_none hw₁⟩ ⟨t₂, D.times_none hw₂⟩ h₁₂.le x
          {X.map t₁ hw₁ ⟨p.1, p.2⟩} ∂(μ.probability ⟨t₂, ht₂⟩).toMeasure := by
        rw [hrep]
        exact Measure.bind_apply (measurableSet_singleton _)
          (ProbabilityTheory.Kernel.aemeasurable _)
    _ = ∫⁻ _, 1 ∂(μ.probability ⟨t₂, ht₂⟩).toMeasure :=
        lintegral_congr fun x =>
          X.kernel_singleton_eq_one_of_heatField h0 hheat hw₁ hw₂ h₁₂ p x
    _ = 1 := by simp

/-- **`M'` is a point in dimension `0`** (given `HeatField`): two distinct points `p ≠ q` of `M'`
would give two disjoint singletons `{φ_{∞,w₁}(p)}`, `{φ_{∞,w₁}(q)}` (the slice maps are injective,
Claim 9.23.7(b)), each of mass `1` for one probability measure `ν_{x;w₁}`
(`kernel_singleton_eq_one_of_heatField`). -/
theorem KernelExtension.subsingleton_spaceOpens_of_heatField (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) : Subsingleton D.spaceOpens := by
  obtain ⟨w₁, hw₁, hw₁₂⟩ := exists_between D.lo_lt_hi
  obtain ⟨w₂, h12, hw₂⟩ := exists_between hw₁₂
  have h₁ : w₁ ∈ Ioo D.lo D.hi := ⟨hw₁, hw₁₂⟩
  have h₂ : w₂ ∈ Ioo D.lo D.hi := ⟨hw₁.trans h12, hw₂⟩
  refine ⟨fun p q => ?_⟩
  by_contra hpq
  have hne : X.map w₁ h₁ ⟨p.1, p.2⟩ ≠ X.map w₁ h₁ ⟨q.1, q.2⟩ := fun he =>
    hpq ((X.isOpenEmbedding_map_spaceOpens h₁).injective he)
  set x := X.map w₂ h₂ ⟨p.1, p.2⟩
  have hp := X.kernel_singleton_eq_one_of_heatField h0 hheat h₁ h₂ h12 p x
  have hq := X.kernel_singleton_eq_one_of_heatField h0 hheat h₁ h₂ h12 q x
  have hu := measure_union (disjoint_singleton.2 hne) (measurableSet_singleton _)
    (μ := (P none).flow.kernel ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h12.le x)
  rw [hp, hq] at hu
  have hle := prob_le_one
    (μ := (P none).flow.kernel ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h12.le x)
    (s := {X.map w₁ h₁ ⟨p.1, p.2⟩} ∪ {X.map w₁ h₁ ⟨q.1, q.2⟩})
  rw [hu, one_add_one_eq_two] at hle
  exact absurd hle (by norm_num)

/-- **Claim 9.23.8(a) in dimension `0`, given `HeatField`** (Definition 9.11(5) for `φ_∞` on
`M'`): every conjugate heat flow of `X^∞` over a right-open `J'` in the window pulls back to the
constant density `1 / vol(M')`, a solution of the conjugate heat equation. `M'` is a point
(`subsingleton_spaceOpens_of_heatField`), every pulled-back measure is the point mass
(`measure_singleton_eq_one_of_heatField`), and the metrics `g'_t` on the `0`-dimensional `M'`
all agree (`metric_eq_of_subsingleton`). -/
theorem KernelExtension.conjugateField_of_heatField_zero (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) : X.ConjugateField := by
  have hsub := X.subsingleton_spaceOpens_of_heatField h0 hheat
  subst h0
  intro J' hJ _ hJr μ
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := subsingleton_euclideanSpace_of_eq_zero rfl
  set G := (D.limitMetric D.lo).restrictOpen D.spaceOpens with hGdef
  have hG : ∀ w, (D.limitMetric w).restrictOpen D.spaceOpens = G := fun w =>
    metric_eq_of_subsingleton _ _
  have hfin := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0)
    (M := D.spaceOpens) G
  have hpos := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 0) (M := D.spaceOpens) G
  set κ := (riemannianVolumeMeasure (𝓡 0) D.spaceOpens G univ).toReal with hκ
  have hκ0 : 0 < κ := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _
    ⟨⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩, mem_univ _⟩)
    (Set.subsingleton_of_subsingleton.isCompact.measure_lt_top).ne
  refine ⟨fun _ _ => κ⁻¹, fun _ _ _ => (inv_pos.2 hκ0).le, fun t ht => ?_, fun c _ d _ _ => ?_⟩
  · rw [hG t]
    have hι := (X.isOpenEmbedding_map_spaceOpens (hJ ht)).measurableEmbedding
    ext S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simp
    have hSq : S = {q} := eq_singleton_iff_unique_mem.2 ⟨hq, fun y _ => Subsingleton.elim y q⟩
    subst hSq
    obtain ⟨t', ht', htt'⟩ := hJr t ht
    have h1 : (μ.probability ⟨t, ht⟩).toMeasure {X.map t (hJ ht) ⟨q.1, q.2⟩} = 1 :=
      X.measure_singleton_eq_one_of_heatField rfl hheat (hJ.trans D.times_none) μ ht ht'
        htt' (hJ ht) (hJ ht') q
    refine (hι.comap_apply _ _).trans (((congrArg
      (fun B => (μ.probability ⟨t, ht⟩).toMeasure B) image_singleton).trans h1).trans ?_)
    have hqu : ({q} : Set D.spaceOpens) = univ := eq_univ_of_forall fun y => Subsingleton.elim y q
    beta_reduce
    rw [withDensity_apply _ (measurableSet_singleton q), setLIntegral_const, hqu,
      ← ENNReal.ofReal_toReal (Set.subsingleton_of_subsingleton.isCompact.measure_lt_top
      (μ := riemannianVolumeMeasure (𝓡 0) D.spaceOpens G)).ne, ← hκ,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hκ0.le), inv_mul_cancel₀ hκ0.ne', ENNReal.ofReal_one]
  · rw [show (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) = fun _ => G from funext hG]
    exact Examples.isConjugateHeatOn_const_of_fin_zero G κ⁻¹ c d

end General

/-! ### Chart realizations -/

section Chart

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **Claim 9.23.8(a) for chart realizations of dimension `0`** (Definition 9.11(5) for `φ_∞` on
`M'`; lane S7 (a)). For a chart realization `D` of dimension `0` with the bounds of
Definition 9.20 (`hb`) and the chart windows (`hwk`), every kernel extension `X` of every limit
map of `D` satisfies the frozen `KernelExtension.ConjugateField`: `conjugateField_of_heatField_zero`
with L6b's `heatField_of_isChartRealization` (Claim 9.23.8(b), every dimension). The hypotheses
`h`, `hb`, `hwk` enter only through `HeatField`. -/
theorem KernelExtension.conjugateField_of_isChartRealization_zero (h0 : n = 0) {α : ℝ}
    {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    X.ConjugateField :=
  X.conjugateField_of_heatField_zero h0 (X.heatField_of_isChartRealization h hb hwk)

/-- **Claim 9.23.8(a) for chart realizations of every dimension** (Definition 9.11(5) for `φ_∞`
on `M'`; S6's `conjugateField_of_isChartRealization` with `[NeZero n]` dropped): by cases on
`n`, `conjugateField_of_isChartRealization_zero` for `n = 0` and S6 for `n ≠ 0`. The chart flow
limit `L` is arbitrary, as in S6. -/
theorem KernelExtension.conjugateField_of_isChartRealization_all {α : ℝ}
    {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    X.ConjugateField := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact X.conjugateField_of_isChartRealization_zero h0 h hb hwk
  · have : NeZero n := ⟨hpos.ne'⟩
    exact X.conjugateField_of_isChartRealization h hb hwk

end Chart

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
