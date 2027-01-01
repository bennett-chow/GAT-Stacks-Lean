/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.StationaryMonotonicity
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Monotonicity of the mass ratio of a stationary varifold

Source: Differential Geometry Stacks Project, Geometric Measure Theory, Chapter 10, §1,
`monotonicity#theorem` (with `radial-test#theorem`).

Setting (as in `StationaryMonotonicity.massRatio_sub_eq`). An `m`-dimensional varifold is
modelled by a measure `V` on a parameter space `Ω`, a measurable point map `x : Ω → E` into a
finite-dimensional real inner product space and a plane field `S : Ω → Submodule ℝ E` with
`dim S(ω) = m ≥ 1`. Fix a center `p ∈ E` and a radius `b₀` such that the open ball
`{‖x - p‖ < b₀}` has finite mass. The **mass ratio** is

  `A(t) = V {‖x - p‖ ≤ t} / t^m`  (closed ball, unnormalized: the page divides by `ω_m`).

*Stationary* means here: for every pair of radii `0 < s < b < b₀` whose spheres carry no mass,
the first variation along the radial test field `X_{s,b}(y) = (max(‖y-p‖,s)^{-m} - b^{-m})₊ (y-p)`
vanishes, `∫ div_S DX_{s,b} dV = 0`.

Results.

* (a) `massRatio_le_massRatio`: if the spheres of radii `s < b` carry no mass and the first
  variation along `X_{s,b}` vanishes, then `A(s) ≤ A(b)`. This is the identity
  `A(b) - A(s) = ∫_{s<r<b} |z^⊥|²/r^{m+2} dV - (1/m) δV(X)` with a nonnegative integrand.
* (b) `monotoneOn_massRatio`: `A` is nondecreasing on all of `(0, b₀)`, charged radii included.
  Only countably many spheres carry mass (the level sets of `r = ‖x - p‖` are disjoint and the
  mass is finite), so uncharged radii are dense. The numerator `t ↦ V {r ≤ t}` is
  right-continuous (a decreasing intersection of sets of finite mass), so `A(t)` is the limit of
  `A(t_j)` along uncharged `t_j ↓ t`, and (a) passes to the limit.
* (c) `tendsto_massRatio_sInf`: hence the limit `lim_{t ↓ 0} A(t)` exists and equals the
  infimum of `A` over `(0, b₀)`. This is the (unnormalized) density `Θ(p)` of the page.

The annulus integrability hypothesis is kept because `Submodule ℝ E` carries no measurable
structure here (see `StationaryMonotonicity`).
-/

namespace RicciFlow.MeasureTheory.StationaryRatioMonotone

open _root_.MeasureTheory RicciFlow.MeasureTheory.TangentialDivergence
  RicciFlow.MeasureTheory.StationaryMonotonicity Filter Topology Set

/-- **(a) Monotonicity between two uncharged radii.** With `A(t) = V {‖x - p‖ ≤ t} / t^m`, if
`0 < s < b`, the closed `b`-ball has finite mass, the spheres of radii `s` and `b` carry no mass
and the first variation along the radial test field `X_{s,b}` vanishes (`hstat`), then
`A(s) ≤ A(b)`. Proof: in the identity `massRatio_sub_eq` the first-variation term is `0` by
`hstat`, and the annulus term `∫_{s<r<b} |z^⊥|²/r^{m+2} dV` is nonnegative. -/
theorem massRatio_le_massRatio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (V : Measure Ω) (x : Ω → E) (S : Ω → Submodule ℝ E) (m : ℕ) (p : E) {s b : ℝ}
    (hx : Measurable x) (hdim : ∀ ω, Module.finrank ℝ (S ω) = m) (hm : 0 < m) (hs : 0 < s)
    (hsb : s < b) (hfin : V {ω | ‖x ω - p‖ ≤ b} ≠ ⊤) (hns : V {ω | ‖x ω - p‖ = s} = 0)
    (hnb : V {ω | ‖x ω - p‖ = b} = 0)
    (hint : Integrable (fun ω => if s < ‖x ω - p‖ ∧ ‖x ω - p‖ < b then
      ‖x ω - p - (S ω).starProjection (x ω - p)‖ ^ 2 / ‖x ω - p‖ ^ (m + 2) else 0) V)
    (hstat : ∫ ω, tangentialDivergence (S ω)
        (fderiv ℝ (fun y => max ((max ‖y - p‖ s) ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) 0 • (y - p))
          (x ω) : E →ₗ[ℝ] E) ∂V = 0) :
    V.real {ω | ‖x ω - p‖ ≤ s} / s ^ m ≤ V.real {ω | ‖x ω - p‖ ≤ b} / b ^ m := by
  have h := massRatio_sub_eq V x S m p hx hdim hm hs hsb hfin hns hnb hint
  rw [hstat, mul_zero, sub_zero] at h
  have h0 : 0 ≤ ∫ ω, (if s < ‖x ω - p‖ ∧ ‖x ω - p‖ < b then
      ‖x ω - p - (S ω).starProjection (x ω - p)‖ ^ 2 / ‖x ω - p‖ ^ (m + 2) else 0) ∂V :=
    integral_nonneg fun ω => by split_ifs <;> positivity
  linarith

/-- **(b) The mass ratio is nondecreasing on `(0, b₀)`.** Suppose the open `b₀`-ball has finite
mass (`hfin`) and the varifold is stationary for the radial test fields `X_{s,b}`, `0<s<b<b₀`,
whose spheres carry no mass (`hstat`; `hint` is the annulus integrability). Then
`A(t) = V {‖x - p‖ ≤ t} / t^m` is nondecreasing on `(0, b₀)`, including at charged radii.
Uses: `hfin` makes the charged radii countable and `t ↦ V {‖x - p‖ ≤ t}` right-continuous;
(a) gives `A(s') ≤ A(t')` for uncharged `s' < t'`; letting `s' ↓ s`, then `t' ↓ t`, along
uncharged radii (dense, since only countably many are charged) gives `A(s) ≤ A(t)`. -/
theorem monotoneOn_massRatio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (V : Measure Ω) (x : Ω → E) (S : Ω → Submodule ℝ E) (m : ℕ) (p : E) {b₀ : ℝ}
    (hx : Measurable x) (hdim : ∀ ω, Module.finrank ℝ (S ω) = m) (hm : 0 < m)
    (hfin : V {ω | ‖x ω - p‖ < b₀} ≠ ⊤)
    (hint : ∀ s b : ℝ, 0 < s → s < b → b < b₀ → V {ω | ‖x ω - p‖ = s} = 0 →
      V {ω | ‖x ω - p‖ = b} = 0 →
      Integrable (fun ω => if s < ‖x ω - p‖ ∧ ‖x ω - p‖ < b then
        ‖x ω - p - (S ω).starProjection (x ω - p)‖ ^ 2 / ‖x ω - p‖ ^ (m + 2) else 0) V)
    (hstat : ∀ s b : ℝ, 0 < s → s < b → b < b₀ → V {ω | ‖x ω - p‖ = s} = 0 →
      V {ω | ‖x ω - p‖ = b} = 0 →
      ∫ ω, tangentialDivergence (S ω)
        (fderiv ℝ (fun y => max ((max ‖y - p‖ s) ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) 0 • (y - p))
          (x ω) : E →ₗ[ℝ] E) ∂V = 0) :
    MonotoneOn (fun t : ℝ => V.real {ω | ‖x ω - p‖ ≤ t} / t ^ m) (Ioo 0 b₀) := by
  set A : ℝ → ℝ := fun t => V.real {ω | ‖x ω - p‖ ≤ t} / t ^ m with hA
  have hr : Measurable fun ω => ‖x ω - p‖ := (hx.sub_const p).norm
  -- Charged radii below `b₀` form a countable set `C`.
  set C : Set ℝ := {t | 0 < V.restrict {ω | ‖x ω - p‖ < b₀} {ω | ‖x ω - p‖ = t}} with hCdef
  have : IsFiniteMeasure (V.restrict {ω | ‖x ω - p‖ < b₀}) := isFiniteMeasure_restrict.2 hfin
  have hC : C.Countable := Measure.countable_meas_level_set_pos hr
  have hnull : ∀ t, t < b₀ → t ∉ C → V {ω | ‖x ω - p‖ = t} = 0 := by
    intro t ht htC
    have h0 : V.restrict {ω | ‖x ω - p‖ < b₀} {ω | ‖x ω - p‖ = t} = 0 := by
      simpa [hCdef, pos_iff_ne_zero] using htC
    have hsub : {ω | ‖x ω - p‖ = t} ∩ {ω | ‖x ω - p‖ < b₀} = {ω | ‖x ω - p‖ = t} :=
      inter_eq_left.2 fun ω (hω : ‖x ω - p‖ = t) => (show ‖x ω - p‖ < b₀ by rw [hω]; exact ht)
    rwa [Measure.restrict_apply
        (show MeasurableSet {ω | ‖x ω - p‖ = t} from hr (measurableSet_singleton t)), hsub] at h0
  -- Monotonicity between uncharged radii, from (a).
  have hmon : ∀ s b, 0 < s → s < b → b < b₀ → s ∉ C → b ∉ C → A s ≤ A b := by
    intro s b hs hsb hb hsC hbC
    have hns := hnull s (hsb.trans hb) hsC
    have hnb := hnull b hb hbC
    refine massRatio_le_massRatio V x S m p hx hdim hm hs hsb ?_ hns hnb
      (hint s b hs hsb hb hns hnb) (hstat s b hs hsb hb hns hnb)
    exact ne_top_of_le_ne_top hfin (measure_mono fun ω (hω : _ ≤ b) => hω.trans_lt hb)
  -- Uncharged radii accumulate from the right at every point.
  have hdense : Dense Cᶜ := Set.Countable.dense_compl ℝ hC
  have hfreq : ∀ a c : ℝ, a < c → ∃ᶠ v in 𝓝[>] a, v ∉ C ∧ a < v ∧ v < c := by
    intro a c hac
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨e, he, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    obtain ⟨v, hvC, hv⟩ := hdense.exists_between (lt_min he hac)
    exact ⟨v, hsub ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩, hvC, hv.1,
      hv.2.trans_le (min_le_right _ _)⟩
  -- Right-continuity of the mass ratio below `b₀`.
  have hcont : ∀ t, 0 < t → t < b₀ → Tendsto A (𝓝[>] t) (𝓝 (A t)) := by
    intro t ht htb
    have hlim := tendsto_measure_biInter_gt (μ := V) (s := fun u => {ω | ‖x ω - p‖ ≤ u})
      (a := t) (fun u _ => (hr measurableSet_Iic).nullMeasurableSet)
      (fun i j _ hij ω (hω : _ ≤ i) => hω.trans hij)
      ⟨(t + b₀) / 2, by linarith, ne_top_of_le_ne_top hfin
        (measure_mono fun ω (hω : _ ≤ (t + b₀) / 2) => hω.trans_lt (by linarith))⟩
    have hI : ⋂ u > t, {ω | ‖x ω - p‖ ≤ u} = {ω | ‖x ω - p‖ ≤ t} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h, fun h u hu => h.trans hu.le⟩
    rw [hI] at hlim
    have hne : V {ω | ‖x ω - p‖ ≤ t} ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono fun ω (hω : _ ≤ t) => hω.trans_lt htb)
    have hnum := (ENNReal.tendsto_toReal hne).comp hlim
    have hden : Tendsto (fun u : ℝ => u ^ m) (𝓝[>] t) (𝓝 (t ^ m)) :=
      ((continuous_pow m).tendsto t).mono_left nhdsWithin_le_nhds
    exact hnum.div hden (pow_ne_zero _ ht.ne')
  -- Pass to the limit along uncharged radii, first at `s`, then at `t`.
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 : ∀ u, u ∉ C → t < u → u < b₀ → A s ≤ A u := by
    intro u huC htu hub
    refine isClosed_Iic.mem_of_frequently_of_tendsto ?_ (hcont s hs.1 hs.2)
    exact (hfreq s t hlt).mono fun v hv =>
      hmon v u (hs.1.trans hv.2.1) (hv.2.2.trans htu) hub hv.1 huC
  refine isClosed_Ici.mem_of_frequently_of_tendsto ?_ (hcont t ht.1 ht.2)
  exact (hfreq t b₀ ht.2).mono fun u hu => h1 u hu.1 hu.2.1 hu.2.2

/-- **(c) The density exists.** Under the hypotheses of (b) and `b₀ > 0`, the mass ratio
`A(t) = V {‖x - p‖ ≤ t} / t^m` converges as `t ↓ 0` to its infimum over `(0, b₀)`: a
nondecreasing function bounded below by `0` has a right limit equal to its infimum. This is the
unnormalized density `Θ(p)`; the page's `Θ^m(‖V‖, p)` is this limit divided by `ω_m`. -/
theorem tendsto_massRatio_sInf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (V : Measure Ω) (x : Ω → E) (S : Ω → Submodule ℝ E) (m : ℕ) (p : E) {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hx : Measurable x) (hdim : ∀ ω, Module.finrank ℝ (S ω) = m) (hm : 0 < m)
    (hfin : V {ω | ‖x ω - p‖ < b₀} ≠ ⊤)
    (hint : ∀ s b : ℝ, 0 < s → s < b → b < b₀ → V {ω | ‖x ω - p‖ = s} = 0 →
      V {ω | ‖x ω - p‖ = b} = 0 →
      Integrable (fun ω => if s < ‖x ω - p‖ ∧ ‖x ω - p‖ < b then
        ‖x ω - p - (S ω).starProjection (x ω - p)‖ ^ 2 / ‖x ω - p‖ ^ (m + 2) else 0) V)
    (hstat : ∀ s b : ℝ, 0 < s → s < b → b < b₀ → V {ω | ‖x ω - p‖ = s} = 0 →
      V {ω | ‖x ω - p‖ = b} = 0 →
      ∫ ω, tangentialDivergence (S ω)
        (fderiv ℝ (fun y => max ((max ‖y - p‖ s) ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) 0 • (y - p))
          (x ω) : E →ₗ[ℝ] E) ∂V = 0) :
    Tendsto (fun t : ℝ => V.real {ω | ‖x ω - p‖ ≤ t} / t ^ m) (𝓝[>] 0)
      (𝓝 (sInf ((fun t : ℝ => V.real {ω | ‖x ω - p‖ ≤ t} / t ^ m) '' Ioo 0 b₀))) := by
  refine MonotoneOn.tendsto_nhdsWithin_Ioo_right ⟨b₀ / 2, by positivity, by linarith⟩
    (monotoneOn_massRatio V x S m p hx hdim hm hfin hint hstat) ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg measureReal_nonneg (pow_nonneg ht.1.le _)

end RicciFlow.MeasureTheory.StationaryRatioMonotone
