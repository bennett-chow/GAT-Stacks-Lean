/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolic
import RicciFlow.Analysis.Parabolic.LocalPositivity.BackwardPotential

/-!
# Positivity of limit conjugate heat densities on a `LocalFlowLimit` (Claim 9.23.2)

Lane L4 of the scout S-HKC: Bamler's Claim 9.23.2 (proof of Lemma 9.23) in qualitative form,
corrected below the window top as V-9 Claim 1 requires. The smooth limit `v ≥ 0` of pulled-back
conjugate heat densities produced by IC-45 (`LocalFlowLimit.exists_density_smooth_limit`) on
`S = ((s + t)/2, t) × domain` solves the conjugate heat equation of the limit flow. By the
strong maximum principle (`BackwardPositivity`), one positive value `v(σ₀, q₀) > 0` makes `v`
positive on `((s + t)/2, σ₀] × U` for every preconnected open `U ∋ q₀` of the domain, and on
`((s + t)/2, min(t, σ₀ + ε)) × K` for every compact `K` in the connected component of `q₀`, with
`ε = ε(K, v) > 0`. The paper's uniform bound on the first vanishing time is not derived (V-9 1b);
the window top `t`, which may be `t_max`, is never reached (V-9 Claim 1).

The positivity input comes from the density lower bound at the base points (Bamler's
`liminf v^i(x_i) ≥ α`, V-9's repair step 1): the limit at the centre is `≥ α`, because the
charts send the centre to the base points. The paper's mass lower bound enters only through the
reduction "positive integral at `σ₀` ⇒ a positive value at `σ₀`".

## Main results

- `LocalFlowLimit.zero_of_density_limit_zero`: a zero at `(σ₀, q₀)` forces `v = 0` on
  `[σ₀, t) × U`.
- `LocalFlowLimit.pos_of_density_limit_pos`: positivity on `((s + t)/2, σ₀] × U`.
- `LocalFlowLimit.exists_pos_of_density_limit_pos`: positivity slightly beyond `σ₀` on compacts
  of `U`.
- `LocalFlowLimit.pos_on_ball_of_density_limit_pos`: the same on a D5 ball `B ∋ q₀` and its
  closure, as sets of `ℝ × Q`.
- `LocalFlowLimit.le_density_limit_center`: `liminf u_{sub k}(σ₀, y_{sub k}) ≥ α` gives
  `v(σ₀, centre) ≥ α` (task 5(a)).
- `exists_pos_of_setLIntegral_ofReal_ne_zero`,
  `LocalFlowLimit.pos_of_density_limit_setLIntegral_ne_zero`: the reduction of task 5(b).
- `LocalFlowLimit.exists_density_smooth_limit_pos`: IC-45's density limit together with the
  positivity: under the hypotheses of `exists_density_smooth_limit` and the base-point lower
  bound at an interior time `σ₀`, the limit is `≥ α` at `(σ₀, centre)`, positive on
  `((s + t)/2, σ₀]` times the connected component of the centre, and positive on
  `((s + t)/2, min(t, σ₀ + ε))` times the closure of a connected relatively compact ball about the
  centre.
-/

open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

open RicciFlow.Analysis.Parabolic.BackwardPositivity

/-- **A positive integral gives a positive value** (the reduction of task 5(b)): if
`∫_A f⁺ dμ ≠ 0` over a measurable set `A`, then `f > 0` somewhere on `A`. -/
theorem exists_pos_of_setLIntegral_ofReal_ne_zero {X : Type*} {mX : MeasurableSpace X}
    {μ : Measure X} {f : X → ℝ} {A : Set X} (hA : MeasurableSet A)
    (h : ∫⁻ x in A, ENNReal.ofReal (f x) ∂μ ≠ 0) : ∃ x ∈ A, 0 < f x := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  exact h (setLIntegral_eq_zero hA fun x hx => ENNReal.ofReal_eq_zero.2 (hcon x hx))

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- **The limit flow is jointly smooth on the open window**, in the bundle form of the strong
maximum principle (from `isSolutionOn_limit` and DG's `MetricFamilySmoothOn.metricCLMSmoothAt`). -/
theorem contMDiffOn_limit_inner (L : LocalFlowLimit g y hst r R) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × L.domain => (⟨p.2, (L.limit p.1).inner p.2⟩ :
        Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo ((s + t) / 2) t ×ˢ univ) := fun _ hp =>
  (L.isSolutionOn_limit.smoothMetric.metricCLMSmoothAt
    (isOpen_Ioo.mem_nhds hp.1)).contMDiffWithinAt

/-- **The scalar curvature of the limit flow is continuous** on `[(s + t)/2, t] × domain` (the
field `scalarCont` of `isSolutionOn_limit`). -/
theorem continuousOn_limit_scalar (L : LocalFlowLimit g y hst r R) :
    ContinuousOn (fun p : ℝ × L.domain => metricScalarAt (L.limit p.1) p.2)
      (Icc ((s + t) / 2) t ×ˢ univ) :=
  L.isSolutionOn_limit.scalarCont

/-- A function smooth on `S = ((s + t)/2, t) × domain ⊆ ℝ × Q`, read on `ℝ × domain`, is smooth
on `((s + t)/2, t) × U` for every `U`. -/
theorem contMDiffOn_comp_domain (L : LocalFlowLimit g y hst r R) {v : ℝ × L.Q → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q))) (U : Set L.domain) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun σ (x : L.domain) => v (σ, x.val)) (Ioo ((s + t) / 2) t ×ˢ U) :=
  hv.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
    fun p hp => ⟨hp.1, p.2.2⟩

variable (L : LocalFlowLimit g y hst r R) {v : ℝ × L.Q → ℝ}

/-- **A zero of a limit conjugate heat density propagates forward** (Bamler, Claim 9.23.2, the
strong maximum principle step). Let `v` be smooth and nonnegative on
`S = ((s + t)/2, t) × domain` and solve the conjugate heat equation of the limit flow there (the
output of `exists_density_smooth_limit`), and let `U` be a preconnected open subset of the
domain. If `v(σ₀, q₀) = 0` with `(σ₀, q₀) ∈ S`, `q₀ ∈ U`, then `v = 0` on `[σ₀, t) × U`. -/
theorem zero_of_density_limit_zero
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvpde : ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {U : Set L.domain} (hU : IsOpen U) (hUc : IsPreconnected U)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {q₀ : L.domain} (hq₀ : q₀ ∈ U)
    (hzero : v (σ₀, q₀.val) = 0) :
    ∀ σ ∈ Ico σ₀ t, ∀ q ∈ U, v (σ, q.val) = 0 :=
  conjugateHeat_zero_on_of_zero L.limit L.contMDiffOn_limit_inner hU hUc
    (L.continuousOn_limit_scalar.mono (prod_mono Ioo_subset_Icc_self (subset_univ U)))
    (fun σ (x : L.domain) => v (σ, x.val)) (L.contMDiffOn_comp_domain hv U)
    (fun σ hσ x _ => hv0 (σ, x.val) ⟨hσ, x.2⟩) (fun σ hσ x _ => hvpde σ hσ x) hσ₀ hq₀ hzero

/-- **Backward positivity of a limit conjugate heat density** (Bamler, Claim 9.23.2, qualitative
form below `σ₀`). Under the hypotheses of `zero_of_density_limit_zero`, if `v(σ₀, q₀) > 0` with
`(σ₀, q₀) ∈ S` and `q₀ ∈ U`, then `v > 0` on `((s + t)/2, σ₀] × U`. -/
theorem pos_of_density_limit_pos
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvpde : ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {U : Set L.domain} (hU : IsOpen U) (hUc : IsPreconnected U)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {q₀ : L.domain} (hq₀ : q₀ ∈ U)
    (hpos : 0 < v (σ₀, q₀.val)) :
    ∀ σ ∈ Ioc ((s + t) / 2) σ₀, ∀ q ∈ U, 0 < v (σ, q.val) :=
  conjugateHeat_pos_on_of_pos L.limit L.contMDiffOn_limit_inner hU hUc
    (L.continuousOn_limit_scalar.mono (prod_mono Ioo_subset_Icc_self (subset_univ U)))
    (fun σ (x : L.domain) => v (σ, x.val)) (L.contMDiffOn_comp_domain hv U)
    (fun σ hσ x _ => hv0 (σ, x.val) ⟨hσ, x.2⟩) (fun σ hσ x _ => hvpde σ hσ x) hσ₀ hq₀ hpos

/-- **Positivity of a limit conjugate heat density slightly beyond the positive time** (the
qualitative replacement for Bamler's `t'' > t(x∞) + c(α) r*²`, V-9 1b). Under the hypotheses of
`zero_of_density_limit_zero`, if `v(σ₀, q₀) > 0` with `(σ₀, q₀) ∈ S` and `q₀ ∈ U`, then for every
compact `K ⊆ U` there is `ε > 0` with `v > 0` on `((s + t)/2, min(t, σ₀ + ε)) × K`. -/
theorem exists_pos_of_density_limit_pos
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvpde : ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {U : Set L.domain} (hU : IsOpen U) (hUc : IsPreconnected U)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {q₀ : L.domain} (hq₀ : q₀ ∈ U)
    (hpos : 0 < v (σ₀, q₀.val)) {K : Set L.domain} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε > 0, ∀ σ ∈ Ioo ((s + t) / 2) t, σ < σ₀ + ε → ∀ q ∈ K, 0 < v (σ, q.val) :=
  conjugateHeat_exists_pos_on_of_pos L.limit L.contMDiffOn_limit_inner hU hUc
    (L.continuousOn_limit_scalar.mono (prod_mono Ioo_subset_Icc_self (subset_univ U)))
    (fun σ (x : L.domain) => v (σ, x.val)) (L.contMDiffOn_comp_domain hv U)
    (fun σ hσ x _ => hv0 (σ, x.val) ⟨hσ, x.2⟩) (fun σ hσ x _ => hvpde σ hσ x) hσ₀ hq₀ hpos hK
    hKU

/-- **Positivity of a limit conjugate heat density on a D5 ball** (task 4, in the sets of
`ℝ × Q` used by `exists_density_smooth_limit`). Under the hypotheses of
`zero_of_density_limit_zero` (without `U`), if `v(σ₀, q₀) > 0` with `(σ₀, q₀) ∈ S` and `q₀` in a
connected relatively compact ball `B` of the domain, then `v > 0` on
`((s + t)/2, σ₀] × B`, and there is `ε > 0` with `v > 0` on
`((s + t)/2, min(t, σ₀ + ε)) × closure(B)`. The connected component of `q₀` in the domain
contains the closure of `B`, and `pos_of_density_limit_pos`, `exists_pos_of_density_limit_pos`
are applied to it. -/
theorem pos_on_ball_of_density_limit_pos
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvpde : ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {p q₀ : L.domain} {ρ : ℝ} (B : L.Ball p ρ)
    (hq₀ : q₀ ∈ B.opens) (hpos : 0 < v (σ₀, q₀.val)) :
    (∀ z ∈ Ioc ((s + t) / 2) σ₀ ×ˢ (Subtype.val '' (B.opens : Set L.domain)), 0 < v z) ∧
      ∃ ε > 0, ∀ z ∈ (Ioo ((s + t) / 2) t ∩ Iio (σ₀ + ε)) ×ˢ
        closure (Subtype.val '' (B.opens : Set L.domain)), 0 < v z := by
  have : LocallyConnectedSpace L.domain := ChartedSpace.locallyConnectedSpace E L.domain
  have hcl : closure (B.opens : Set L.domain) ⊆ connectedComponent q₀ :=
    B.isConnected.closure.isPreconnected.subset_connectedComponent (subset_closure hq₀)
  have hpos' := L.pos_of_density_limit_pos hv hvpde hv0 isOpen_connectedComponent
    isPreconnected_connectedComponent hσ₀ mem_connectedComponent hpos
  obtain ⟨ε, hε, hεpos⟩ := L.exists_pos_of_density_limit_pos hv hvpde hv0
    isOpen_connectedComponent isPreconnected_connectedComponent hσ₀ mem_connectedComponent hpos
    B.isCompact_closure hcl
  refine ⟨?_, ε, hε, ?_⟩
  · rintro ⟨σ, _⟩ ⟨hσ, q, hq, rfl⟩
    exact hpos' σ hσ q (hcl (subset_closure hq))
  · rintro ⟨σ, z⟩ ⟨hσ, hz⟩
    have hzD : z ∈ (L.domain : Set L.Q) := B.closure_image_subset_domain hz
    exact hεpos σ hσ.1 hσ.2 ⟨z, hzD⟩ (closure_subtype.2 hz)

/-- **The limit at the centre is at least the base-point lower bound** (task 5(a); V-9's repair
step 1). If the pulled-back functions converge at `(σ₀, centre)` to `v(σ₀, centre)` along a
sequence `φ → ∞` (for instance the output of `exists_density_smooth_limit`, through
`TendstoLocallyUniformlyOn.tendsto_at`), and `u_{sub k}(σ₀, y_{sub k}) ≥ α'` eventually for every
`α' < α` (Bamler's `liminf v^i(x_i) ≥ α`, read along the subsequence; it follows from the same
statement along all indices `i`), then `v(σ₀, centre) ≥ α`. The charts send the centre to the
base points (`chart_center`). -/
theorem le_density_limit_center (u : ∀ i, ℝ → M i → ℝ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {σ₀ : ℝ} (hv : Tendsto (fun n => L.pullbackFun u (φ n) (σ₀, L.center)) atTop
      (𝓝 (v (σ₀, L.center))))
    {α : ℝ} (hα : ∀ α' < α, ∀ᶠ k in atTop, α' ≤ u (L.sub k) σ₀ (y (L.sub k))) :
    α ≤ v (σ₀, L.center) := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨α', hcα', hα'α⟩ := exists_between hc
  have hev : ∀ᶠ n in atTop, α' ≤ L.pullbackFun u (φ n) (σ₀, L.center) := by
    filter_upwards [hφ.eventually (hα α' hα'α)] with n hn
    simp only [pullbackFun_apply]
    rw [L.chart_center]
    exact hn
  exact hcα'.trans_le (ge_of_tendsto hv hev)

/-- **A positive integral of a limit conjugate heat density at `σ₀` gives backward positivity**
(the reduction of task 5(b); the paper's mass lower bound
`∫_{B(x∞, r*/2)} v'_{t(x∞)} ≥ ½ μ^∞(B(x∞, r*/8)) > 0` would be its input). Under the hypotheses
of `pos_of_density_limit_pos`, if `∫_A v(σ₀, ·)⁺ dμ ≠ 0` for some measure `μ` on the domain (for
instance the volume of `L.limit σ₀`) and a measurable `A ⊆ U`, then `v > 0` on
`((s + t)/2, σ₀] × U`. -/
theorem pos_of_density_limit_setLIntegral_ne_zero
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvpde : ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {U : Set L.domain} (hU : IsOpen U) (hUc : IsPreconnected U)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {mD : MeasurableSpace L.domain}
    (μ : Measure L.domain) {A : Set L.domain} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hint : ∫⁻ q in A, ENNReal.ofReal (v (σ₀, q.val)) ∂μ ≠ 0) :
    ∀ σ ∈ Ioc ((s + t) / 2) σ₀, ∀ q ∈ U, 0 < v (σ, q.val) := by
  obtain ⟨q₀, hq₀, hpos⟩ := exists_pos_of_setLIntegral_ofReal_ne_zero hA hint
  exact L.pos_of_density_limit_pos hv hvpde hv0 hU hUc hσ₀ (hAU hq₀) hpos

/-- **Claim 9.23.2, qualitative form, on a local flow limit.** Under the hypotheses of
`exists_density_smooth_limit` (smooth nonnegative solutions `u i` of the conjugate heat equation
on `((s + t)/2, t) × M i` with slice masses at most `M₀` on the chart images), let
`σ₀ ∈ ((s + t)/2, t)` and `α > 0` with `u_{sub k}(σ₀, y_{sub k}) ≥ α'` eventually for every
`α' < α` (Bamler's `liminf v^i(x_i) ≥ α`). Then there are a strictly increasing `φ` and a smooth
`v ≥ 0` on `S = ((s + t)/2, t) × domain`, the locally uniform limit of the pull-backs along `φ`
and a solution of the conjugate heat equation of the limit flow, such that
- `v(σ₀, centre) ≥ α`;
- `v > 0` on `((s + t)/2, σ₀]` times the connected component of the centre in the domain;
- for every compact `K` in that component there is `ε > 0` with `v > 0` on
  `((s + t)/2, min(t, σ₀ + ε)) × K`; in particular (`K` the closure of a D5 ball about the
  centre) `v > 0` on an open product neighbourhood of `(σ₀, centre)`.
The window top `t` is never reached (V-9 Claim 1) and `ε` is not uniform (V-9 1b). -/
theorem exists_density_smooth_limit_pos [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    (u : ∀ i, ℝ → M i → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ)
    (hu0 : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x, 0 ≤ u (L.sub k) σ x)
    (hmass : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t,
      ∫⁻ x in Subtype.val '' (L.chart k '' (L.domain : Set L.Q)), ENNReal.ofReal (u (L.sub k) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {α : ℝ} (hα0 : 0 < α)
    (hα : ∀ α' < α, ∀ᶠ k in atTop, α' ≤ u (L.sub k) σ₀ (y (L.sub k))) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) ∧
      (∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x : L.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
            metricScalarAt (L.limit σ) x * v (σ, x.val))) σ) ∧
      (∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z) ∧
      α ≤ v (σ₀, L.center) ∧
      (∀ σ ∈ Ioc ((s + t) / 2) σ₀, ∀ q ∈ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain),
        0 < v (σ, q.val)) ∧
      ∀ K : Set L.domain, IsCompact K →
        K ⊆ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain) →
        ∃ ε > 0, ∀ σ ∈ Ioo ((s + t) / 2) t, σ < σ₀ + ε → ∀ q ∈ K, 0 < v (σ, q.val) := by
  have : LocallyConnectedSpace L.domain := ChartedSpace.locallyConnectedSpace E L.domain
  obtain ⟨φ, v, hφ, hvs, hvl, -, -, hvpde, hv0⟩ :=
    L.exists_density_smooth_limit hS hslab hreg u hM₀ hu hPDE hu0 hmass
  have hc : (σ₀, L.center) ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) :=
    mk_mem_prod hσ₀ L.center_mem
  have hαv : α ≤ v (σ₀, L.center) :=
    L.le_density_limit_center u hφ.tendsto_atTop (hvl.tendsto_at hc) hα
  have hpos : 0 < v (σ₀, (⟨L.center, L.center_mem⟩ : L.domain).val) := hα0.trans_le hαv
  refine ⟨φ, v, hφ, hvs, hvl, hvpde, hv0, hαv,
    L.pos_of_density_limit_pos hvs hvpde hv0 isOpen_connectedComponent
      isPreconnected_connectedComponent hσ₀ mem_connectedComponent hpos,
    fun K hK hKU => L.exists_pos_of_density_limit_pos hvs hvpde hv0 isOpen_connectedComponent
      isPreconnected_connectedComponent hσ₀ mem_connectedComponent hpos hK hKU⟩

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
