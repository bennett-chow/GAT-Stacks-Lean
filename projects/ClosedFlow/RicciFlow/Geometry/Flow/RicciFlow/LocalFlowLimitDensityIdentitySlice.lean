/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitDensityIdentity
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolic

/-!
# The density identity on the time slices of a `LocalFlowLimit`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.23,
Claim 9.23.4(a),(c) and Claim 9.23.8(a): on a time slice `σ` of a local smooth flow limit, the
limit `v'` of the pulled-back conjugate heat densities `v_k ∘ φ_k` is the density, against the
limit metric `g'_σ`, of every vague limit of the pulled-back measures
`d(φ_{k,σ}^* μ_{k,σ}) = (v_k ∘ φ_k) d(φ_k^* g_k(σ))`.

The generic identity is `comap_eq_withDensity_of_tendsto_integral`
(`LocalFlowLimitDensityIdentity`). Here it is fed by a `LocalFlowLimit` (the `C⁰` convergence of
the pulled-back metrics on compact subsets of the domain, at every time of the convergence window,
comes from the field `LocalFlowLimit.tendsto`) and by the density limits of IC-45
(`LocalFlowLimit.exists_density_smooth_limit`: a strictly increasing `φ` and `v` with
`L.pullbackFun u (φ n) → v` locally uniformly on `((s + t)/2, t) × domain`).

The stage identity `φ_{k,σ}^* μ_{k,σ} = (v_k ∘ φ_k) d(φ_k^* g_k(σ))` (transport of a density along
the charts) is a hypothesis here.

## Measurable structure of the domain

Riemannian volume measures carry the Borel structure (`borelOf`). On the domain, an open subtype
of the limit manifold, Mathlib's `Subtype.instMeasurableSpace` (the subspace structure of
`borelOf L.Q`) would be found first; it is erased locally, so that measures on the domain, and
pull-backs to it, carry `borelOf L.domain`, the structure of `riemannianVolumeMeasure`. Consumers
stating the hypotheses do the same.

## Main results

- `LocalFlowLimit.metricCPConvergenceOn_pullback`: along any strictly increasing `φ`, the
  pulled-back metrics `L.pullback (φ n) σ` converge to `L.limit σ` in every `C^m` norm on every
  compact subset of the domain, for every `σ` in the convergence window.
- `LocalFlowLimit.tendstoLocallyUniformly_pullbackFun_slice`: IC-45's locally uniform
  convergence restricts to every time slice `σ ∈ ((s + t)/2, t)`.
- `LocalFlowLimit.comap_eq_withDensity_of_density_limit`: **the density identity on a slice.**
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- **The pulled-back metrics converge on compact subsets of the domain, along any subsequence.**
For a strictly increasing `φ` and a time `σ` of the convergence window `[(s + t)/2, t]`, the
metrics `L.pullback (φ n) σ` converge to `L.limit σ` in the `C^m` norm on every compact
`K ⊆ domain` (reference metric `L.metric` restricted to the domain). -/
theorem metricCPConvergenceOn_pullback (L : LocalFlowLimit g y hst r R) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {σ : ℝ} (hσ : σ ∈ Icc ((s + t) / 2) t) {K : Set L.domain}
    (hK : IsCompact K) (m : ℕ) :
    MetricCPConvergenceOn K m (fun n => L.pullback (φ n) σ) (L.limit σ)
      (L.metric.restrictOpen L.domain) := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := L.tendsto K hK m ε hε
  exact ⟨n₀, fun n hn => hn₀ (φ n) (hn.trans (hφ.id_le n)) σ hσ⟩

/-- **Slices of IC-45's density limit.** If the pulled-back functions `L.pullbackFun u (φ n)`
converge locally uniformly to `v` on `((s + t)/2, t) × domain`, then for every
`σ ∈ ((s + t)/2, t)` the slices `x ↦ L.pullbackFun u (φ n) (σ, x)` converge locally uniformly on
the domain to `x ↦ v (σ, x)`. -/
theorem tendstoLocallyUniformly_pullbackFun_slice (L : LocalFlowLimit g y hst r R)
    (u : ∀ i, ℝ → M i → ℝ) {φ : ℕ → ℕ} {v : ℝ × L.Q → ℝ}
    (hvl : TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    {σ : ℝ} (hσ : σ ∈ Ioo ((s + t) / 2) t) :
    TendstoLocallyUniformly (fun n (x : L.domain) => L.pullbackFun u (φ n) (σ, x.val))
      (fun x => v (σ, x.val)) atTop :=
  tendstoLocallyUniformlyOn_univ.mp (hvl.comp (fun x : L.domain => (σ, x.val))
    (fun x _ => ⟨hσ, x.2⟩) (continuous_const.prodMk continuous_subtype_val).continuousOn)

/-- **The density identity on a time slice of a local flow limit** (Bamler, Claims 9.23.4(a),(c)
and 9.23.8(a)). Let `L` be a local flow limit, `u i` smooth on `((s + t)/2, t) × M i` (as in
IC-45), `φ` strictly increasing and `v` the locally uniform limit of `L.pullbackFun u (φ n)` on
`((s + t)/2, t) × domain` (IC-45's output), and `σ ∈ ((s + t)/2, t)`. Stage `n`: a measure `ν n`
on a measurable space `X n` whose pull-back by a map `ι n : domain → X n` is
`u_{sub (φ n)}(σ, chart_{φ n} ·) d(L.pullback (φ n) σ)`. Limit: a locally finite measure `ν'` on
a Borel space `Y` and an open embedding `ι' : domain → Y`. If the pulled-back stage measures
converge vaguely to `ν'.comap ι'` (nonnegative continuous compactly supported tests on the
domain), then `ν'.comap ι' = v(σ, ·) d(L.limit σ)`. -/
theorem comap_eq_withDensity_of_density_limit (L : LocalFlowLimit g y hst r R)
    (u : ∀ i, ℝ → M i → ℝ)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvl : TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
      (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    {σ : ℝ} (hσ : σ ∈ Ioo ((s + t) / 2) t)
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (ι : ∀ n, L.domain → X n)
    (ν : ∀ n, Measure (X n))
    (hν : ∀ n, (ν n).comap (ι n) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) σ)).withDensity
        fun x => ENNReal.ofReal (L.pullbackFun u (φ n) (σ, x.val)))
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ι' : L.domain → Y}
    (hι' : IsOpenEmbedding ι') (ν' : Measure Y) [IsLocallyFiniteMeasure ν']
    (hconv : ∀ f : L.domain → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      Tendsto (fun n => ∫ x, f x ∂(ν n).comap (ι n)) atTop (𝓝 (∫ x, f x ∂ν'.comap ι'))) :
    ν'.comap ι' = (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ)).withDensity
      fun x => ENNReal.ofReal (v (σ, x.val)) :=
  comap_eq_withDensity_of_tendsto_integral
    (fun _ hK => L.metricCPConvergenceOn_pullback hφ (Ioo_subset_Icc_self hσ) hK 0)
    (fun n => (L.contMDiffOn_pullbackFun u hu (φ n)).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun x => ⟨hσ, x.2⟩)
    (L.tendstoLocallyUniformly_pullbackFun_slice u hvl hσ) ι ν hν hι' ν' hconv

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
