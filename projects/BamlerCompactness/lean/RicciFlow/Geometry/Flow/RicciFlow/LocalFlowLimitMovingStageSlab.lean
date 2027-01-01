/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitMovingStage
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitDensityIdentity

/-!
# Moving-stage convergence of density limits on a sub-slab of a `LocalFlowLimit`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.23 (Claims 9.23.4(a) and 9.23.8(a)): the moving-stage statements of
`LocalFlowLimitMovingStage` for a density limit `v` that is only defined on a sub-slab
`(a, b) × domain` (the output of `LocalFlowLimit.exists_density_smooth_limit_of_subset`), and the
density identity at moving stages `σ n → σ₀ ∈ (a, b)`.

The convergence of the pulled-back functions uses only that `(a, b) × domain` is open and that
`v` is continuous there and the uniform limit on its compacts: no inequality between `(a, b)` and
the convergence window is assumed. The density identity also uses the convergence of the
pulled-back metrics at the moving stages (`metricCPConvergenceOn_pullback_of_tendsto`), which
needs `σ₀` in the open window `((s + t)/2, t)`; it is assumed through `(s + t)/2 ≤ a` and
`b ≤ t`.

## Main results

- `LocalFlowLimit.eventually_dist_pullbackFun_lt_of_subset`: `eventually_dist_pullbackFun_lt`
  for a limit `v` on `(a, b) × domain`: `pullbackFun u (φ k) (σ, ·) → v(σ₀, ·)` uniformly on
  compacts of the domain, as `(σ, k) → (σ₀, ∞)`, for every `σ₀ ∈ (a, b)`.
- `LocalFlowLimit.tendstoLocallyUniformly_pullbackFun_of_tendsto_of_subset`:
  `tendstoLocallyUniformly_pullbackFun_of_tendsto` for a limit `v` on `(a, b) × domain`.
- `LocalFlowLimit.comap_eq_withDensity_of_density_limit_of_tendsto`: **the density identity at
  moving stages on a sub-slab**: a vague limit `ν'` of stage measures whose pull-backs are
  `pullbackFun u (φ n) (σ n, ·) dvol(pullback (φ n) (σ n))` satisfies
  `ν'.comap ι' = v(σ₀, ·) dvol(limit σ₀)` (Q2's `comap_eq_withDensity_of_tendsto_integral`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- **The pulled-back functions converge to a slab density limit at a moving stage**, uniformly:
let `v` be continuous on `S = (a, b) × domain` and the uniform limit on compacts of `S` of
`L.pullbackFun u (φ n)` (the output of `exists_density_smooth_limit_of_subset`). For
`σ₀ ∈ (a, b)`, a compact `K ⊆ domain` and `ε > 0`, eventually as `(σ, n) → (σ₀, ∞)`,
`|pullbackFun u (φ n) (σ, x) - v(σ₀, x)| < ε` for all `x ∈ K`. No inequality between `(a, b)` and
the convergence window is needed. For `a = (s + t)/2`, `b = t` this is
`eventually_dist_pullbackFun_lt`. -/
theorem eventually_dist_pullbackFun_lt_of_subset (L : LocalFlowLimit g y hst r R)
    (u : ∀ i, ℝ → M i → ℝ) {a b : ℝ} {φ : ℕ → ℕ} {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) {K : Set L.domain} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℕ in 𝓝 σ₀ ×ˢ atTop, ∀ x ∈ K,
      dist (L.pullbackFun u (φ p.2) (p.1, x.val)) (v (σ₀, x.val)) < ε := by
  set S : Set (ℝ × L.Q) := Ioo a b ×ˢ (L.domain : Set L.Q) with hSdef
  have hSo : IsOpen S := isOpen_Ioo.prod L.domain.isOpen
  have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  -- a tube about `{σ₀} × K` on which `v` is `ε/2`-close to `v(σ₀, ·)`
  have hg : ContinuousOn (fun z : ℝ × L.Q => v (σ₀, z.2)) S :=
    hvc.comp (continuous_const.prodMk continuous_snd).continuousOn fun z hz => ⟨hσ₀, hz.2⟩
  have hfc : ContinuousOn (fun z : ℝ × L.Q => dist (v z) (v (σ₀, z.2))) S :=
    continuous_dist.comp_continuousOn (hvc.prodMk hg)
  have hWo := hfc.isOpen_inter_preimage hSo (isOpen_Iio (a := ε / 2))
  have hsub : ({σ₀} : Set ℝ) ×ˢ (Subtype.val '' K) ⊆
      S ∩ (fun z : ℝ × L.Q => dist (v z) (v (σ₀, z.2))) ⁻¹' Iio (ε / 2) := by
    rintro ⟨σ, _⟩ ⟨hσ, x, -, rfl⟩
    have hσ' : σ = σ₀ := hσ
    subst hσ'
    refine ⟨⟨hσ₀, x.2⟩, ?_⟩
    simp only [mem_preimage, mem_Iio, dist_self]
    exact half_pos hε
  obtain ⟨U, V, hU, -, hσU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK' hWo hsub
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hU σ₀ (hσU (mem_singleton σ₀))
  -- a compact slab of `S` about `{σ₀} × K`
  set δ : ℝ := min (δ₁ / 2) (min ((σ₀ - a) / 2) ((b - σ₀) / 2)) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₁)
    (lt_min (by linarith [hσ₀.1]) (by linarith [hσ₀.2]))
  have hδ₁' : δ ≤ δ₁ / 2 := min_le_left _ _
  have hδa : δ ≤ (σ₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (b - σ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hCS : Icc (σ₀ - δ) (σ₀ + δ) ×ˢ (Subtype.val '' K) ⊆ S := by
    rintro ⟨σ, _⟩ ⟨hσ, x, -, rfl⟩
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, x.2⟩
  have hunif := Metric.tendstoUniformlyOn_iff.1 (hvu _ hCS (isCompact_Icc.prod hK')) (ε / 2)
    (half_pos hε)
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds σ₀ hδ) hunif] with p hp x hx
  obtain ⟨hp₁, hp₂⟩ := hp
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hp₁
  have hC : (p.1, x.val) ∈ Icc (σ₀ - δ) (σ₀ + δ) ×ˢ (Subtype.val '' K) :=
    ⟨⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩, mem_image_of_mem _ hx⟩
  have h₁ : dist (v (p.1, x.val)) (L.pullbackFun u (φ p.2) (p.1, x.val)) < ε / 2 := hp₂ _ hC
  have hW : (p.1, x.val) ∈ U ×ˢ V := ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hp₁.1, hp₁.2]), hKV (mem_image_of_mem _ hx)⟩
  have h₂ : dist (v (p.1, x.val)) (v (σ₀, x.val)) < ε / 2 := (hUV hW).2
  calc dist (L.pullbackFun u (φ p.2) (p.1, x.val)) (v (σ₀, x.val))
      ≤ dist (L.pullbackFun u (φ p.2) (p.1, x.val)) (v (p.1, x.val)) +
          dist (v (p.1, x.val)) (v (σ₀, x.val)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h₁) h₂
    _ = ε := add_halves ε

/-- **Moving-stage convergence of the pulled-back functions to a slab density limit.** Let `v` be
continuous on `S = (a, b) × domain` and the uniform limit on compacts of `S` of
`L.pullbackFun u (φ n)` (the output of `exists_density_smooth_limit_of_subset`). For stages
`σ n → σ₀ ∈ (a, b)`, the functions `x ↦ L.pullbackFun u (φ n) (σ n, x)` converge locally
uniformly on the domain to `x ↦ v (σ₀, x)`. No inequality between `(a, b)` and the convergence
window is needed. For `a = (s + t)/2`, `b = t` this is
`tendstoLocallyUniformly_pullbackFun_of_tendsto`. -/
theorem tendstoLocallyUniformly_pullbackFun_of_tendsto_of_subset
    (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ) {a b : ℝ}
    {φ : ℕ → ℕ} {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {σ : ℕ → ℝ} {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) (hσ : Tendsto σ atTop (𝓝 σ₀)) :
    TendstoLocallyUniformly (fun n (x : L.domain) => L.pullbackFun u (φ n) (σ n, x.val))
      (fun x => v (σ₀, x.val)) atTop := by
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  refine (tendstoLocallyUniformly_iff_forall_isCompact).2 fun K hK => ?_
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [(hσ.prodMk tendsto_id).eventually
    (L.eventually_dist_pullbackFun_lt_of_subset u hvc hvu hσ₀ hK hε)] with n hn x hx
  rw [dist_comm]
  exact hn x hx

section Density

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **The density identity at moving stages on a sub-slab** (Bamler, Claims 9.23.4(a) and
9.23.8(a): `φ_{∞,t}^* μ_t = v'_t dg'_t`). Let `(s + t)/2 ≤ a`, `b ≤ t`, let `v` be continuous on
`(a, b) × domain` and the uniform limit on its compacts of `L.pullbackFun u (φ n)` (the output of
`exists_density_smooth_limit_of_subset`), and let `σ n → σ₀ ∈ (a, b)`. Stage `n`: a measure
`ν n` on any measurable space whose pull-back by any map `ι n` is
`pullbackFun u (φ n) (σ n, ·) dvol(pullback (φ n) (σ n))`. If these pull-backs converge vaguely to
`ν'.comap ι'` for a locally finite `ν'` and an open embedding `ι'`, then
`ν'.comap ι' = v(σ₀, ·) dvol(limit σ₀)`. This is Q2's `comap_eq_withDensity_of_tendsto_integral`
fed by `metricCPConvergenceOn_pullback_of_tendsto` and
`tendstoLocallyUniformly_pullbackFun_of_tendsto_of_subset`. -/
theorem comap_eq_withDensity_of_density_limit_of_tendsto (L : LocalFlowLimit g y hst r R)
    (u : ∀ i, ℝ → M i → ℝ) {a b : ℝ} (ha : (s + t) / 2 ≤ a) (hb : b ≤ t)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {σ : ℕ → ℝ} {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) (hσ : Tendsto σ atTop (𝓝 σ₀))
    (hcont : ∀ n, Continuous fun x : L.domain => L.pullbackFun u (φ n) (σ n, x.val))
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (ι : ∀ n, L.domain → X n)
    (ν : ∀ n, Measure (X n))
    (hν : ∀ n, (ν n).comap (ι n) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) (σ n))).withDensity
        fun x => ENNReal.ofReal (L.pullbackFun u (φ n) (σ n, x.val)))
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ι' : L.domain → Y}
    (hι' : IsOpenEmbedding ι') (ν' : Measure Y) [IsLocallyFiniteMeasure ν']
    (hconv : ∀ f : L.domain → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      Tendsto (fun n => ∫ x, f x ∂(ν n).comap (ι n)) atTop (𝓝 (∫ x, f x ∂ν'.comap ι'))) :
    ν'.comap ι' = (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ₀)).withDensity
      fun x => ENNReal.ofReal (v (σ₀, x.val)) :=
  comap_eq_withDensity_of_tendsto_integral
    (fun _ hK => L.metricCPConvergenceOn_pullback_of_tendsto hφ
      ⟨ha.trans_lt hσ₀.1, hσ₀.2.trans_le hb⟩ hσ hK 0)
    hcont (L.tendstoLocallyUniformly_pullbackFun_of_tendsto_of_subset u hvc hvu hσ₀ hσ)
    ι ν hν hι' ν' hconv

end Density

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
