/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicPullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-!
# Convergence of a `LocalFlowLimit` at moving stages

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.23 (Claims 9.23.2 and 9.23.4): the maps `φ_i` are time-preserving in original time, so
the `i`-th pulled-back data are read at the stage `σ_i = t* - t(x_i)`, which moves with `i` and
tends to `t* - t(x_∞)`. The fixed-stage statements of the density identity
(`LocalFlowLimit.metricCPConvergenceOn_pullback`,
`LocalFlowLimit.tendstoLocallyUniformly_pullbackFun_slice`) are recovered here at moving stages,
and uniformly as `(σ, k) → (σ₀, ∞)`, at every interior time `σ₀` of the convergence window.

The metric statements use the field `LocalFlowLimit.tendsto` (`C^m` convergence uniform on the
window) and the continuity in time of the limit flow away from the initial time
(`LocalFlowLimit.exists_limit_dist_lt`). The density statements use a locally uniform limit `v`
of the pulled-back functions on `((s + t)/2, t) × domain` (IC-45's output), continuous there.

## Main results

- `LocalFlowLimit.eventually_metricDerivNormSupOn_pullback_lt`: `pullback k σ → limit σ₀` in
  every `C^m` norm on compacts of the domain, as `(σ, k) → (σ₀, ∞)`.
- `LocalFlowLimit.metricCPConvergenceOn_pullback_of_tendsto`: **the moving-stage form of
  `metricCPConvergenceOn_pullback`**: along a strictly increasing `φ` and stages `σ n → σ₀`,
  `pullback (φ n) (σ n) → limit σ₀`.
- `LocalFlowLimit.eventually_quadratic_bounds_pullback`: the same as quadratic forms,
  `(1 - ε) g₀ ≤ pullback k σ ≤ (1 + ε) g₀` on a compact set, as `(σ, k) → (σ₀, ∞)`.
- `LocalFlowLimit.eventually_dist_pullbackFun_lt`: `pullbackFun u (φ k) (σ, ·) → v(σ₀, ·)`
  uniformly on compacts of the domain, as `(σ, k) → (σ₀, ∞)`.
- `LocalFlowLimit.tendstoLocallyUniformly_pullbackFun_of_tendsto`: **the moving-stage form of
  `tendstoLocallyUniformly_pullbackFun_slice`**: for stages `σ n → σ₀`,
  `pullbackFun u (φ n) (σ n, ·) → v(σ₀, ·)` locally uniformly on the domain.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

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

/-- **The pulled-back metrics converge to the limit metric at a moving stage**, uniformly: for an
interior time `σ₀ ∈ ((s + t)/2, t)` of the convergence window, a compact `K ⊆ domain` and `m`,
the `C^m` distance on `K` (reference metric `L.metric`) between `pullback k σ` and `limit σ₀`
tends to `0` as `(σ, k) → (σ₀, ∞)`. -/
theorem eventually_metricDerivNormSupOn_pullback_lt (L : LocalFlowLimit g y hst r R) {σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {K : Set L.domain} (hK : IsCompact K) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℕ in 𝓝 σ₀ ×ˢ atTop,
      metricDerivNormSupOn K m (L.pullback p.2 p.1) (L.limit σ₀)
        (L.metric.restrictOpen L.domain) < ε := by
  set c : ℝ := ((s + t) / 2 + σ₀) / 2 with hcdef
  have hac : (s + t) / 2 < c := by linarith [hσ₀.1]
  have hcσ : c < σ₀ := by linarith [hσ₀.1]
  obtain ⟨δ, hδ, hδ'⟩ := L.exists_limit_dist_lt hac (hcσ.trans hσ₀.2) hK m (half_pos hε)
  obtain ⟨N, hN⟩ := L.tendsto K hK m (ε / 2) (half_pos hε)
  have hnhds : Ioo (max c (σ₀ - δ)) (min t (σ₀ + δ)) ∈ 𝓝 σ₀ :=
    Ioo_mem_nhds (max_lt hcσ (by linarith)) (lt_min hσ₀.2 (by linarith))
  filter_upwards [prod_mem_prod hnhds (eventually_ge_atTop N)] with p hp
  obtain ⟨⟨h₁, h₂⟩, hk⟩ := hp
  have hpc : c < p.1 := (le_max_left _ _).trans_lt h₁
  have hpδ : σ₀ - δ < p.1 := (le_max_right _ _).trans_lt h₁
  have hpt : p.1 < t := h₂.trans_le (min_le_left _ _)
  have hpδ' : p.1 < σ₀ + δ := h₂.trans_le (min_le_right _ _)
  have hA := hN p.2 hk p.1 ⟨by linarith, hpt.le⟩
  have hB := hδ' p.1 ⟨hpc.le, hpt.le⟩ σ₀ ⟨hcσ.le, hσ₀.2.le⟩ (by
    rw [abs_lt]
    constructor <;> linarith)
  calc _ ≤ _ := metricDerivNormSupOn_triangle hK m _ (L.limit p.1) _ _
    _ < ε / 2 + ε / 2 := add_lt_add hA hB
    _ = ε := add_halves ε

/-- **Moving-stage convergence of the pulled-back metrics** (the moving-stage form of
`metricCPConvergenceOn_pullback`). Along a strictly increasing `φ` and stages `σ n → σ₀` with
`σ₀` an interior time of the convergence window, the metrics `L.pullback (φ n) (σ n)` converge
to `L.limit σ₀` in the `C^m` norm on every compact `K ⊆ domain`. -/
theorem metricCPConvergenceOn_pullback_of_tendsto (L : LocalFlowLimit g y hst r R)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {σ : ℕ → ℝ} {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t)
    (hσ : Tendsto σ atTop (𝓝 σ₀)) {K : Set L.domain} (hK : IsCompact K) (m : ℕ) :
    MetricCPConvergenceOn K m (fun n => L.pullback (φ n) (σ n)) (L.limit σ₀)
      (L.metric.restrictOpen L.domain) := fun _ hε =>
  eventually_atTop.1 ((hσ.prodMk hφ.tendsto_atTop).eventually
    (L.eventually_metricDerivNormSupOn_pullback_lt hσ₀ hK m hε))

/-- **The pulled-back metrics are uniformly close to the limit metric as quadratic forms at a
moving stage**: for an interior time `σ₀` of the convergence window, a compact `K ⊆ domain` and
`ε > 0`, eventually as `(σ, k) → (σ₀, ∞)`,
`(1 - ε) g₀ ≤ pullback k σ ≤ (1 + ε) g₀` on `K`, `g₀ = limit σ₀`. -/
theorem eventually_quadratic_bounds_pullback (L : LocalFlowLimit g y hst r R) {σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {K : Set L.domain} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℕ in 𝓝 σ₀ ×ˢ atTop, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (1 - ε) * (L.limit σ₀).inner x v v ≤ (L.pullback p.2 p.1).inner x v v ∧
        (L.pullback p.2 p.1).inner x v v ≤ (1 + ε) * (L.limit σ₀).inner x v v := by
  rw [eventually_iff_seq_eventually]
  intro p hp
  have hconv : MetricCPConvergenceOn K 0 (fun n => L.pullback (p n).2 (p n).1) (L.limit σ₀)
      (L.metric.restrictOpen L.domain) := fun _ hε' =>
    eventually_atTop.1 (hp.eventually (L.eventually_metricDerivNormSupOn_pullback_lt hσ₀ hK 0 hε'))
  exact hconv.eventually_quadratic_bounds hK hε

/-- **The pulled-back functions converge to the density limit at a moving stage**, uniformly: let
`v` be continuous on `S = ((s + t)/2, t) × domain` and the uniform limit on compacts of `S` of
`L.pullbackFun u (φ n)` (IC-45's output). For an interior time `σ₀`, a compact `K ⊆ domain` and
`ε > 0`, eventually as `(σ, n) → (σ₀, ∞)`, `|pullbackFun u (φ n) (σ, x) - v(σ₀, x)| < ε` for all
`x ∈ K`. -/
theorem eventually_dist_pullbackFun_lt (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ)
    {φ : ℕ → ℕ} {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {K : Set L.domain} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℕ in 𝓝 σ₀ ×ˢ atTop, ∀ x ∈ K,
      dist (L.pullbackFun u (φ p.2) (p.1, x.val)) (v (σ₀, x.val)) < ε := by
  set S : Set (ℝ × L.Q) := Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) with hSdef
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
  set δ : ℝ := min (δ₁ / 2) (min ((σ₀ - (s + t) / 2) / 2) ((t - σ₀) / 2)) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₁)
    (lt_min (by linarith [hσ₀.1]) (by linarith [hσ₀.2]))
  have hδ₁' : δ ≤ δ₁ / 2 := min_le_left _ _
  have hδa : δ ≤ (σ₀ - (s + t) / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (t - σ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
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

/-- **Moving-stage convergence of the pulled-back functions** (the moving-stage form of
`tendstoLocallyUniformly_pullbackFun_slice`). Let `v` be continuous on
`S = ((s + t)/2, t) × domain` and the uniform limit on compacts of `S` of
`L.pullbackFun u (φ n)` (IC-45's output). For stages `σ n → σ₀`, `σ₀` an interior time of the
convergence window, the functions `x ↦ L.pullbackFun u (φ n) (σ n, x)` converge locally
uniformly on the domain to `x ↦ v (σ₀, x)`. -/
theorem tendstoLocallyUniformly_pullbackFun_of_tendsto (L : LocalFlowLimit g y hst r R)
    (u : ∀ i, ℝ → M i → ℝ) {φ : ℕ → ℕ} {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {σ : ℕ → ℝ} {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) (hσ : Tendsto σ atTop (𝓝 σ₀)) :
    TendstoLocallyUniformly (fun n (x : L.domain) => L.pullbackFun u (φ n) (σ n, x.val))
      (fun x => v (σ₀, x.val)) atTop := by
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  refine (tendstoLocallyUniformly_iff_forall_isCompact).2 fun K hK => ?_
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [(hσ.prodMk tendsto_id).eventually
    (L.eventually_dist_pullbackFun_lt u hvc hvu hσ₀ hK hε)] with n hn x hx
  rw [dist_comm]
  exact hn x hx

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
