/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitDensityIdentitySlice
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicExamples
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

/-!
# Non-vacuity of the density identity

The headline theorems of `LocalFlowLimitDensityIdentity` and `LocalFlowLimitDensityIdentitySlice`
applied with every hypothesis discharged.

- `metricCPConvergenceOn_const`, `tendstoLocallyUniformly_add_one_div`: constant metrics converge in
  every `C^p` norm; the densities `w + 1/(k + 1)` converge locally uniformly to `w`.
- `tendsto_integral_add_one_div`: on any manifold with any metric `h` and continuous `w`, the
  measures `(w + 1/(k + 1)) dvol(h)` converge vaguely to `w dvol(h)` (the vague-convergence
  hypothesis is satisfiable with moving densities).
- `eq_withDensity_of_tendsto_integral_add_one_div`: every locally finite vague limit of these
  measures is `w dvol(h)` (`eq_withDensity_of_tendsto_integral`).
- `comap_eq_withDensity_add_one_div`: the common-ambient-space form
  `comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding`, with `X = N` and `ι = id`.
- `staticCircle_volume_eq_withDensity_density_limit`: the slice form
  `LocalFlowLimit.comap_eq_withDensity_of_density_limit` on the local flow limit
  `HardenedExamples.staticCircleLimit`, fed by IC-45's density limit `v` of `u ≡ 1`
  (`staticCircle_exists_density_smooth_limit`): the volume measure of the limit metric at `σ = 1/2`
  has density `v(1/2, ·)`, derived without the value of `v`.
- A consumer `example` on an abstract `LocalFlowLimit`: IC-45 (`exists_density_smooth_limit`)
  followed by the slice identity at every time of the open window.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Geometry.LocalFlowLimitAdapter.HardenedExamples
open RicciFlow.Geometry.LocalFlowLimitAdapter.ParabolicExamples
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.DensityIdentityExamples

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

section Generic

/-- **Constant metrics converge** in every `C^p` norm on every set. -/
theorem metricCPConvergenceOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (h : SmoothRiemannianMetric I N) (K : Set N) (p : ℕ) :
    MetricCPConvergenceOn K p (fun _ => h) h h := fun ε hε =>
  ⟨0, fun _ _ => by
    change metricDerivNormSupOn K p h h h < ε
    rw [metricDerivNormSupOn_self]
    exact hε⟩

/-- **Moving densities.** `w + 1/(k + 1)` converges uniformly, hence locally uniformly, to `w`. -/
theorem tendstoLocallyUniformly_add_one_div {X : Type*} [TopologicalSpace X] (w : X → ℝ) :
    TendstoLocallyUniformly (fun (k : ℕ) x => w x + 1 / ((k : ℝ) + 1)) w atTop := by
  refine TendstoUniformly.tendstoLocallyUniformly
    (Metric.tendstoUniformly_iff.mpr fun ε hε => ?_)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with k hk x
  have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  rw [Real.dist_eq, show w x - (w x + 1 / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1)) by ring, abs_neg,
    abs_of_nonneg h0]
  exact hk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- **The vague-convergence hypothesis is satisfiable with moving densities**: for any metric `h`
and continuous `w`, `∫ f d((w + 1/(k + 1)) dvol(h)) → ∫ f d(w dvol(h))` for every nonnegative
continuous compactly supported `f` (`tendsto_integral_withDensity_of_metricCPConvergenceOn`). -/
theorem tendsto_integral_add_one_div (h : SmoothRiemannianMetric I N) {w : N → ℝ}
    (hw : Continuous w) {f : N → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : 0 ≤ f) :
    Tendsto (fun k : ℕ => ∫ x, f x ∂(riemannianVolumeMeasure I N h).withDensity
        fun x => ENNReal.ofReal (w x + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (∫ x, f x ∂(riemannianVolumeMeasure I N h).withDensity
        fun x => ENNReal.ofReal (w x))) :=
  tendsto_integral_withDensity_of_metricCPConvergenceOn (hs := fun _ => h) (hRef := h)
    (fun K _ => metricCPConvergenceOn_const h K 0) (fun _ => hw.add continuous_const)
    (tendstoLocallyUniformly_add_one_div w) hf hfc hf0

/-- **The density identity with moving densities** (`eq_withDensity_of_tendsto_integral`): every
locally finite vague limit `β` of the measures `(w + 1/(k + 1)) dvol(h)` is `w dvol(h)`. The
hypothesis is satisfied by `β = w dvol(h)` (`tendsto_integral_add_one_div`). -/
theorem eq_withDensity_of_tendsto_integral_add_one_div (h : SmoothRiemannianMetric I N)
    {w : N → ℝ} (hw : Continuous w) (β : Measure N) [IsLocallyFiniteMeasure β]
    (hβ : ∀ f : N → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      Tendsto (fun k : ℕ => ∫ x, f x ∂(riemannianVolumeMeasure I N h).withDensity
        fun x => ENNReal.ofReal (w x + 1 / ((k : ℝ) + 1))) atTop (𝓝 (∫ x, f x ∂β))) :
    β = (riemannianVolumeMeasure I N h).withDensity fun x => ENNReal.ofReal (w x) :=
  eq_withDensity_of_tendsto_integral (hs := fun _ => h) (hRef := h)
    (fun K _ => metricCPConvergenceOn_const h K 0) (fun _ => hw.add continuous_const)
    (tendstoLocallyUniformly_add_one_div w) β hβ

/-- **The common-ambient-space form with moving densities**
(`comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding`, `X = N`, `ι = id`): every
hypothesis is discharged for `ν k = (w + 1/(k + 1)) dvol(h)` and `ν' = w dvol(h)`. -/
theorem comap_eq_withDensity_add_one_div (h : SmoothRiemannianMetric I N) {w : N → ℝ}
    (hw : Continuous w) :
    ((riemannianVolumeMeasure I N h).withDensity fun x => ENNReal.ofReal (w x)).comap
        (fun x => x) =
      (riemannianVolumeMeasure I N h).withDensity fun x => ENNReal.ofReal (w x) := by
  have : BorelSpace N := borelSpace_borelOf N
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I N h) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure h
  have : IsLocallyFiniteMeasure ((riemannianVolumeMeasure I N h).withDensity
      fun x => ENNReal.ofReal (w x)) := IsLocallyFiniteMeasure.withDensity_ofReal hw
  exact comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding (hs := fun _ => h) (hRef := h)
    (fun K _ => metricCPConvergenceOn_const h K 0) (fun _ => hw.add continuous_const)
    (tendstoLocallyUniformly_add_one_div w) IsOpenEmbedding.id
    (fun k => (riemannianVolumeMeasure I N h).withDensity
      fun x => ENNReal.ofReal (w x + 1 / ((k : ℝ) + 1))) _
    (fun _ => Measure.comap_id _)
    fun F hF hFc _ hF0 => tendsto_integral_add_one_div h hw hF hFc hF0

end Generic

section StaticCircle

/-- **The slice identity on the static circle, fed by IC-45.** For the density limit `v` of the
constant density `u ≡ 1` along the local flow limit `staticCircleLimit`
(`staticCircle_exists_density_smooth_limit`, i.e. `exists_density_smooth_limit`), the volume
measure of the limit metric at the time `σ = 1/2` has density `v(1/2, ·)`. This is
`LocalFlowLimit.comap_eq_withDensity_of_density_limit` with the stage measures the volume measures
of the pulled-back metrics; the value `v = 1` is not used. -/
theorem staticCircle_volume_eq_withDensity_density_limit :
    ∃ (φ : ℕ → ℕ) (v : ℝ × staticCircleLimit.Q → ℝ), StrictMono φ ∧
      TendstoLocallyUniformlyOn
        (fun n => staticCircleLimit.pullbackFun (fun _ _ _ => (1 : ℝ)) (φ n)) v atTop
        (Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      riemannianVolumeMeasure 𝓘(ℝ, ℝ) staticCircleLimit.domain (staticCircleLimit.limit (1 / 2)) =
        (riemannianVolumeMeasure 𝓘(ℝ, ℝ) staticCircleLimit.domain
          (staticCircleLimit.limit (1 / 2))).withDensity
          fun x => ENNReal.ofReal (v (1 / 2, x.val)) := by
  obtain ⟨φ, v, hφ, -, hvl, -⟩ := staticCircle_exists_density_smooth_limit
  have hσ : (1 / 2 : ℝ) ∈ Ioo ((-1 + 1) / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have : BorelSpace staticCircleLimit.domain := borelSpace_borelOf _
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, ℝ) staticCircleLimit.domain
      (staticCircleLimit.limit (1 / 2))) := riemannianVolumeMeasure_isLocallyFiniteMeasure _
  have hone (n : ℕ) : (fun x : staticCircleLimit.domain => ENNReal.ofReal
      (staticCircleLimit.pullbackFun (fun _ _ _ => (1 : ℝ)) (φ n) (1 / 2, x.val))) =
      fun _ => 1 := funext fun _ => ENNReal.ofReal_one
  have hconst : TendstoLocallyUniformly (fun (_ : ℕ) (_ : staticCircleLimit.domain) => (1 : ℝ))
      (fun _ => 1) atTop := (tendsto_const_nhds.tendstoUniformly_const).tendstoLocallyUniformly
  have key := staticCircleLimit.comap_eq_withDensity_of_density_limit (fun _ _ _ => (1 : ℝ))
    (fun _ => contMDiffOn_const) hφ hvl hσ (X := fun _ => staticCircleLimit.domain)
    (fun _ x => x) (fun n => riemannianVolumeMeasure 𝓘(ℝ, ℝ) staticCircleLimit.domain
      (staticCircleLimit.pullback (φ n) (1 / 2)))
    (fun n => by rw [Measure.comap_id, hone n, withDensity_const, one_smul])
    (show IsOpenEmbedding fun x : staticCircleLimit.domain => x from IsOpenEmbedding.id)
    (riemannianVolumeMeasure 𝓘(ℝ, ℝ) staticCircleLimit.domain (staticCircleLimit.limit (1 / 2)))
    (fun f hf hfc hf0 => by
      have h := tendsto_integral_withDensity_of_metricCPConvergenceOn
        (fun _ hK => staticCircleLimit.metricCPConvergenceOn_pullback hφ
          (Ioo_subset_Icc_self hσ) hK 0) (fun _ => continuous_const) hconst hf hfc hf0
      simpa only [Measure.comap_id, ENNReal.ofReal_one, withDensity_const, one_smul] using h)
  rw [Measure.comap_id] at key
  exact ⟨φ, v, hφ, hvl, key⟩

end StaticCircle

section Consumer

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

/- Consumer template: IC-45's density limit (`exists_density_smooth_limit`) feeds the slice
identity at every time of the open window, for any stage and limit measures with the stated
pull-back identities and vague convergence. -/
example [NeZero (Module.finrank ℝ E)] (L : LocalFlowLimit g y hst r R)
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
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ι' : ℝ → L.domain → Y) (hι' : ∀ σ, IsOpenEmbedding (ι' σ)) (ν' : ℝ → Measure Y)
    [∀ σ, IsLocallyFiniteMeasure (ν' σ)] (X : ℕ → Type) [∀ n, MeasurableSpace (X n)]
    (ι : ℝ → ∀ n, L.domain → X n) (ν : ℝ → ∀ n, Measure (X n)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧ ∀ σ ∈ Ioo ((s + t) / 2) t,
      (∀ n, (ν σ n).comap (ι σ n) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) σ)).withDensity
          fun x => ENNReal.ofReal (L.pullbackFun u (φ n) (σ, x.val))) →
      (∀ f : L.domain → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
        Tendsto (fun n => ∫ x, f x ∂(ν σ n).comap (ι σ n)) atTop
          (𝓝 (∫ x, f x ∂(ν' σ).comap (ι' σ)))) →
      (ν' σ).comap (ι' σ) = (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ)).withDensity
        fun x => ENNReal.ofReal (v (σ, x.val)) := by
  obtain ⟨φ, v, hφ, -, hvl, -⟩ :=
    L.exists_density_smooth_limit hS hslab hreg u hM₀ hu hPDE hu0 hmass
  exact ⟨φ, v, hφ, fun σ hσ hν hconv =>
    L.comap_eq_withDensity_of_density_limit u hu hφ hvl hσ (ι σ) (ν σ) hν (hι' σ) (ν' σ) hconv⟩

end Consumer

end RicciFlow.Geometry.LocalFlowLimitAdapter.DensityIdentityExamples

end
