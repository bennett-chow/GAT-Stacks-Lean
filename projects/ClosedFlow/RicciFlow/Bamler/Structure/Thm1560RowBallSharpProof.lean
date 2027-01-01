/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowBallTransferProof
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LipschitzImagePortC11X
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # The sharp row-ball transfer over one chart-transfer child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4840–4870,
with `Lem_tdrrm` (a), (g) and Bamler II, Theorem 9.31 (journal Theorem 9.21).

## The generic part (proved)

* `riemannianVolumeMeasure_image_le_of_locally_lipschitz`: a continuous map that is locally
  `L`-Lipschitz for the two Riemannian distances on a compact set `K` multiplies volume by at most
  `L ^ n`, `n` the dimension: `|f(K)|_h ≤ L ^ n |K|_g`.
* `BallChartTransfer`: Cheeger–Gromov-type transfer data for sets `B k` of manifolds
  `(N k, h k)` against a bound `v`: one source manifold `(M, g)`, one compact `K ⊆ M` with
  `|K|_g ≤ v`, and continuous maps `f k : M → N k` that are eventually locally
  `(1 + δ)`-Lipschitz on `K` for every `δ > 0` and eventually capture `B k ⊆ f k (K)`.
* `BallChartTransfer.eventually_volume_le`: under such data, for every `ε > 0`, eventually
  `|B k|_{h k} ≤ (1 + ε) v`. This is "the volume distortion tends to `1` and the pulled-back balls
  nest".

## The specific child

* `Thm1560RowBallChartTransferStatement` (**open child**): under `ℛ ⊆ ℛ*`, the hypotheses of
  `Thm1560RowBallSharpTransferStatement` give `BallChartTransfer` data for the row balls
  `B(aₖ, ρ)` at time `𝔱aₖ` against `v = |B(q, ρ')|` in `ℛ_t`.
* `thm1560RowBallSharpTransfer_of_chartTransfer` (**proved over the child**):
  `Thm1560RowBallSharpTransferStatement`.

No continuity of kernels in time is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE uH uM uN

namespace RicciFlow.Geometry.CheegerGromovVolume

section Lipschitz

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} {N : Type uN} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : MeasurableSpace N := borel N

/-- **Volume of a locally Lipschitz image.** A continuous map which near every point of a compact
set `K` is `L`-Lipschitz for the Riemannian distances of `g` and `h` satisfies
`|f(K)|_h ≤ L ^ n |K|_g`, `n = dim`. Apply the nonexpanding image bound to the scaled metric
`L² g`, whose distance is `L d_g` and whose volume is `L ^ n` times that of `g`. -/
theorem riemannianVolumeMeasure_image_le_of_locally_lipschitz
    (g : SmoothRiemannianMetric I M) (h' : SmoothRiemannianMetric I N) (f : C(M, N))
    {K : Set M} (hK : IsCompact K) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ p ∈ K, ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
      riemannianEDistOf h' (f y) (f z) ≤ ENNReal.ofReal L * riemannianEDistOf g y z) :
    riemannianVolumeMeasure I N h' (f '' K) ≤
      ENNReal.ofReal L ^ Module.finrank ℝ E * riemannianVolumeMeasure I M g K := by
  have hc : 0 < L ^ 2 := by positivity
  have h1 := riemannianVolumeMeasure_image_le_of_locally_nonexpanding
    (scaleMetric (I := I) (L ^ 2) hc g) h' f hK (fun p hp => by
      obtain ⟨V, hV, hV'⟩ := hlip p hp
      refine ⟨V, hV, fun y hy z hz => ?_⟩
      rw [edistOf_scale, Real.sqrt_sq hL.le]
      exact hV' y hy z hz)
  rwa [volume_scale_apply, Real.sqrt_sq hL.le] at h1

end Lipschitz

section Transfer

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : ℕ → Type uN} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H (N k)]
  [∀ k, IsManifold I ∞ (N k)] [∀ k, T2Space (N k)] [∀ k, SigmaCompactSpace (N k)]

private local instance (k : ℕ) : MeasurableSpace (N k) := borel (N k)

/-- **Cheeger–Gromov-type transfer data** for sets `B k ⊆ N k` of the manifolds `(N k, h k)`
against a bound `v`: one source manifold `(M, g)` (modelled like the targets), one compact
`K ⊆ M` with `|K|_g ≤ v`, and continuous maps `f k : M → N k` such that, for every `δ > 0`,
eventually every point of `K` has a neighbourhood on which `f k` is `(1 + δ)`-Lipschitz from
`d_g` to `d_{h k}` (this is what `f k ^* h k → g` uniformly near `K` gives), and eventually
`B k ⊆ f k (K)` (the pulled-back balls nest). -/
structure BallChartTransfer (h : ∀ k, SmoothRiemannianMetric I (N k)) (B : ∀ k, Set (N k))
    (v : ℝ≥0∞) where
  /-- The source manifold. -/
  M : Type uM
  [top : TopologicalSpace M]
  [charted : ChartedSpace H M]
  [smooth : IsManifold I ∞ M]
  [t2 : T2Space M]
  [sigma : SigmaCompactSpace M]
  /-- The source metric. -/
  g : SmoothRiemannianMetric I M
  /-- The compact source set. -/
  K : Set M
  isCompact : IsCompact K
  /-- The transfer maps. -/
  f : ∀ k, C(M, N k)
  /-- Eventually locally `(1 + δ)`-Lipschitz on `K`, for every `δ > 0`. -/
  lipschitz : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ p ∈ K, ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
    riemannianEDistOf (h k) (f k y) (f k z) ≤ ENNReal.ofReal (1 + δ) * riemannianEDistOf g y z
  /-- Eventually the sets `B k` are captured by the images of `K`. -/
  nest : ∀ᶠ k in atTop, B k ⊆ f k '' K
  /-- The source volume of `K` is at most `v`. -/
  volume_le : letI : MeasurableSpace M := borel M
    riemannianVolumeMeasure I M g K ≤ v

attribute [instance] BallChartTransfer.top BallChartTransfer.charted BallChartTransfer.smooth
  BallChartTransfer.t2 BallChartTransfer.sigma

variable {I}

/-- For every `ε > 0` there is `δ > 0` with `(1 + δ) ^ n < 1 + ε`. -/
theorem exists_one_add_pow_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ n < 1 + ε := by
  have hc : Tendsto (fun x : ℝ => (1 + x) ^ n) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => (1 + x) ^ n) (𝓝 0) (𝓝 ((1 + 0) ^ n)) :=
      ((continuous_const.add continuous_id).pow n).tendsto 0
    rw [add_zero, one_pow] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2⟩ :=
    ((hc.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))).and
      self_mem_nhdsWithin).exists
  exact ⟨δ, h2, h1⟩

/-- **The volume distortion tends to `1` and the pulled-back balls nest**: under
`BallChartTransfer` data, for every `ε > 0`, eventually `|B k|_{h k} ≤ (1 + ε) v`. Choose `δ`
with `(1 + δ) ^ n < 1 + ε`; eventually `|B k| ≤ |f k (K)| ≤ (1 + δ) ^ n |K|_g ≤ (1 + ε) v`. -/
theorem BallChartTransfer.eventually_volume_le [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    {h : ∀ k, SmoothRiemannianMetric I (N k)} {B : ∀ k, Set (N k)} {v : ℝ≥0∞}
    (T : BallChartTransfer I h B v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, riemannianVolumeMeasure I (N k) (h k) (B k) ≤ ENNReal.ofReal (1 + ε) * v := by
  let _ : MeasurableSpace T.M := borel T.M
  obtain ⟨δ, hδ, hδε⟩ := exists_one_add_pow_lt (Module.finrank ℝ E) hε
  filter_upwards [T.nest, T.lipschitz δ hδ] with k hk hl
  calc riemannianVolumeMeasure I (N k) (h k) (B k)
      ≤ riemannianVolumeMeasure I (N k) (h k) (T.f k '' T.K) := measure_mono hk
    _ ≤ ENNReal.ofReal (1 + δ) ^ Module.finrank ℝ E * riemannianVolumeMeasure I T.M T.g T.K :=
        riemannianVolumeMeasure_image_le_of_locally_lipschitz T.g (h k) (T.f k) T.isCompact
          (by linarith) hl
    _ ≤ ENNReal.ofReal (1 + ε) * v := by
        rw [← ENNReal.ofReal_pow (by linarith)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hδε.le) T.volume_le

end Transfer

end RicciFlow.Geometry.CheegerGromovVolume

namespace RicciFlow.Bamler.Structure

open RicciFlow.Geometry.CheegerGromovVolume

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: chart transfer data for the row balls** (Bamler III, l.4862–4864, with
`Lem_tdrrm` (a), (g) and Bamler II, Theorem 9.31). Under `ℛ ⊆ ℛ*` and the hypotheses of
`Thm1560RowBallSharpTransferStatement` (`q ∈ ℛ_t`, `t < 0`, row points `aₖ → q` within `C`,
eventually `r_Rm(aₖ) > θ`, `0 < ρ ≤ θ/4`, `ρ < ρ' ≤ θ/2`), there is `BallChartTransfer` data
for the row balls `B_{g_{𝔱aₖ}}(aₖ, ρ)` of `(Mₖ, g_{𝔱aₖ})` against `v = |B(q, ρ')|_{g_t}` in
`ℛ_t`. The three properties share one source manifold and one family of maps, so they are one
statement.

*Why true.* Fix `ρ < ρ₁ < ρ'`. By `Lem_tdrrm` (a) the limit curvature radius at `q` is `≥ θ`,
so by `Lem_tdrrm` (g) `K = B̄(q, ρ₁)` (intrinsic distance of `ℛ_t`, `ρ₁ < θ/2`) is compact in
`ℛ_t` and has an unscathed product neighbourhood in `ℛ` with `|Rm| ≤ 4θ⁻²`. Let `M` be an open,
relatively compact, `σ`-compact neighbourhood of `K` in `ℛ_t` inside that product neighbourhood,
with `g = g_t`, modelled on `E` through a linear isomorphism `ℝ^{dim E} ≃ E` (Theorem 9.21 (a):
charts of `ℛ` have dimension `dim E`). By `ℛ ⊆ ℛ*` and Theorem 9.31 there are time-preserving
diffeomorphisms `ψₖ` of the product neighbourhood onto open sets of the rows (eventually; earlier
indices get constant maps) with `ψₖ^* gₖ → g` in `C^∞`, and `aₖ = ψₖ(yₖ)` with `yₖ → q`
(Theorem 9.21 (c)), `𝔱yₖ = 𝔱aₖ → t`. Let `f k` be `ψₖ` after the time-`t`-to-`𝔱aₖ` flow of
the product chart. Then:
* `lipschitz`: `f k ^* g_{𝔱aₖ} → g_t` uniformly on a compact neighbourhood of `K` (smooth
  convergence and continuity of `g` in time on the product neighbourhood), so for every `δ > 0`,
  eventually `f k ^* g_{𝔱aₖ} ≤ (1 + δ)² g_t` there; near-minimizing `g_t`-curves between points
  of a small neighbourhood of `p ∈ K` stay in it, so `f k` is locally `(1 + δ)`-Lipschitz.
* `nest`: a `g_{𝔱aₖ}`-curve from `aₖ` of length `< ρ` pulls back under `f k` (continuity
  argument, using `f k ^* g_{𝔱aₖ} ≥ (1 + δ)⁻² g_t`) to a curve from `f k⁻¹(aₖ) → q` of
  `g_t`-length `< (1 + δ) ρ`, which stays in `B(q, ρ₁) ⊆ K`; so `B(aₖ, ρ) ⊆ f k (K)`.
* `volume_le`: `K ⊆ B(q, ρ')` is compact, so its `g_t`-volume is at most the chart-packing
  volume `sliceVolume` of the open ball `B(q, ρ')` (finitely many chart pieces with null
  boundaries, disjointified).
No continuity of kernels in time is used. -/
def Thm1560RowBallChartTransferStatement : Prop :=
  LimitRowRegularStarStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (t : ℝ), t < 0 → ∀ (θ : ℝ), 0 < θ →
      ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C q.val a →
      ∀ (ρ ρ' : ℝ), 0 < ρ → ρ ≤ θ / 4 → ρ < ρ' → ρ' ≤ θ / 2 →
        (∀ᶠ k in atTop,
          ENNReal.ofReal θ < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time) →
        Nonempty (BallChartTransfer.{uE, uE, u, u} 𝓘(ℝ, E)
          (fun k => (Z (φ k)).shiftMetric (a k).time)
          (fun k => riemannianBallOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val ρ)
          ((thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
            ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q ρ')))

/-- **`Thm1560RowBallSharpTransferStatement` over the chart-transfer child**, by the generic
`BallChartTransfer.eventually_volume_le`. -/
theorem thm1560RowBallSharpTransfer_of_chartTransfer
    (hc : Thm1560RowBallChartTransferStatement.{u} E) :
    Thm1560RowBallSharpTransferStatement.{u} E := by
  intro hstar _ Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ ρ' hρ hρθ hρρ' hρ' hev
    ε hε
  obtain ⟨T⟩ := hc hstar Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ ρ' hρ hρθ hρρ'
    hρ' hev
  exact T.eventually_volume_le hε

end RicciFlow.Bamler.Structure
