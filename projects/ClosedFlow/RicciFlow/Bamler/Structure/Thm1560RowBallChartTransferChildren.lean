/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowBallChartTransferEuclidean
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessLocalVolume

/-! # The row-ball chart transfer over a slice-chart child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864,
with `Lem_tdrrm` (a), (g) and Bamler II, Theorem 9.31 (journal Theorem 9.21).

* `SliceChartTransfer`: transfer data whose source `(M, g)` is modelled on `ℝ^m` and is
  realized in the slice `ℛ_t` of a metric flow: an open `U ⊇ K` of `M` and an injective map
  `c : U → ℛ_t` which is a smooth isometry onto the time-`t` slice in regular charts of
  dimension `m`, with image in a set `S`; and maps `f k` from `M` to the rows which are eventually
  locally `(1 + δ)`-Lipschitz on `K` and eventually capture the sets `B k`.
* `SliceChartTransfer.volume_le`: `|K|_g ≤ |S|_{g_t}` (chart-packing slice volume), from
  `volume_le_regularPartSpacetime_sliceVolume_of_chartwise_isometry`.
* `Thm1560RowSliceChartTransferStatement` (**open child**): `SliceChartTransfer` data of
  dimension `dim E` for the row balls `B(aₖ, ρ)` in `S = B(q, ρ')`.
* `thm1560RowBallChartTransfer_of_slice` (**proved over the child**):
  `Thm1560RowBallChartTransferStatement`, through `BallChartTransfer.ofEuclidean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry.CheegerGromovVolume
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE uN uM

namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ → Type uN} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace E (N k)]
  [∀ k, IsManifold 𝓘(ℝ, E) ∞ (N k)] [∀ k, T2Space (N k)] [∀ k, SigmaCompactSpace (N k)]

/-- **Transfer data realized in a slice of a metric flow.** A source manifold `(M, g)` modelled
on `ℝ^m`, a compact `K` inside an open `U ⊆ M`, continuous maps `f k : M → N k` that are
eventually locally `(1 + δ)`-Lipschitz on `K` for every `δ > 0` and eventually capture
`B k ⊆ f k (K)`, and an injective map `c` of `U` into the regular part of `F` which near every
point of `U` is, through a regular chart of dimension `m` defined at time `t`, a smooth isometry
of `g` onto the chart metric at time `t`, with `c (U) ⊆ S`. -/
structure SliceChartTransfer {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ) (S : Set F.regularPart)
    (m : ℕ) (h : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (N k)) (B : ∀ k, Set (N k)) where
  /-- The source manifold. -/
  M : Type uM
  [top : TopologicalSpace M]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [smooth : IsManifold (𝓡 m) ∞ M]
  [t2 : T2Space M]
  [sigma : SigmaCompactSpace M]
  /-- The source metric. -/
  g : SmoothRiemannianMetric (𝓡 m) M
  /-- The compact source set. -/
  K : Set M
  isCompact : IsCompact K
  /-- The open set realized in the slice. -/
  U : Set M
  isOpen : IsOpen U
  subset : K ⊆ U
  /-- The transfer maps. -/
  f : ∀ k, C(M, N k)
  /-- Eventually locally `(1 + δ)`-Lipschitz on `K`, for every `δ > 0`. -/
  lipschitz : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ p ∈ K, ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
    riemannianEDistOf (h k) (f k y) (f k z) ≤ ENNReal.ofReal (1 + δ) * riemannianEDistOf g y z
  /-- Eventually the sets `B k` are captured by the images of `K`. -/
  nest : ∀ᶠ k in atTop, B k ⊆ f k '' K
  /-- The realization of `U` in the slice. -/
  c : M → F.SpaceTime
  injOn : InjOn c U
  regular : ∀ y ∈ U, c y ∈ F.regularPart
  /-- Near every point of `U`, `c` is a smooth isometry onto the time-`t` slice of a regular chart
  of dimension `m`. -/
  chart : ∀ y ∈ U, ∃ φ : F.RegularChart, φ.dim = m ∧
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
    ∃ χ : M → φ.Carrier, ContMDiffOn (𝓡 m) (𝓡 φ.dim) ∞ χ W ∧
    ∃ hφ : t ∈ φ.times,
      ∀ y' ∈ W, c y' = φ.toSpaceTime (χ y', ⟨t, hφ⟩) ∧
        ∀ e₁ e₂ : TangentSpace (𝓡 m) y',
          (φ.metric t).inner (χ y') (mfderiv (𝓡 m) (𝓡 φ.dim) χ y' e₁)
            (mfderiv (𝓡 m) (𝓡 φ.dim) χ y' e₂) = g.inner y' e₁ e₂
  /-- The image of `U` lies in `S`. -/
  image_subset : ((↑) : F.regularPart → F.SpaceTime) ⁻¹' (c '' U) ⊆ S

attribute [instance] SliceChartTransfer.top SliceChartTransfer.charted SliceChartTransfer.smooth
  SliceChartTransfer.t2 SliceChartTransfer.sigma

omit [FiniteDimensional ℝ E] [∀ k, T2Space (N k)] [∀ k, SigmaCompactSpace (N k)] in
/-- **The source volume is at most the slice volume of `S`**: `|K|_g ≤ |U|_g ≤ |c(U)|_{g_t} ≤
|S|_{g_t}`, by `volume_le_regularPartSpacetime_sliceVolume_of_chartwise_isometry`. -/
theorem SliceChartTransfer.volume_le {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : ℝ} {S : Set F.regularPart} {m : ℕ} {h : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (N k)}
    {B : ∀ k, Set (N k)} (T : SliceChartTransfer.{u, uE, uN, uM} F t S m h B) :
    letI : MeasurableSpace T.M := borel T.M
    riemannianVolumeMeasure (𝓡 m) T.M T.g T.K ≤
      (F.regularPartSpacetime hI hIn hcompat).sliceVolume t S := by
  let _ : MeasurableSpace T.M := borel T.M
  calc riemannianVolumeMeasure (𝓡 m) T.M T.g T.K
      ≤ riemannianVolumeMeasure (𝓡 m) T.M T.g T.U := measure_mono T.subset
    _ ≤ (F.regularPartSpacetime hI hIn hcompat).sliceVolume t
          (((↑) : F.regularPart → F.SpaceTime) ⁻¹' (T.c '' T.U)) :=
        volume_le_regularPartSpacetime_sliceVolume_of_chartwise_isometry hI hIn hcompat T.g
          T.isOpen T.injOn T.regular T.chart
    _ ≤ _ := RicciFlowSpacetime.sliceVolume_mono T.image_subset

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: the row balls transfer from a chart neighbourhood in `ℛ_t`** (Bamler III,
l.4862–4864, with `Lem_tdrrm` (a), (g) and Bamler II, Theorem 9.31). Under `ℛ ⊆ ℛ*` and the
hypotheses of `Thm1560RowBallChartTransferStatement`, there is `SliceChartTransfer` data of
dimension `dim E` for the row balls `B_{g_{𝔱aₖ}}(aₖ, ρ)` with image in `S = B(q, ρ')`.

*Why true.* Fix `ρ < ρ₁ < ρ'`. By `Lem_tdrrm` (a) the limit curvature radius at `q` is `≥ θ`, so
by `Lem_tdrrm` (g) `K = B̄(q, ρ₁)` (intrinsic distance of `ℛ_t`, `ρ₁ < θ/2`) is compact in
`ℛ_t`, and has an unscathed product neighbourhood in `ℛ` with `|Rm| ≤ 4θ⁻²`. Take for `M` an
open neighbourhood of `K` in the slice manifold of `ℛ_t` (its charts are regular charts at time
`t`, of dimension `dim E` by `ℛ ⊆ ℛ*` and Theorem 9.21 (a)), inside that product neighbourhood
and inside `B(q, ρ')`, with `g = g_t`, `U = M` and `c` the inclusion; `c` is then injective and
chartwise the identity, hence an isometry. By `ℛ ⊆ ℛ*` and Theorem 9.31 there are
time-preserving diffeomorphisms `ψₖ` of the product neighbourhood onto open sets of the rows
(eventually; earlier indices get constant maps) with `ψₖ^* gₖ → g` in `C^∞`, and `aₖ = ψₖ(yₖ)`
with `yₖ → q`, `𝔱yₖ = 𝔱aₖ → t` (Theorem 9.21 (c)). Let `f k` be `ψₖ` after the time-`t`-to-`𝔱aₖ`
flow of the product chart. Then `lipschitz` holds since `f k ^* g_{𝔱aₖ} → g_t` uniformly near
`K` and near-minimizing `g_t`-curves between nearby points stay local, and `nest` holds since a
`g_{𝔱aₖ}`-curve from `aₖ` of length `< ρ` pulls back to a curve from `f k⁻¹(aₖ) → q` of
`g_t`-length `< (1 + o(1)) ρ < ρ₁` (continuity argument), which stays in `K`. No continuity of
kernels in time is used. -/
def Thm1560RowSliceChartTransferStatement : Prop :=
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
        Nonempty (SliceChartTransfer.{u, uE, u, u} R.flow t
          ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q ρ') (Module.finrank ℝ E)
          (fun k => (Z (φ k)).shiftMetric (a k).time)
          (fun k => riemannianBallOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val ρ))

/-- **`Thm1560RowBallChartTransferStatement` over the slice-chart child**: the slice-chart data
bound the source volume by `|B(q, ρ')|` (`SliceChartTransfer.volume_le`), and
`BallChartTransfer.ofEuclidean` reads the `ℝ^{dim E}`-modelled source in the model `E`. -/
theorem thm1560RowBallChartTransfer_of_slice
    (hc : Thm1560RowSliceChartTransferStatement.{u} E) :
    Thm1560RowBallChartTransferStatement.{u} E := by
  intro hstar _ Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ ρ' hρ hρθ hρρ' hρ' hev
  obtain ⟨T⟩ := hc hstar Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ ρ' hρ hρθ hρρ'
    hρ' hev
  exact BallChartTransfer.ofEuclidean T.g T.isCompact T.f T.lipschitz T.nest
    (T.volume_le hI hIn hcompat)

end RicciFlow.Bamler.Structure
