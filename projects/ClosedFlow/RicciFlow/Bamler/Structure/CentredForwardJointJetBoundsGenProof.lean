/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardCoordinatesGenSplit
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof
import RicciFlow.Bamler.Structure.ChartCoresAssembly
import RicciFlow.Bamler.Structure.FlatWindowChartMetricWindowGenProof

/-! # The joint jet bounds of the centred coordinates, in dimension `n` (C1a over W)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7129 and 7147; `Lem_splitting_map_HE_control_beyond`, line 6454). Job J59.

This file proves child C1a of `CentredForwardCoordinatesGenSplit.lean`,
`CentredForwardJointJetBoundsStatementGen E n Φ`, for every `n` and every floor pack `Φ`, over
the split point W `FlatWindowChartMetricWindowStatementGen E n` (the chart metric hypotheses of
the interior core from flat window convergence): `centredForwardJointJetBoundsGen_of_window`.
With W proved (`flatWindowChartMetricWindowGen`, job J55) C1a holds outright:
`centredForwardJointJetBoundsGen`.

It is the proof of `centredForwardJointJetBounds_of_L2` (`CentredFlatCoreJetBoundsProof.lean`)
with `Fin 4` replaced by `Fin n`, `Fin 2` by `Fin (n - 2)` and `finrank E = 4` by
`finrank E = n`:

* `centredCoordsGen_smooth_heat`: the pole shift and constant matrix preserve smoothness and
  the heat equation (`centredLinearAction_smooth_heat` is stated for any number of
  coordinates);
* `forwardChartCoordGen_eventually_contDiffOn`: joint smoothness on `(-1/9, 1/9) × B(0, ρ)`;
* `centredWindowCoordGen_uniformlySmooth`: the window estimate from the proved interior core
  `parabolicInteriorChartBound` (stated for every chart dimension `d = finrank E`), W and the
  local `L²` bound;
* the `L²` input is the PROVED Gen row `centredChartImageL2BoundGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The centred coordinates (`k` components) on the window `T + c + σ`, read in charts from
`ℝⁿ` (dimension-`n` form of `centredWindowCoord`). -/
def centredWindowCoordGen {X : ℕ → ClosedUnitRicciSource.{u} E} {n k : ℕ}
    (B : ℕ → Matrix (Fin k) (Fin k) ℝ) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ) (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M)
    (c : ℝ) (i : ℕ) (j : Fin k) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  centredCoordsGen B y T p φ i j (T (φ i) + c + q.1) (χ i q.2)

section Coords
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
  {T t₀ : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin k) (Fin k) ℝ} {φ : ℕ → ℕ}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M}

/-- The centred coordinates (`k` components) of one row are smooth on the band and solve the
heat equation there (dimension-`n` form of `centredCoords_smooth_heat`). -/
theorem centredCoordsGen_smooth_heat
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (i : ℕ) (j : Fin k) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (centredCoordsGen B y T p φ i j))
        (Icc (t₀ (φ i)) (T (φ i) + 1) ×ˢ univ) ∧
      ∀ s ∈ Icc (t₀ (φ i)) (T (φ i) + 1), ∀ x,
        HasDerivWithinAt (fun s => centredCoordsGen B y T p φ i j s x)
          (sliceLaplacian (X (φ i)).data.S.base.metric s (centredCoordsGen B y T p φ i j s) x)
          (Icc (t₀ (φ i)) (T (φ i) + 1)) s := by
  obtain ⟨hs, hh⟩ := centredLinearAction_smooth_heat (X (φ i)).data.S.base.metric
    (Icc (t₀ (φ i)) (T (φ i) + 1)) (y (φ i)) (B (φ i)) (T (φ i)) (p (φ i)) (hy (φ i))
    (fun k t ht x => hheat (φ i) k t ht x)
  exact ⟨hs j, fun s hs' x => hh j s hs' x⟩

/-- **Joint smoothness on the two-sided window, in dimension `n`**: the chart coordinates as
functions of `(σ, x)` are eventually smooth on `(-1/9, 1/9) × B(0, ρ)`. -/
theorem forwardChartCoordGen_eventually_contDiffOn (hT : ∀ i, t₀ i ≤ T i - 100)
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (hch : CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ)
    (j : Fin k) (ρ : ℝ) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (forwardChartCoordGen B y T p φ χ i j)
      (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball 0 ρ) := by
  filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)] with i hi
  have hs := (centredCoordsGen_smooth_heat (B := B) (p := p) (φ := φ) hy hheat i j).1
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => χ i q.2)
      (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ U i) :=
    (hch.2.2 i).1.comp contDiff_snd.contMDiff.contMDiffOn (fun q hq => hq.2)
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (T (φ i) + q.1, χ i q.2))
      (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ U i) :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn.prodMk hχ
  have hc := hs.comp hg (fun q hq =>
    ⟨⟨by linarith [hT (φ i), hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩)
  exact (hc.mono (prod_mono subset_rfl (Metric.ball_subset_closedBall.trans hi))).contDiffOn

/-- **The window estimate, in dimension `n`, over W.** Under the band, the charts, flat
convergence on `[-1/8, 1/8]` and the local `L²` bounds, the chart coordinates on a window
`(c - η, c + η) ⊆ [-1/8, 1/8]` are eventually uniformly smooth on `(-η, η) × B(0, ρ)`
(`parabolicInteriorChartBound`, with the chart metric hypotheses from W). -/
theorem centredWindowCoordGen_uniformlySmooth (hW : FlatWindowChartMetricWindowStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n)
    (hT : ∀ i, t₀ i ≤ T i - 100)
    (hreg : ∀ i, Icc (t₀ i) (T i + 100) ⊆ (X i).domain.regular)
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (hch : CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ)
    (hflat : FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => T (φ i)) χ (-1 / 8) (1 / 8))
    (j : Fin k)
    (hL2 : ∀ ρ : ℝ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
      ∫⁻ x in χ i '' Metric.closedBall 0 ρ,
        ENNReal.ofReal (centredCoordsGen B y T p φ i j (T (φ i) + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric (T (φ i) + σ)) ≤ ENNReal.ofReal C)
    {c η ρ : ℝ} (hη : 0 < η) (hc1 : -1 / 8 ≤ c - η) (hc2 : c + η ≤ 1 / 8) :
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ)
      (fun i => centredWindowCoordGen B y T p φ χ c i j) := by
  have hreg' : ∀ i, Icc (T (φ i) - 1) (T (φ i) + 1) ⊆ (X (φ i)).domain.regular :=
    fun i s hs => hreg (φ i) ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  obtain ⟨hmet, hell⟩ := hW (fun i => X (φ i)) (fun i => T (φ i)) (fun i => p (φ i)) U χ
    (-1 / 8) (1 / 8) c η ρ hreg' hch hflat
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine parabolicInteriorChartBound E (fun i => (X (φ i)).data.M)
    (fun i => (X (φ i)).data.S.base.metric) (fun i => T (φ i) + c) η
    (fun i => centredCoordsGen B y T p φ i j) n χ (Metric.ball 0 ρ) hdim.symm Metric.isOpen_ball
    hη ?_ ?_ hmet hell ?_ ?_
  · filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)] with i hi
    exact (hch.2.2 i).1.mono (Metric.ball_subset_closedBall.trans hi)
  · intro K _ hK
    filter_upwards [hch.2.1 K hK] with i hi
    exact (hch.2.2 i).2.1.mono hi
  · refine Eventually.of_forall fun i => ?_
    obtain ⟨hs, hh⟩ := centredCoordsGen_smooth_heat (B := B) (p := p) (φ := φ) hy hheat i j
    have hsub : Ioo (T (φ i) + c - η) (T (φ i) + c + η) ⊆ Ioo (t₀ (φ i)) (T (φ i) + 1) :=
      fun s hs' => ⟨by linarith [hT (φ i), hs'.1], by linarith [hs'.2]⟩
    refine ⟨hs.mono (prod_mono (hsub.trans Ioo_subset_Icc_self) subset_rfl),
      fun σ hσ x => ?_⟩
    exact (hh σ (Ioo_subset_Icc_self (hsub hσ)) x).hasDerivAt
      (Icc_mem_nhds (hsub hσ).1 (hsub hσ).2)
  · intro K hKU _
    obtain ⟨C, hC⟩ := hL2 ρ
    refine ⟨C, hC.mono fun i hi σ hσ => ?_⟩
    have hσ' : c + σ ∈ Icc (-1 / 8 : ℝ) (1 / 8) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have e : T (φ i) + c + σ = T (φ i) + (c + σ) := by ring
    rw [e]
    exact (lintegral_mono_set (image_mono (hKU.trans Metric.ball_subset_closedBall))).trans
      (hi _ hσ')

end Coords

/-! ## C1a over W -/

/-- **`CentredForwardJointJetBoundsStatementGen` (C1a), over W, for every `n` and `Φ`.**
Smoothness is proved directly; the bounds are the window estimate with `c = 0`, `η = 1/9`, fed
with the proved Gen `L²` row `centredChartImageL2BoundGen`. Port of
`centredForwardJointJetBounds_of_L2`. -/
theorem centredForwardJointJetBoundsGen_of_window (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2))
    (hW : FlatWindowChartMetricWindowStatementGen.{u} E n) :
    CentredForwardJointJetBoundsStatementGen.{u} E n Φ := by
  intro hdim A X y s p B δ D hrows φ hφ U χ hreg hflat N j
  have hT : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 :=
    fun i => splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  refine ⟨forwardChartCoordGen_eventually_contDiffOn (T := s) hT hrows.smooth hrows.heat hreg j
    (N + 2), fun k => ?_⟩
  have hL2' := centredChartImageL2BoundGen n Φ hdim A X y s p B δ D hrows φ hφ U χ hreg hflat
  have hU := centredWindowCoordGen_uniformlySmooth (T := s) (c := 0)
    (η := 1 / 9) (ρ := N + 2) hW hdim hT hrows.regular hrows.smooth hrows.heat hreg hflat j
    (fun ρ => hL2' ρ j) (by norm_num) (by norm_num) (by norm_num)
  have hQ : Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1) ⊆
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2) := by
    rintro ⟨σ, x⟩ ⟨hσ, hx⟩
    refine ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hQ' : Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1) ⊆
      Ioo (-(1 / 9) : ℝ) (1 / 9) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2) := by
    convert hQ using 3
    norm_num
  obtain ⟨C, hC⟩ := hU.2 _ (isCompact_Icc.prod (isCompact_closedBall _ _)) hQ' k
  refine ⟨C, ?_⟩
  filter_upwards [hC] with i hiC q hq
  have hfun : forwardChartCoordGen B y s p φ χ i j =
      centredWindowCoordGen B y s p φ χ 0 i j := by
    funext q
    simp only [forwardChartCoordGen, centredWindowCoordGen, add_zero]
  rw [hfun]
  exact hiC q hq

/-- **`CentredForwardJointJetBoundsStatementGen` (C1a), proved for every `n` and `Φ`**: the
reduction `centredForwardJointJetBoundsGen_of_window` with W proved
(`flatWindowChartMetricWindowGen`). -/
theorem centredForwardJointJetBoundsGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    CentredForwardJointJetBoundsStatementGen.{u} E n Φ :=
  centredForwardJointJetBoundsGen_of_window n Φ (flatWindowChartMetricWindowGen n)

end RicciFlow.Bamler.Structure
