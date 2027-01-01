/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastLinearCoordinatesGenSplit
import RicciFlow.Bamler.Structure.CentredForwardJointJetBoundsGenProof
import RicciFlow.Bamler.Structure.HLimGenChartsInitialGeometry

/-! # The jet bounds at the past slice, in dimension `n` (child A2a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7129, interior parabolic estimates). Job J69, part 2.

This file proves child A2a of `CentredPastLinearCoordinatesGenSplit.lean`,
`CentredPastSliceJetBoundsStatementGen E n`, for every `n`: `centredPastSliceJetBoundsGen`.
It is the proof of `centredPastSliceJetBounds_of_children` (`CentredFlatCoreJetBoundsProof.lean`,
with `pastChartCoord_eventually_contDiffOn`) with `Fin 4` replaced by `Fin n` and `Fin 2` by
`Fin (n - 2)`, over the proved Gen pieces

* `forwardFlatChartsGen` (pseudolocality: flat convergence on `[-1/8, 1/8]`);
* `centredChartImageL2BoundGen` (the local `L²` bound on chart images);
* `centredWindowCoordGen_uniformlySmooth` (job J59) with W `flatWindowChartMetricWindowGen`
  (job J55): the window estimate, used with `c = -1/16`, `η = 1/32`, at the slice `σ = 0`.

The premise `2 ≤ n` is used for `forwardFlatChartsGen`; `WorkingAssumptionStatement E 2` is
not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smoothness at the past slice, in dimension `n`**: the chart coordinates at `T - 1/16` are
eventually smooth on every ball (port of `pastChartCoord_eventually_contDiffOn`). -/
theorem pastChartCoordGen_eventually_contDiffOn {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {T t₀ : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin k) (Fin k) ℝ} {φ : ℕ → ℕ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M}
    (hT : ∀ i, t₀ i ≤ T i - 100)
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (hch : CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ)
    (j : Fin k) (ρ : ℝ) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (pastChartCoordGen B y T p φ χ i j) (Metric.ball 0 ρ) := by
  filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)] with i hi
  have hs := (centredCoordsGen_smooth_heat (B := B) (p := p) (φ := φ) hy hheat i j).1
  have hg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun x => (T (φ i) - 1 / 16, χ i x)) (U i) :=
    contMDiffOn_const.prodMk (hch.2.2 i).1
  have hc := hs.comp hg (fun x _ => ⟨⟨by linarith [hT (φ i)], by linarith⟩, mem_univ _⟩)
  exact (hc.mono (Metric.ball_subset_closedBall.trans hi)).contDiffOn

/-- **Child A2a (Gen), proved for every `n`: jet bounds at the past slice.** Smoothness is
proved directly. For the bounds, `forwardFlatChartsGen` gives flat convergence on
`[-1/8, 1/8]` for the same charts; the window estimate with `c = -1/16`, `η = 1/32` and the
slice `σ = 0` (`norm_iteratedFDeriv_slice_le`) bound every derivative at the past slice. Port
of `centredPastSliceJetBounds_of_children`. -/
theorem centredPastSliceJetBoundsGen (n : ℕ) : CentredPastSliceJetBoundsStatementGen.{u} E n := by
  intro hdim hn _hWA A X y s p B δ D hrows φ hφ U χ hreg hflat N j
  have hT : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 :=
    fun i => splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  refine ⟨pastChartCoordGen_eventually_contDiffOn (T := s) hT hrows.smooth hrows.heat hreg j
    (N + 2), fun k => ?_⟩
  have hreg3 : ∀ i, Icc (s (φ i) - 3) (s (φ i) + 3) ⊆ (X (φ i)).domain.regular :=
    fun i t ht => hrows.regular (φ i) ⟨by linarith [hT (φ i), ht.1], by linarith [ht.2]⟩
  have hflat2 := (forwardFlatChartsGen n hdim hn (fun i => X (φ i)) (fun i => s (φ i))
    (fun i => p (φ i)) U χ hreg3 hreg hflat).1
  have hL2' := centredChartImageL2BoundGen n (fiberFloorGen (n - 2)) hdim A X y s p B δ D hrows
    φ hφ U χ hreg hflat2
  have hU := centredWindowCoordGen_uniformlySmooth (T := s) (c := -1 / 16) (η := 1 / 32)
    (ρ := N + 2) (flatWindowChartMetricWindowGen n) hdim hT hrows.regular hrows.smooth
    hrows.heat hreg hflat2 j (fun ρ => hL2' ρ j) (by norm_num) (by norm_num) (by norm_num)
  have hQ : ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1) ⊆
      Ioo (-(1 / 32) : ℝ) (1 / 32) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2) := by
    rintro ⟨σ, x⟩ ⟨hσ, hx⟩
    rw [mem_singleton_iff] at hσ
    refine ⟨⟨by rw [hσ]; norm_num, by rw [hσ]; norm_num⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  obtain ⟨C, hC⟩ := hU.2 _ (isCompact_singleton.prod (isCompact_closedBall _ _)) hQ k
  refine ⟨C, ?_⟩
  filter_upwards [hU.1, hC] with i hi hiC x hx
  have hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2) := by
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hs := norm_iteratedFDeriv_slice_le Metric.isOpen_ball (by norm_num : (0 : ℝ) < 1 / 32)
    hi hxb k
  have hfun : pastChartCoordGen B y s p φ χ i j =
      fun x => centredWindowCoordGen B y s p φ χ (-1 / 16) i j (0, x) := by
    funext x
    have e : s (φ i) - 1 / 16 = s (φ i) + -1 / 16 + 0 := by ring
    simp only [pastChartCoordGen, centredWindowCoordGen]
    rw [e]
  rw [hfun]
  exact hs.trans (hiC (0, x) ⟨rfl, hx⟩)

end RicciFlow.Bamler.Structure
