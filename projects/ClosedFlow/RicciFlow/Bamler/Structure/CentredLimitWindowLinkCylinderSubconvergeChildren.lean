/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkKernelFloorChildren

/-! # Children of (κ1b-2-i-b-1) `CentredLimitWindowLinkCylinderSubconvergeStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131; Bamler II,
arXiv:2008.09298v2, Theorem 9.24 (`SYNConvParabNbhd`, journal; `thm924`) and Theorem 9.31
(smooth convergence on `ℛ`, `Thm_conv_parab_nbhd` l.6202). The frozen child
`CentredLimitWindowLinkCylinderSubconvergeStatement` (`CentredLimitWindowLinkKernelFloorChildren`)
is closed in `CentredLimitWindowLinkCylinderSubconvergeProof.lean` over the two children below.
Notation as there: `xₙ = Lc.chart n x` and `T = Tₙ` the row time.

## The children

* `CentredLimitWindowLinkWorldlineConvergeStatement` (link-worldline convergence). Let the chart
  points `(xₙ, T - 5/8)` converge within `C` along `κ₁` to `x` (the hypothesis `hreach` of the
  parent), and let `c'` be a regular chart over `[-5/8, -1/2]` whose worldline through `b` passes
  through `x` at time `-5/8` (the chart of `WindowFiberLink`). Then for every subsequence `ν` and
  times `sₖ ∈ [-5/8, -1/2]` with `sₖ → s∞ ∈ c'.times`, the points `(x_{κ₁ (ν k)}, T + sₖ)`
  converge within `C`, along `κ₁ ∘ ν`, to the worldline point `c'(b, s∞)`.
* `CentredLimitWindowCylinderCaptureStatement` (cylinder capture). Row points `(xₖ, T + sₖ)` with
  `sₖ ∈ [-5/8, -1/2]`, converging within `C` along `σ` to a point of `ℛ`, with an eventual
  curvature-radius floor `r_Rm(xₖ, T + sₖ) ≥ r` at those row points: for every choice of
  cylinder points `w'ₖ ∈ B_{T+sₖ}(xₖ, r/2)` at times `s'ₖ ∈ [T + sₖ - (r/2)², T + sₖ]`, a further
  subsequence of `(w'ₖ, s'ₖ - T)` converges within `C` to a point of `ℛ`.

## Why true

*Child 1.* Theorem 9.31(a), (c): on `ℛ` there are `∂_t`-preserving diffeomorphisms `Ψₖ` from an
exhaustion of `ℛ` into the rows, time-preserving up to the shift by `T`, with `Ψₖ^* gₖ → g`
locally smoothly and convergence within `C` of `Ψₖ(y)` to `y` locally uniformly on `ℛ`. The
compact worldline segment `c'(b, [-5/8, -1/2])` lies in `ℛ`. By `hreach`, `Ψₖ⁻¹(xₙ, T - 5/8) → x =
c'(b, -5/8)`, and `xₙ` is a static point of the classical row flow, so `(xₙ, T + s)` is the image
under `Ψₖ` of the `∂_t`-worldline of `Ψₖ⁻¹(xₙ, T - 5/8)`, which stays in the chart for `k` large
and converges uniformly in `s ∈ [-5/8, -1/2]` to `c'(b, s)`. With `sₖ → s∞` the points converge
to `c'(b, s∞)`. Slab times: `hreach` puts `-5/8` in every row slab `[shiftStart, 0]`, so all of
`[-5/8, -1/2]` is a slab time at every index.

*Child 2.* `r_Rm ≥ r` at `(xₖ, T + sₖ)` bounds `|Rm| ≤ r⁻²` on `P(xₖ; r)`; the cylinder over
`B_{T+sₖ}(xₖ, r/2)` with time lag `(r/2)²` lies inside, and its points have `r_Rm ≥ c r` (metric
distortion over a time `≤ r²/4` under `|Rm| ≤ r⁻²`). A finite chain (length depending only on
`r`, `n`) of `thm924` neighbourhoods `P°(·; ρ/2, -(ρ/2)²)` at a fixed scale `ρ ≍ r` joins
`(xₖ, T + sₖ)` to `(w'ₖ, s'ₖ)`, spatially along a minimizing geodesic at time `T + sₖ` and then
backward in time; the row hypotheses of `thm924` at each link are exactly
`selbr_window_rows_thm924` fed by the curvature-radius floor of the chain point (only backward
neighbourhoods are used, since all times lie in `[-7/8, -1/2]`). Each link of the chain
converges, after a subsequence, within `C` to a point of `ℛ* ⊆ ℛ` (`limitRowRegularStar`) by
Theorem 9.31(c) on the unscathed limit neighbourhood. The slab start `-(1/2 + δ⁻¹) → -∞`, so
after discarding finitely many indices the shifted times `s'ₖ - T ≥ -7/8` are slab times.

## Refutation pass

* **Not vacuous.** Static flat rows `ℝ² × T²` with identity slice charts: all hypotheses hold,
  and both conclusions hold with the obvious limits (static flat limit, entirely regular).
* **Child 1 times.** `sₖ`, `s∞` range in `[-5/8, -1/2]`, inside the link chart's time set; the
  limit time is `s∞`, not a time of the pole.
* **Child 2 indexing.** The conclusion is along a further subsequence, which absorbs the early
  indices where the floor (only eventual) fails or `s'ₖ - T` is not yet a slab time.
* **Child 2 radius.** Only the floor at the row points `(xₖ, T + sₖ)` is assumed; the cylinder
  is half the curvature scale, so no forward-survival or endpoint floor is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (κ1b-2-i-b-1-1): link-worldline convergence** (Bamler II Theorem 9.31(a), (c)). If
the chart points `(xₙ, T - 5/8)` of `x` converge within `C` along `κ₁` to `x`, and the regular
chart `c'` over `[-5/8, -1/2]` passes through `x` at `(b, -5/8)`, then for every subsequence `ν`
and times `sₖ ∈ [-5/8, -1/2]` with `sₖ → s∞`, the points `(x_{κ₁ (ν k)}, T + sₖ)` converge within
`C` along `κ₁ ∘ ν` to the worldline point `c'(b, s∞)`.

*Refute verdict.* True; see the module docstring. -/
def CentredLimitWindowLinkWorldlineConvergeStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = 4)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)))
      (κ₁ : ℕ → ℕ), StrictMono κ₁ →
    ∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      CentredLimitPointsConverge C κ₁ (fun _ => -5 / 8) (fun n => Lc.chart (κ₁ n) x)
        (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime) →
    ∀ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₂ : (-5 / 8 : ℝ) ∈ c'.times),
      uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times →
      c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) =
        (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime) →
    ∀ ν : ℕ → ℕ, StrictMono ν → ∀ sq : ℕ → ℝ, (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) →
    ∀ (sinf : ℝ) (hs : sinf ∈ c'.times), Tendsto sq atTop (𝓝 sinf) →
      CentredLimitPointsConverge C (κ₁ ∘ ν) sq (fun k => Lc.chart (κ₁ (ν k)) x)
        (c'.toSpaceTime (b, ⟨sinf, hs⟩))

/-- **Child (κ1b-2-i-b-1-2): cylinder capture** (Bamler II Theorems 9.24 and 9.31(c)). Row
points `(xₖ, T + sₖ)`, `sₖ ∈ [-5/8, -1/2]`, converging within `C` along `σ` to `x∞ ∈ ℛ`, with an
eventual curvature-radius floor `r_Rm(xₖ, T + sₖ) ≥ r`, `0 < r ≤ 1`: every choice of cylinder
points `w'ₖ ∈ B_{T+sₖ}(xₖ, r/2)` at times `s'ₖ ∈ [T + sₖ - (r/2)², T + sₖ]` has a subsequence
`μ'` along which `(w'_{μ' k}, s'_{μ' k} - T)` converges within `C` to a point of `ℛ`.

*Refute verdict.* True; see the module docstring. -/
def CentredLimitWindowCylinderCaptureStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (xr : ∀ k, (X (φ (σ k))).data.M) (sq : ℕ → ℝ)
      (xinf : R.flow.SpaceTime), xinf ∈ R.flow.regularPart →
      (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ sq xr xinf →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal r ≤ curvatureRadius (X (φ (σ k))).data.S (xr k)
        ((h.limitRow Y hent (φ (σ k))).T + sq k)) →
    ∀ (s'q : ℕ → ℝ) (wq : ∀ k, (X (φ (σ k))).data.M),
      (∀ k, s'q k ∈ Icc ((h.limitRow Y hent (φ (σ k))).T + sq k - (r / 2) ^ 2)
        ((h.limitRow Y hent (φ (σ k))).T + sq k)) →
      (∀ k, wq k ∈ riemannianBallOf ((X (φ (σ k))).data.S.base.metric
        ((h.limitRow Y hent (φ (σ k))).T + sq k)) (xr k) (r / 2)) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf : R.flow.SpaceTime, yinf ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ')
          (fun k => s'q (μ' k) - (h.limitRow Y hent (φ (σ (μ' k)))).T)
          (fun k => wq (μ' k)) yinf

end RicciFlow.Bamler.Structure
