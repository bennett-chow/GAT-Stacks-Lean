/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginGenSplit
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper

/-! # (κ1-Gen) time constancy along window links in dimension `n`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 and 7140–7143
(`Lem_conv_P_star`, `Thm_limit_from_strong_splitting`); Bamler II, arXiv:2008.09298v2,
Theorems 9.24 and 9.31(b),(c). Target: `CentredLimitWindowFiberConstancyStatementGen E n`
(`CentredLimitWindowFiberOriginGenSplit.lean`, job J93).

## The `n = 4` model and its port

The `n = 4` tree (`CentredLimitWindowFiberConstancyStatement`) is closed by
`centredLimitWindowFiberConstancy_of_children` (`CentredLimitWindowFiberConstancyChildren.lean:216`)
over (κ1a) transport (proved, `centredLimitWindowLinkTransport`,
`CentredLimitWindowLinkTransportProof.lean:57`) and (κ1b) drift, and (κ1b) by
`centredLimitWindowLinkDrift_of_children` (`CentredLimitWindowLinkDriftChildren.lean:237`) over
(κ1b-1) time Lipschitz (proved) and (κ1b-2) early drift, which rests through a chain of proved
closers on the single open S1 leaf 17 `CentredLimitWindowLinkStepCaptureStatement`
(`CentredLimitWindowCylinderFloorCaptureProof.lean:115`).

Here every statement is the `n = 4` text with the dimension-`n` vocabulary of J82/J93
(`CentredSplitRowsGen n (fiberFloorGen (n - 2))`, `pastLimitRow`, `centredPoleCoordsGen`,
`windowSliceComponentGen`, `WindowFiberLinkGen`, `Fin (n - 2)`).

* (κ1a-Gen) `CentredLimitWindowLinkTransportStatementGen`: PROVED here
  (`centredLimitWindowLinkTransportGen`, port of the `n = 4` proof; it reuses the dimension-free
  `limitRowWorldlineForwardTransport` unchanged).
* (κ1b-Gen) `CentredLimitWindowLinkDriftStatementGen`: closed here over (κ1b-1-Gen) and
  (κ1b-2-Gen) (`centredLimitWindowLinkDriftGen_of_children`, port of the `n = 4` closer).
* `centredLimitWindowFiberConstancyGen_of_children`: (κ1-Gen) over (κ1a-Gen) and (κ1b-Gen).
* `centredLimitWindowFiberConstancyGen_of_openChildren`: (κ1-Gen) over the three open children
  (κ1b-1-Gen) `CentredLimitWindowLinkTimeLipschitzStatementGen` (port child),
  (κ1b-2-P-Gen) `CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen` (port child: the
  proved `n = 4` chain from leaf 17 to (κ1b-2)) and the mathematical leaf
  (17-Gen) `CentredLimitWindowLinkStepCaptureStatementGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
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

/-! ## The children -/

/-- **Child (κ1a-Gen): forward transport of the chart points along a link** (Bamler II Theorem
9.31(b),(c)). The binders of (κ1-Gen). If `x ∈ S` is linked to `q' ∈ c`, the row points
`Lc.chart j x` at the shifted time `-1/2` converge within `C`, along `κ ∘ κ'`, to
`c(q', -1/2)`. Port of `CentredLimitWindowLinkTransportStatement`
(`CentredLimitWindowFiberConstancyChildren.lean:59`, proved at `n = 4`); proved below for every
`n`. -/
def CentredLimitWindowLinkTransportStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    ∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
          (fun j => Lc.chart ((κ ∘ κ') j) x) (c.toSpaceTime (q', ⟨-1 / 2, hq⟩))


/-- **Child (κ1b-Gen): the drift of the coordinates along a link vanishes** (Bamler III lines
7127–7131). The binders of (κ1-Gen). If `x ∈ S` is linked to `q' ∈ c`, the rows' normalized
coordinates at `Lc.chart j x` at the row times `sⱼ = T - 1/2` and `T - 5/8` differ by `o(1)`
along `κ ∘ κ' ∘ ψ`. Port of `CentredLimitWindowLinkDriftStatement`
(`CentredLimitWindowFiberConstancyChildren.lean:139`, open at `n = 4` only through leaf 17);
closed below over (κ1b-1-Gen) and (κ1b-2-Gen). -/
def CentredLimitWindowLinkDriftStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    ∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
        ∀ a, Tendsto (fun j =>
          centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
              (s (φ ((κ ∘ κ' ∘ ψ) j))) (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) -
            centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + -5 / 8)
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)) atTop (𝓝 0)


/-- **Child (κ1b-1-Gen), port child: the coordinates along a link are uniformly Lipschitz in time
up to the pole time** (Bamler III Prop 12.21, `Lem_conv_P_star`; Bamler II 9.31). The binders of
(κ1-Gen). There is `K` with, eventually, `|uⱼ(τ) - uⱼ(τ')| ≤ K |τ - τ'|` for
`τ, τ' ∈ [-5/8, -1/2]`.

*Why true.* `∂_τ uⱼ = (Bⱼ Δyⱼ)_a` at the fixed point `Lc.chart j x`; these points follow the
link worldline, a compact subset of `ℛ`, where the rows have a curvature-radius floor and the
coordinates are locally bounded, so interior parabolic estimates bound `|∇²yⱼ|` uniformly. No
step uses `n = 4`: the coordinate index ranges over `Fin (n - 2)` and the interior estimate is
stated for `2 ≤ finrank E`.
*`n = 4` counterpart:* `CentredLimitWindowLinkTimeLipschitzStatement`
(`CentredLimitWindowLinkDriftChildren.lean:66`), PROVED by
`centredLimitWindowLinkTimeLipschitz_of_scaleSup`
(`CentredLimitWindowLinkTimeLipschitzProof.lean:418`)
over RmScale (`CentredLimitWindowLinkRmScaleProof.lean`) and CoordSupScale
(`CentredLimitWindowLinkCoordSupScaleProof.lean`, `…CoordSupScaleChildren.lean`).
*Size.* About 1400 lines at `n = 4` over four files; split by file before porting. -/
def CentredLimitWindowLinkTimeLipschitzStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    ∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
        ∀ a, ∃ K : ℝ, ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          ∀ τ' ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          |centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ) (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) -
            centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ')
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)| ≤ K * |τ - τ'|


/-- **(κ1b-2-Gen): the drift vanishes strictly before the pole time** (Bamler III lines
7127–7131, `∇²y∞ = 0` and `∂_t y∞ = 0` on `ℛ_{(-∞,-1/2)}`). The binders of (κ1-Gen). For
`ε ∈ (0, 1/8)`, `uⱼ(-1/2 - ε) - uⱼ(-5/8) → 0`. Port of
`CentredLimitWindowLinkEarlyDriftStatement` (`CentredLimitWindowLinkDriftChildren.lean:160`,
open at `n = 4` only through leaf 17). Reached here through the port child (κ1b-2-P-Gen). -/
def CentredLimitWindowLinkEarlyDriftStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    ∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
        ∀ a, ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → Tendsto (fun j =>
          centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + (-1 / 2 - ε))
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) -
            centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + -5 / 8)
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)) atTop (𝓝 0)


/-- **Child (17-Gen), the open mathematical leaf: one link of the cylinder chain** (Bamler II,
arXiv:2008.09298v2, Theorem 9.24 `Thm_conv_parab_nbhd` l.6202 and Theorem 9.31(c); used for
Bamler III lines 7127–7131). Row points `aₖ` at shifted times `uₖ ∈ [-7/8, -1/2]` converging
within `C` along `σ`, with `r_Rm(aₖ, T + uₖ) ≥ ρ` eventually, `0 < ρ ≤ 1`; row points `bₖ` with
`d_{T+uₖ}(aₖ, bₖ) < ρ/32` at shifted times `vₖ ∈ [uₖ - (ρ/32)², uₖ]`. Then a subsequence of
`(bₖ, vₖ)` converges within `C` to a point of `ℛ`.

*Why true.* `selbr_window_rows_thm924` at scale `ρ/8` (its radius hypothesis is the anchor
floor), Theorem 9.24 at `D = ρ/16` with the parabolic stage of capture radius `3ρ/64` and
backward window `ρ²/512 > (ρ/32)²`; Claim 9.24.1(b) at the limit offset of a subsequence, and
9.31(c) for the varying offsets. The limit lies in `P°(y; ρ/16, …) ⊆ ℛ* ⊆ ℛ`. Neither the
splitting coordinates nor the dimension enter: the statement mentions the rows only through
the limit rows `h.pastLimitRow`, and Theorem 9.24 holds in every dimension.
*Paper check at `n = 3`.* Rows `M³ × ℝ`-like with one splitting coordinate: the statement does
not involve the coordinate; Bamler II Theorem 9.24 is stated for all `n` (constants depend on
`n` and `Y`), so the anchor floor `ρ` gives a parabolic neighbourhood of size `≳ ρ` around the
anchor limit on which the convergence is smooth, and the targets at distance `< ρ/32`, backward
time `≤ (ρ/32)²` lie in it. At `n = 2` the same argument applies (no coordinates at all).
Not vacuous (static flat rows, identity charts).
*`n = 4` counterpart:* `CentredLimitWindowLinkStepCaptureStatement`
(`CentredLimitWindowCylinderFloorCaptureProof.lean:115`), OPEN (S1 leaf 17, refute verdict
true). -/
def CentredLimitWindowLinkStepCaptureStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a : ∀ k, (X (φ (σ k))).data.M) (uq : ℕ → ℝ)
      (yinf : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ uq a yinf →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (σ k))).data.S (a k)
        ((h.pastLimitRow Y hent (φ (σ k))).T + uq k)) →
    ∀ (vq : ℕ → ℝ) (b : ∀ k, (X (φ (σ k))).data.M),
      (∀ k, vq k ∈ Icc (uq k - (ρ / 32) ^ 2) (uq k)) →
      (∀ k, riemannianEDistOf ((X (φ (σ k))).data.S.base.metric
        ((h.pastLimitRow Y hent (φ (σ k))).T + uq k)) (a k) (b k) < ENNReal.ofReal (ρ / 32)) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf' : R.flow.SpaceTime, yinf' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => vq (μ' k)) (fun k => b (μ' k)) yinf'


/-- **Child (κ1b-2-P-Gen), port child: the proved `n = 4` chain from leaf 17 to the early
drift.** (17-Gen) implies (κ1b-2-Gen). Bamler III lines 7127–7131.

*Why true.* At `n = 4` this implication is proved by the chain
`centredLimitWindowLinkEarlyDrift_of_rateDecay` (`CentredLimitWindowLinkRateProof.lean:79`, with
the proved `centredLimitWindowLinkRate` :44) ←
`centredLimitWindowLinkRateDecay_of_floors` (`CentredLimitWindowLinkRateDecayProof.lean:161`, with
the proved `centredLimitWindowLinkBallVolume`, `CentredLimitWindowLinkBallVolumeProof.lean:174`) ←
`centredLimitWindowLinkKernelFloor_of_cylinderSubconverge`
(`CentredLimitWindowLinkKernelFloorProof.lean:255`) ←
`centredLimitWindowLinkCylinderSubconverge_of_capture`
(`CentredLimitWindowLinkWorldlineConvergeProof.lean:359`, with the proved
`centredLimitWindowLinkWorldlineConverge'` :186) ←
`centredLimitWindowCylinderCapture_of_floorCapture`
(`CentredLimitWindowCylinderCaptureProof.lean:158`)
← `centredLimitWindowCylinderFloorCapture_of_link`
(`CentredLimitWindowCylinderFloorCaptureProof.lean:145`). Each step reads the coordinates only
through `Fin 2`-indexed sums and the rows through their limit rows; the one dimension input,
the Hessian mean value bound (`LimitFromStrongSplittingHessianSmallDim`), is stated for
`2 ≤ finrank E`. *Size.* About 2400 lines at `n = 4`; split along the six closers above (one
Gen node statement per cut) before porting. -/
def CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredLimitWindowLinkStepCaptureStatementGen.{u} E n →
    CentredLimitWindowLinkEarlyDriftStatementGen.{u} E n

/-! ## (κ1a-Gen), proved -/

/-- A closed interval of chart times whose endpoints are relatively open chart times lies in the
relative interior of the chart interval (copy of the private `n = 4` helper). -/
private theorem wltg_Icc_subset_openTimes {I : Set ℝ} {F : MetricFlow.{u} I}
    (χ : F.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes)
    (hb : b ∈ χ.openTimes) : Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h1 ▸ ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h2 ▸ hb
  exact ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hsub)⟩

/-- Every limit row starts at or below `-1`. -/
private theorem wltg_shiftStart_le {Y : ℝ} (Z : LimitRow.{u} E Y) : Z.shiftStart ≤ -1 := by
  have h0 := Z.tolerance_mem.1
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ h0).2 Z.tolerance_mem.2.le
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- **(κ1a-Gen), proved for every `n`** (port of `centredLimitWindowLinkTransport`). Both ends of
the link worldline are regular, so `[-5/8, -1/2]` consists of interior chart times of the link
chart, and the dimension-free `limitRowWorldlineForwardTransport` carries the reach at `-5/8`
to `c(q', -1/2)`. -/
theorem centredLimitWindowLinkTransportGen (n : ℕ) :
    CentredLimitWindowLinkTransportStatementGen.{u} E n := by
  intro _ _ _ _ _ A X y s p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ _ yS _ _ _ Φ _ _ _ _ x q' hl
  obtain ⟨c', b, h₁, h₂, hI, h12, h58⟩ := hl
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ ((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI
  have hO : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.openTimes :=
    wltg_Icc_subset_openTimes c' hIcc ho58 ho12
  have hint' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
    intro t ht
    have hR : R.times ∈ 𝓝 t := by
      rw [hlim.2.1]
      exact Iic_mem_nhds (by linarith [ht.2])
    have h := (hO ht).2
    rw [nhdsWithin_eq_nhds.2 hR] at h
    exact mem_interior_iff_mem_nhds.2 h
  have hconv := hreach x
  rw [← h58] at hconv
  have htr := limitRowWorldlineForwardTransport Y (h.pastLimitRow Y hent)
    (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim (κ ∘ κ') (hκ.comp hκ')
    (fun j => Lc.chart ((κ ∘ κ') j) x) c' b (-5 / 8) (-1 / 2) h₂ h₁ (by norm_num) hint'
    (fun j => (wltg_shiftStart_le _).trans (by norm_num)) hconv
  rw [h12] at htr
  exact htr

/-! ## The assemblies -/

/-- **(κ1b-Gen) over (κ1b-1-Gen) and (κ1b-2-Gen)** (port of
`centredLimitWindowLinkDrift_of_children`). For `η > 0` take
`ε = min (1/16) (η / (2 (|K| + 1)))`; eventually the early drift is `< η/2` and the last piece is
`≤ K ε < η/2`. -/
theorem centredLimitWindowLinkDriftGen_of_children {n : ℕ}
    (h1 : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n)
    (h2 : CentredLimitWindowLinkEarlyDriftStatementGen.{u} E n) :
    CentredLimitWindowLinkDriftStatementGen.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  obtain ⟨K, hK⟩ := h1 hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  have hE := h2 hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  set u : ℕ → ℝ → ℝ := fun j τ =>
    centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
      ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ) (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) with hu
  have ht : ∀ j, s (φ ((κ ∘ κ' ∘ ψ) j)) =
      (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + -1 / 2 := fun j => by
    change _ = s (φ ((κ ∘ κ' ∘ ψ) j)) + 1 / 2 + -1 / 2
    ring
  have hmain : Tendsto (fun j => u j (-1 / 2) - u j (-5 / 8)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε : ℝ := min (1 / 16) (η / (2 * (|K| + 1))) with hεdef
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
    have hε1 : ε < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεK : |K| * ε < η / 2 := by
      have h3 : ε ≤ η / (2 * (|K| + 1)) := min_le_right _ _
      have h4 : |K| * ε ≤ |K| * (η / (2 * (|K| + 1))) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg K)
      have h5 : |K| * (η / (2 * (|K| + 1))) < η / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg K]
      linarith
    have hE' := (Metric.tendsto_nhds.1 (hE ε hε0 hε1)) (η / 2) (by linarith)
    filter_upwards [hE', hK] with j hj hKj
    rw [Real.dist_eq, sub_zero] at hj ⊢
    have hs1 : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
    have hs2 : (-1 / 2 - ε : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by linarith, by linarith⟩
    have hl1 := hKj _ hs1 _ hs2
    have hab : |(-1 / 2 : ℝ) - (-1 / 2 - ε)| = ε := by
      rw [show (-1 / 2 : ℝ) - (-1 / 2 - ε) = ε by ring, abs_of_pos hε0]
    rw [hab] at hl1
    have hKε : K * ε ≤ |K| * ε := mul_le_mul_of_nonneg_right (le_abs_self K) hε0.le
    have htri : |u j (-1 / 2) - u j (-5 / 8)| ≤
        |u j (-1 / 2) - u j (-1 / 2 - ε)| + |u j (-1 / 2 - ε) - u j (-5 / 8)| := by
      rw [show u j (-1 / 2) - u j (-5 / 8) =
        (u j (-1 / 2) - u j (-1 / 2 - ε)) + (u j (-1 / 2 - ε) - u j (-5 / 8)) by ring]
      exact abs_add_le _ _
    have hj' : |u j (-1 / 2 - ε) - u j (-5 / 8)| < η / 2 := hj
    linarith
  refine hmain.congr fun j => ?_
  simp only [hu]
  rw [← ht]

/-- **(κ1-Gen) over (κ1a-Gen) and (κ1b-Gen)** (port of
`centredLimitWindowFiberConstancy_of_children`). `htie` applied to the transported chart points
(κ1a-Gen) gives the coordinates at `T - 1/2` tending to `yinf(q')`; the coordinate limit gives
them at `T - 5/8` tending to `ȳ(x)`; their difference tends to `0` (κ1b-Gen). -/
theorem centredLimitWindowFiberConstancyGen_of_children {n : ℕ}
    (ha : CentredLimitWindowLinkTransportStatementGen.{u} E n)
    (hb : CentredLimitWindowLinkDriftStatementGen.{u} E n) :
    CentredLimitWindowFiberConstancyStatementGen.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  have htr := ha hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
    hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
    hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl
  have hdr := hb hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
    hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
    hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  have h1 := (htie q' (fun j => Lc.chart ((κ ∘ κ') j) x) htr a).comp hψ.tendsto_atTop
  have h2 := hcl.tendsto_at a x
  have h3 : Tendsto (fun j =>
      centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
          (s (φ ((κ ∘ κ' ∘ ψ) j))) (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) -
        centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
          ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + -5 / 8)
          (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)) atTop (𝓝 (yinf a q' - yS a x)) :=
    h1.sub h2
  exact (sub_eq_zero.1 (tendsto_nhds_unique h3 hdr)).symm

/-- **(κ1-Gen) over its open children**: (κ1b-1-Gen) time Lipschitz (port child), (κ1b-2-P-Gen)
the `n = 4` chain from leaf 17 to the early drift (port child) and (17-Gen) one link of the
cylinder chain (the open mathematical leaf). (κ1a-Gen) is proved. -/
theorem centredLimitWindowFiberConstancyGen_of_openChildren {n : ℕ}
    (hlip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n)
    (hport : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n)
    (hstep : CentredLimitWindowLinkStepCaptureStatementGen.{u} E n) :
    CentredLimitWindowFiberConstancyStatementGen.{u} E n :=
  centredLimitWindowFiberConstancyGen_of_children (centredLimitWindowLinkTransportGen n)
    (centredLimitWindowLinkDriftGen_of_children hlip (hport hstep))

end RicciFlow.Bamler.Structure
