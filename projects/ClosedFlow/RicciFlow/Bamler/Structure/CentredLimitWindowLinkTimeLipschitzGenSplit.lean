/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberConstancyGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRmScaleProof

/-! # (κ1b-1-Gen), the time-Lipschitz bound along a window link in dimension `n`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 (`Lem_conv_P_star`) and
TeX l.6454 (`Lem_splitting_map_HE_control_beyond`); Bamler II Theorem 9.31; Bamler, Inventiones
2023, Lemma 9.15(b). Target: (κ1b-1-Gen) `CentredLimitWindowLinkTimeLipschitzStatementGen E n`
(`CentredLimitWindowFiberConstancyGenSplit.lean`).

## The `n = 4` model and its port

At `n = 4` the frozen (κ1b-1) `CentredLimitWindowLinkTimeLipschitzStatement` is proved by
`centredLimitWindowLinkTimeLipschitz` (`CentredLimitWindowLinkCoordSupScaleProof.lean`) through
`centredLimitWindowLinkTimeLipschitz_of_coordSup'`
(`CentredLimitWindowLinkCoordSupScaleChildren.lean`) over three proved pieces: (κ1b-1a) RmScale
(`centredLimitWindowLinkRmScale`, `CentredLimitWindowLinkRmScaleProof.lean`), (κ1b-1b′) CoordSup′ at
the curvature scale (`centredLimitWindowLinkCoordSup'`) and (κ1b-1c) the generic interior Laplacian
bound `caloricLaplacianInteriorBoundScale` (`CentredLimitWindowLinkTimeLipschitzProof.lean`). The
original fixed-scale (κ1b-1b) `CentredLimitWindowLinkCoordSupStatement` is off route (its proof
needs a variance bound at points with no curvature control), so the Gen split follows the
curvature-scale route.

* (κ1b-1a-Gen) `CentredLimitWindowLinkRmScaleStatementGen`: PROVED here
  (`centredLimitWindowLinkRmScaleGen`, port of `centredLimitWindowLinkRmScale`; the proof only
  touches the bare limit rows `h.pastLimitRow Y hent`).
* (κ1b-1b′-Gen) `CentredLimitWindowLinkCoordSupStatementGen'`: port child (`n = 4`:
  `CentredLimitWindowLinkCoordSupStatement'`, proved).
* (κ1b-1c) `caloricLaplacianInteriorBoundScale`: dimension-free (any `E`), reused unchanged.
* `centredLimitWindowLinkTimeLipschitzGen_of_scaleSup`: (κ1b-1-Gen) over (κ1b-1a-Gen) and
  (κ1b-1b′-Gen), the port of `centredLimitWindowLinkTimeLipschitz_of_coordSup'`
  (`h.limitRow ↦ h.pastLimitRow`, `(z m).time ↦ s m`, `h.start_add ↦ h.pastStartAdd`).
* `centredLimitWindowLinkTimeLipschitzGen_of_coordSup'`: (κ1b-1-Gen) over the single open port
  child (κ1b-1b′-Gen).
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

/-- **Child (κ1b-1a-Gen), port child: a curvature-radius scale along the link** (Bamler II
Theorem 9.31, `radius_lower`, (b) and (c)). The binders of (κ1-Gen). There is `ρ > 0` with
`r_Rm(xⱼ, Tⱼ + τ) ≥ ρ` for `τ ∈ [-5/8, -1/2]`, eventually, where `xⱼ = Lc.chart j x`.

*Why true.* As at `n = 4`: by the reach and the forward transport the points `(xⱼ, Tⱼ + τ)`
converge within `C` to the link worldline `c'(b, τ)`, a compact subset of `ℛ`; the rows'
curvature radii are bounded below along the glued maps there (`limitRowGlueRadiusFloorClosed`,
`limitRowImageWorldlineFloor_of_static`, both stated for bare `LimitRow`s of any dimension), and
the `1`-Lipschitz bound `curvatureRadius_le_add_riemannianEDistOf` moves the floor to `xⱼ`. No
step uses `n = 4`. Not vacuous (flat rows: `r_Rm = ⊤`).
*`n = 4` counterpart:* `CentredLimitWindowLinkRmScaleStatement`
(`CentredLimitWindowLinkTimeLipschitzProof.lean:73`), PROVED by `centredLimitWindowLinkRmScale`
(`CentredLimitWindowLinkRmScaleProof.lean:82`).
Proved below (`centredLimitWindowLinkRmScaleGen`). -/
def CentredLimitWindowLinkRmScaleStatementGen (E : Type uE) [NormedAddCommGroup E]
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
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          ENNReal.ofReal ρ ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S
            (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)
            ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)

/-- **Child (κ1b-1b′-Gen), port child: the coordinates along the link are bounded on the
curvature-scale cylinders** (Bamler III `Lem_splitting_map_HE_control_beyond`, TeX l.6454; HK
`Cor_P_sub_Pvar`(a)). The binders of (κ1-Gen). If `ρ ∈ (0, 1]` is eventually a floor
`r_Rm(xⱼ, Tⱼ + τ) ≥ ρ` on `τ ∈ [-5/8, -1/2]`, then for each `a` there is `K` with, eventually,
`|Yₐ(t, x')| ≤ K` for `t ∈ [Tⱼ + τ - ρ²/8, Tⱼ + τ]` and `d_{Tⱼ + τ}(xⱼ, x') ≤ ρ/4`, where
`Y = Bⱼ(yⱼ - yⱼ(pⱼ, sⱼ))`.

*Why true.* As at `n = 4`: the link segment lies in one `P*(pⱼ, sⱼ; Λ, 1/2, 1/2)`, the floor `ρ`
and the dimension-free `P*` transport at scale `ρ` (`closedUnitRicciSourcePStarScaleTransport`)
put the cylinder into `P*(xⱼ, Tⱼ + τ; A₀, ρ²/8, ρ²/8)`, the overlap containment puts it into
`P*(pⱼ, sⱼ; 2A₀ + Λ, 1/2, 1/2)`, where the `P*` coordinate bound bounds `|Y|`. The coordinate
index ranges over `Fin (n - 2)`; no step uses `n = 4`. Not vacuous (flat rows, linear `y`).
*`n = 4` counterpart:* `CentredLimitWindowLinkCoordSupStatement'`
(`CentredLimitWindowLinkCoordSupScaleChildren.lean:72`), PROVED by
`centredLimitWindowLinkCoordSup'` (`CentredLimitWindowLinkCoordSupScaleProof.lean:221`).
*Size.* About 300 lines (port of the `n = 4` proof). The port needs a dimension-`n` form of
`centredChartFamilyPStarRadius` (`CentredChartFamilyCoordSupClosed.lean:38`, stated for
`CentredPastRows`; the link segment's images lie in one `P*(pⱼ, sⱼ; Λ, 1/2, 1/2)`); the `P*`
transport `closedUnitRicciSourcePStarScaleTransport` is dimension-free and the row bound has the
proved port `ClosedUnitRicciSource.abs_centredCoord_le_pstarHalfGen`. -/
def CentredLimitWindowLinkCoordSupStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
          (∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
            ENNReal.ofReal ρ ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)) →
        ∀ a, ∃ K : ℝ, ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          ∀ t ∈ Icc ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ - ρ ^ 2 / 8)
            ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ),
          ∀ x' : (X (φ ((κ ∘ κ' ∘ ψ) j))).data.M,
          riemannianEDistOf ((X (φ ((κ ∘ κ' ∘ ψ) j))).data.S.base.metric
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ))
            (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) x' ≤ ENNReal.ofReal (ρ / 4) →
          |centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a t x'| ≤ K

/-- **(κ1b-1-Gen) over (κ1b-1a-Gen) and (κ1b-1b′-Gen)** (port of
`centredLimitWindowLinkTimeLipschitz_of_coordSup'`; (κ1b-1c) is the dimension-free
`caloricLaplacianInteriorBoundScale`). With `r = min ρ 1` (`ρ` from (a)), (b′) at scale `r` bounds
`Yₐ` on the cylinder of the interior estimate (c) at `T = Tⱼ + τ`, so
`|Δ Yₐ|(xⱼ, Tⱼ + τ) ≤ C K / r²`; `∂_τ Yₐ(Tⱼ + τ, xⱼ) = Δ Yₐ` (`CentredSplitRowsGen.heat`) and the
mean value inequality on `[-5/8, -1/2]` give the Lipschitz bound. -/
theorem centredLimitWindowLinkTimeLipschitzGen_of_scaleSup {n : ℕ}
    (hA : CentredLimitWindowLinkRmScaleStatementGen.{u} E n)
    (hB : CentredLimitWindowLinkCoordSupStatementGen'.{u} E n) :
    CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
    hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  obtain ⟨ρ, hρ0, hρev⟩ := hA hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl
  set r : ℝ := min ρ 1 with hrdef
  have hr0 : 0 < r := lt_min hρ0 one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrev : ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
      ENNReal.ofReal r ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S
        (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ) := by
    filter_upwards [hρev] with j hj τ hτ
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hj τ hτ)
  obtain ⟨K, hKev⟩ := hB hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl r hr0 hr1 hrev a
  obtain ⟨Cl, hCl⟩ := caloricLaplacianInteriorBoundScale (E := E)
  refine ⟨Cl * K / r ^ 2, ?_⟩
  filter_upwards [hrev, hKev] with j hj1 hj2 τ hτ τ' hτ'
  set m := φ ((κ ∘ κ' ∘ ψ) j) with hm
  set xj := Lc.chart ((κ ∘ κ' ∘ ψ) j) x with hxj
  have hT : (h.pastLimitRow Y hent m).T = s m + 1 / 2 := rfl
  set J := Icc (splittingStart (s m) (δ m) 1) (s m + 1) with hJ
  have hst := h.pastStartAdd m
  have hsmh := poleShifted_linearAction_smooth_heat (X m).data.S.base.metric J (y m) (B m)
    (s m) (p m) (h.smooth m) (fun i t ht x => h.heat m i t ht x)
  let Ya : ℝ → (X m).data.M → ℝ :=
    splittingLinearAction (B m) (poleShiftedCoordinates (y m) (s m) (p m)) a
  let f : ℝ → ℝ := fun σ => Ya ((h.pastLimitRow Y hent m).T + σ) xj
  have hmaps : MapsTo (fun σ : ℝ => (h.pastLimitRow Y hent m).T + σ)
      (Icc (-5 / 8 : ℝ) (-1 / 2)) J :=
    fun σ hσ => ⟨by rw [hT]; linarith [hσ.1], by rw [hT]; linarith [hσ.2]⟩
  have hderiv : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2), HasDerivWithinAt f
      (sliceLaplacian (X m).data.S.base.metric ((h.pastLimitRow Y hent m).T + σ)
        (Ya ((h.pastLimitRow Y hent m).T + σ)) xj) (Icc (-5 / 8 : ℝ) (-1 / 2)) σ := by
    intro σ hσ
    have h1 := hsmh.2 a _ (hmaps hσ) xj
    have h2 : HasDerivWithinAt (fun σ : ℝ => (h.pastLimitRow Y hent m).T + σ) 1
        (Icc (-5 / 8 : ℝ) (-1 / 2)) σ := ((hasDerivAt_id σ).const_add _).hasDerivWithinAt
    have h3 := h1.comp σ h2 hmaps
    rw [mul_one] at h3
    exact h3
  have hbound : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
      ‖sliceLaplacian (X m).data.S.base.metric ((h.pastLimitRow Y hent m).T + σ)
        (Ya ((h.pastLimitRow Y hent m).T + σ)) xj‖ ≤ Cl * K / r ^ 2 := by
    intro σ hσ
    rw [Real.norm_eq_abs]
    have hreg : Icc ((h.pastLimitRow Y hent m).T + σ - 1) ((h.pastLimitRow Y hent m).T + σ + 1) ⊆
        (X m).domain.regular := fun t ht =>
      h.regular m ⟨by rw [hT] at ht; linarith [ht.1, hσ.1], by rw [hT] at ht; linarith [ht.2, hσ.2]⟩
    exact hCl (X m).data.M (X m).domain (X m).data.S (X m).data.isSolution
      ((h.pastLimitRow Y hent m).T + σ) (splittingStart (s m) (δ m) 1) (s m + 1) K r xj
      Ya hr0 hr1 hreg (hj1 σ hσ) (by rw [hT]; linarith [hσ.1]) (by rw [hT]; linarith [hσ.2])
      (hsmh.1 a) (hsmh.2 a) (fun t ht x' hx' => hj2 σ hσ t ht x' hx')
  have hmv := (convex_Icc (-5 / 8 : ℝ) (-1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hτ' hτ
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv

/-! ## (κ1b-1a-Gen), proved: port of `centredLimitWindowLinkRmScale`

The `n = 4` proof (`CentredLimitWindowLinkRmScaleProof.lean:82`) uses only the bare limit rows
`h.limitRow Y hent`; here they are `h.pastLimitRow Y hent`, with
`pastLimitRow_tolerance_tendsto`. The three private helpers are copied with the prefix `wrsg_`. -/

section RmScaleGen

open DifferentialGeometry.Analysis.Parabolic Bamler.SmoothFlow
  Bamler.MetricFlow.SmoothConvergence

private theorem wrsg_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- A radius below the curvature radius of a time restriction is a curvature radius of the
unrestricted flow, once its time window lies in the restricted carrier. -/
private theorem wrsg_radius_of_restrict {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] {D D' : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (x : N) {t r : ℝ} (hr : 0 < r)
    (hsub : Icc (t - r ^ 2) (t + r ^ 2) ⊆ D'.carrier)
    (hlt : ENNReal.ofReal r < curvatureRadius (S.timeRestrict D') x t) :
    ENNReal.ofReal r ≤ curvatureRadius S x t := by
  have h := isCurvatureRadius_of_lt (S.timeRestrict D') hr hlt
  refine IsParabolicBoundRadius.le_radius ⟨hr, fun s _ hst y hy => h.2 s ?_ hst y hy⟩
  rw [abs_le] at hst
  exact hsub ⟨by linarith [hst.1], by linarith [hst.2]⟩

/-- The spatial `1`-Lipschitz bound in the form used: `ρ ≤ r_Rm(P)` and `d(P, x) < ρ/2` give
`ρ/2 ≤ r_Rm(x)`. -/
private theorem wrsg_half_le {a b d : ℝ≥0∞} {ρ : ℝ} (hρ : 0 < ρ) (ha : ENNReal.ofReal ρ ≤ a)
    (hab : a ≤ b + d) (hd : d < ENNReal.ofReal (ρ / 2)) : ENNReal.ofReal (ρ / 2) ≤ b := by
  by_contra hb
  rw [not_le] at hb
  have h := ENNReal.add_lt_add hb hd
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
  exact absurd (ha.trans hab) (not_le.2 h)

/-- **(κ1b-1a-Gen), proved** (port of `centredLimitWindowLinkRmScale`). The link segment
`c'(b, τ)`, `τ ∈ [-5/8, -1/2]`, is interior to the chart times; the glued maps `Dg` on the
window `(-13/8, 0)` give a curvature-radius floor `ρ` at the static points
`Pⱼ = Dg.map j (c'(b, -1/2))`; the reach and the forward static distortion keep
`d(Pⱼ, xⱼ) < ρ₁/2` at every `Tⱼ + τ`, and the `1`-Lipschitz bound moves the floor to `xⱼ`. -/
theorem centredLimitWindowLinkRmScaleGen (n : ℕ) :
    CentredLimitWindowLinkRmScaleStatementGen.{u} E n := by
  intro _ _ _ _ _ A X y s p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ hψ yS _ _ _ Φ _ _ _ _ x q' hl
  obtain ⟨c', b, h₁, h₂, hI', h12, h58⟩ := hl
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  -- the link interval is interior to the chart times (as in (κ1a))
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
    exact hI'
  have hint' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
    intro t ht
    have hRt : R.times ∈ 𝓝 t := by
      rw [hR]
      exact Iic_mem_nhds (by linarith [ht.2])
    have hot : t ∈ c'.openTimes := by
      rcases eq_or_lt_of_le ht.1 with e1 | e1
      · exact e1 ▸ ho58
      rcases eq_or_lt_of_le ht.2 with e2 | e2
      · exact e2 ▸ ho12
      exact ⟨hIcc ht, mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Icc_mem_nhds e1 e2) hIcc)⟩
    have hh := hot.2
    rw [nhdsWithin_eq_nhds.2 hRt] at hh
    exact mem_interior_iff_mem_nhds.2 hh
  -- glued maps on the window `(-13/8, 0)`
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-5 / 8 - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (-5 / 8 - 1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-5 / 8 - 1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hstar : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) (-1 / 2) →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.pastLimitRow Y hent) φ R C N (-5 / 8 - 1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
        (show s ∈ Ioo (-5 / 8 - 1) 0 from ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  -- the reach along `σ = κ ∘ κ' ∘ ψ`
  set σ : ℕ → ℕ := κ ∘ κ' ∘ ψ with hσdef
  have hσ : StrictMono σ := hκ.comp (hκ'.comp hψ)
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun k => Lc.chart (σ k) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [h58]
    exact (hreach x).comp hψ
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hstar (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩) hσ hconv
  -- the floor along the static points `Pₖ = D.map k (c'(b, -1/2))`
  obtain ⟨ρ, hρ, hfl⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.pastLimitRow Y hent) htol φ R C hlim (-5 / 8 - 1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b
    (-1 / 2) (-5 / 8) h₁ h₂ (by norm_num) hint' hstar
  set ρ₁ : ℝ := min ρ (1 / 2) / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁ρ : ρ₁ < ρ := by
    have := min_le_left ρ (1 / 2)
    linarith
  have hρ₁4 : ρ₁ ≤ 1 / 4 := by
    have := min_le_right ρ (1 / 2)
    linarith
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 8)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (1 / 8))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε : ℝ := ρ₁ / 2 with hε
  set e₀ : ℝ := min R₀ (ε / Lf) with he₀
  have he₀0 : 0 < e₀ := lt_min hR₀0 (by positivity)
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (-5 / 8 - 1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8)
    h₁ h₂ (by norm_num)
    hint' hstar (e₀ / 2) (half_pos he₀0)
  refine ⟨ε, by positivity, ?_⟩
  have hσt := hσ.tendsto_atTop
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hfl,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0)] with k hnN hnfl hnst hnx τ hτ
  set Xr := (h.pastLimitRow Y hent) (φ (σ k)) with hXr
  have hXa : Xr.shiftStart < -5 / 8 - 1 := by
    have hh := hlt (σ k - N)
    rwa [Nat.sub_add_cancel hnN] at hh
  set P := Dg.map (σ k) (c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := Lc.chart (σ k) x with hxn
  -- closeness at `-5/8`
  have hc58 := hnst (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩
  have hx58 : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
      (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn < ENNReal.ofReal (e₀ / 2) := hnx
  have hPx : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal e₀ := by
    calc riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P
            (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) +
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
            (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hx58
          rw [riemannianEDistOf_comm]
          exact hc58
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + τ`
  obtain ⟨hslab, hregs⟩ := wrsg_slab Xr (t := τ) (t' := -5 / 8) (by linarith) (by linarith [hτ.2])
  have hfl' : ∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + τ),
      ENNReal.ofReal ρ ≤ curvatureRadius Xr.S P s' := by
    intro s' hs'
    have hh := hnfl (s' - Xr.T) ⟨by linarith [hs'.1], by linarith [hs'.2, hτ.2]⟩
    rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
  have hba : Xr.T + τ - (Xr.T + -5 / 8) = τ + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (τ + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hτ.2])
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (Xr.T + τ - (Xr.T + -5 / 8))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρ
    (by linarith [hτ.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (τ + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hτ.2])
  have hdist : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn < ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (τ + 5 / 8))) *
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (τ + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- the floor at `P` for the unrestricted row, then at `xn`
  have hcyl : Icc (Xr.T + τ - ρ₁ ^ 2) (Xr.T + τ + ρ₁ ^ 2) ⊆ Xr.D.carrier := by
    have hq2 : ρ₁ ^ 2 ≤ 1 / 16 := by nlinarith
    refine (Icc_subset_Icc ?_ ?_).trans (wrsg_slab Xr (t := -1 / 4) (t' := -5 / 8 - 1) hXa
      (by norm_num)).1
    · linarith [hτ.1]
    · linarith [hτ.2]
  have hPfl : ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ k))).data.S P (Xr.T + τ) :=
    wrsg_radius_of_restrict (X (φ (σ k))).data.S P hρ₁0 hcyl
      (((ENNReal.ofReal_lt_ofReal_iff hρ).2 hρ₁ρ).trans_le (hnfl τ hτ))
  exact wrsg_half_le hρ₁0 hPfl (curvatureRadius_le_add_riemannianEDistOf _ P xn _) hdist

end RmScaleGen

/-- **(κ1b-1-Gen) over (κ1b-1b′-Gen) alone** (port of
`centredLimitWindowLinkTimeLipschitz_of_coordSup'`): (κ1b-1a-Gen) is
`centredLimitWindowLinkRmScaleGen`, (κ1b-1c) is `caloricLaplacianInteriorBoundScale`. -/
theorem centredLimitWindowLinkTimeLipschitzGen_of_coordSup' {n : ℕ}
    (hB : CentredLimitWindowLinkCoordSupStatementGen'.{u} E n) :
    CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n :=
  centredLimitWindowLinkTimeLipschitzGen_of_scaleSup (centredLimitWindowLinkRmScaleGen n) hB

end RicciFlow.Bamler.Structure
