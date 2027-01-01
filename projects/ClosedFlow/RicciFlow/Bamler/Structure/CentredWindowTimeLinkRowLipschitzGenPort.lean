/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkApproachGenSplit
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkRegularStartGenProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkTimeLipschitzGenSplit

/-! # (TL-b2-Gen) the worldline row time-Lipschitz bound, over a row floor and a row
coordinate sup

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131 (`Lem_conv_P_star`) and TeX l.6454
(`Lem_splitting_map_HE_control_beyond`); Bamler II Theorem 9.31. Target: the frozen (TL-b2-Gen)
`CentredWindowTimeLinkWorldlineRowLipschitzStatementGen`
(`CentredWindowTimeLinkApproachGenSplit.lean:177`, J383), job J395.

This is the port of the proved window-link route
`centredLimitWindowLinkTimeLipschitzGen_of_scaleSup`
(`CentredLimitWindowLinkTimeLipschitzGenSplit.lean`) from the points `Lc.chart j x` (converging
at `-5/8`, link segment `[-5/8, -1/2]`) to the worldline row points `xⱼ` of (TL-b2) (converging
at every `τ ∈ (τ₀, -1/2)` and at `-1/2`, segment `c''(b, [τ₀, -1/2])`). The mean-value glue is
proved here; it rests on two port children with the same binders as (TL-b2):

* (L-a) `CentredWindowTimeLinkRowRmFloorStatementGen`: a curvature-radius floor `ρ` at
  `(xⱼ, sⱼ + 1/2 + σ)`, uniform in `σ ∈ [τ, -1/2]` and in `τ ∈ (τ₀, -1/2)` (the index from which
  it holds may depend on `τ`). PROVED here (`centredWindowTimeLinkRowRmFloorGen`, port of
  `centredLimitWindowLinkRmScaleGen`), so (TL-b2) and SR-3 rest on (L-b) alone
  (`centredWindowTimeLinkWorldlineRowLipschitzGen_of_coordSup`,
  `centredWindowTimeLinkGen_of_rowCoordSup`).
* (L-b) `CentredWindowTimeLinkRowCoordSupStatementGen`: under such a floor `ρ ≤ 1`, the row
  coordinates are bounded by one `K` on the cylinders `d_{sⱼ + 1/2 + σ}(xⱼ, x') ≤ ρ/4`,
  `t' ∈ [sⱼ + 1/2 + σ - ρ²/8, sⱼ + 1/2 + σ]`. Port of `centredLimitWindowLinkCoordSupGen'`.

Then `caloricLaplacianInteriorBoundScale` bounds `|Δ Yₐ|(xⱼ, sⱼ + 1/2 + σ)` by `Cl K / r²`
(`r = min ρ 1`), `∂_σ Yₐ(sⱼ + 1/2 + σ, xⱼ) = Δ Yₐ` (`CentredSplitRowsGen.heat`), and the mean value
inequality on `[τ, -1/2]` gives (TL-b2) with `K' = Cl K / r²`
(`centredWindowTimeLinkWorldlineRowLipschitzGen_of_children`). Consumers:
`centredWindowTimeLinkApproachGen_of_rowChildren` (TL-b) and
`centredWindowTimeLinkGen_of_rowChildren` (SR-3), each over (L-a) and (L-b) alone.

## Refutation pass

* `n = 2`: `Fin 0` coordinates, (L-b) holds with `K = 0`; (L-a) is the floor along a converging
  worldline in `ℛ`, as in the proved (κ1b-1a-Gen).
* Static flat `ℝⁿ`, rows equal to the limit: `r_Rm = ⊤` (L-a), linear coordinates are bounded on
  bounded cylinders (L-b), and the coordinates are time-independent.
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

/-! ## The two port children -/

/-- **Child (L-a): a curvature-radius floor along the worldline rows** (Bamler II Theorem 9.31,
`radius_lower`, (b), (c)). The binders of (TL-b2-Gen). There is `ρ > 0` such that for every
`τ ∈ (τ₀, -1/2)`, eventually `r_Rm(xⱼ, sⱼ + 1/2 + σ) ≥ ρ` for all `σ ∈ [τ, -1/2]`.

*TeX.* `∃ ρ > 0 ∀ τ ∈ (τ₀, -1/2) ∀ᶠ j ∀ σ ∈ [τ, -1/2], r_Rm(xⱼ, sⱼ + 1/2 + σ) ≥ ρ`.

*Why true.* `τ₀ ∈ (t, -1/2)` and `[t, -1/2] ⊆ c''.times`, so `τ₀` is an open chart time of `c''`
(`regularChart_Ioo_subset_openTimes`), and `-1/2` is one because `c''(b, -1/2) = c(q', -1/2)` is
regular (`-1/2 ∈ interior c.times`); as all times are `< 0`, `[τ₀, -1/2] ⊆ interior c''.times`, so
`c''(b, [τ₀, -1/2])` is a compact subset of the regular star of the glued window maps `Dg` on
`(-7/4, 0)`. `limitRowImageWorldlineFloor_of_static` gives a floor `ρ_P` at the static points
`Pⱼ = Dg.map j (c''(b, -1/2))` on `[τ₀, -1/2]`, uniformly; for each `τ`, the convergence of `xⱼ`
at `τ` (binder) and `limitRowConvergeImageClose` make `d_{Tⱼ+τ}(Pⱼ, xⱼ)` small, the forward static
distortion `staticDistortionFwd_of_curvatureRadius_floor` (span `≤ 1/4`) keeps
`d_{Tⱼ+σ}(Pⱼ, xⱼ) < ρ_P/4` on `[τ, -1/2]`, and the `1`-Lipschitz bound
`curvatureRadius_le_add_riemannianEDistOf` moves the floor to `xⱼ` (`ρ = min ρ_P (1/2) / 4`).
Exactly the proof of `centredLimitWindowLinkRmScaleGen` with `-5/8 ↦ τ`, `[-5/8, -1/2] ↦ [τ₀, -1/2]`
for the floor, and the reach replaced by the binder `hxτ`.
Proved below (`centredWindowTimeLinkRowRmFloorGen`). -/
def CentredWindowTimeLinkRowRmFloorStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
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
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ (q' : c.Carrier) (c'' : R.flow.RegularChart) (b : c''.Carrier) (t : ℝ)
      (_ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t (-1 / 2) ⊆ c''.times →
      c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      ∀ τ₀ ∈ Ioo t (-1 / 2), ∀ xs : ∀ j, (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.M,
        CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ ξ) (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        (∀ (τ : ℝ) (hτ : τ ∈ c''.times), τ ∈ Ioo τ₀ (-1 / 2) →
          CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ ξ) (fun _ => τ) xs
            (c''.toSpaceTime (b, ⟨τ, hτ⟩))) →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Ioo τ₀ (-1 / 2), ∀ᶠ j in atTop, ∀ σ' ∈ Icc τ (-1 / 2),
          ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.S (xs j)
            (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + σ')

/-- **Child (L-b): the row coordinates are bounded on the curvature-scale cylinders along the
worldline rows** (Bamler III `Lem_splitting_map_HE_control_beyond`, TeX l.6454; HK
`Cor_P_sub_Pvar`(a)). The binders of (TL-b2-Gen). If `ρ ∈ (0, 1]` is a floor as in (L-a), there is
`K` such that for every `a` and `τ ∈ (τ₀, -1/2)`, eventually `|Yₐ(t', x')| ≤ K` whenever
`σ ∈ [τ, -1/2]`, `t' ∈ [sⱼ + 1/2 + σ - ρ²/8, sⱼ + 1/2 + σ]` and
`d_{sⱼ + 1/2 + σ}(xⱼ, x') ≤ ρ/4`, where `Y = Bⱼ(yⱼ - yⱼ(pⱼ, sⱼ))`.

*Why true.* As in the proved `centredLimitWindowLinkCoordSupGen'`: the compact segment
`c''(b, [τ₀, -1/2])` lies in the regular star of the glued maps on `(-1, 0)` (`τ₀ > -3/4`), so
`centredWindowChartPStarRadiusGen_of_rowBound centredWindowRowPoleKernelBoundGen` puts its images
`Qⱼ,σ = Dg.map j (c''(b, σ))` into one `P*(pⱼ, sⱼ; Λ, 3/2, 1/2)`; convergence at `τ` plus forward
distortion gives `d(xⱼ, Qⱼ,σ) ≤ ρ/4`; the scale-`ρ` transport
`closedUnitRicciSourcePStarScaleTransport`, the overlap containment and
`ClosedUnitRicciSource.abs_centredCoord_le_winHEGen` (the private row step `wcsg_row_bound`, with
`τ ∈ [-5/8, -1/2]` relaxed to `τ ∈ (-3/4, -1/2]`) bound `|Yₐ|` by
`winHEConstant n A (3/2) (1 + 2A₀ + Λ)`, independent of `a`, `τ` and `σ`.
*Size.* 250–300 (copy of `centredLimitWindowLinkCoordSupGen'` and its private row step,
`CentredLimitWindowLinkCoordSupGenPort.lean:87,176`). -/
def CentredWindowTimeLinkRowCoordSupStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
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
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ (q' : c.Carrier) (c'' : R.flow.RegularChart) (b : c''.Carrier) (t : ℝ)
      (_ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t (-1 / 2) ⊆ c''.times →
      c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      ∀ τ₀ ∈ Ioo t (-1 / 2), ∀ xs : ∀ j, (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.M,
        CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ ξ) (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        (∀ (τ : ℝ) (hτ : τ ∈ c''.times), τ ∈ Ioo τ₀ (-1 / 2) →
          CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ ξ) (fun _ => τ) xs
            (c''.toSpaceTime (b, ⟨τ, hτ⟩))) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
          (∀ τ ∈ Ioo τ₀ (-1 / 2), ∀ᶠ j in atTop, ∀ σ' ∈ Icc τ (-1 / 2),
            ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.S (xs j)
              (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + σ')) →
          ∃ K : ℝ, ∀ a, ∀ τ ∈ Ioo τ₀ (-1 / 2), ∀ᶠ j in atTop, ∀ σ' ∈ Icc τ (-1 / 2),
            ∀ t' ∈ Icc (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + σ' - ρ ^ 2 / 8)
              (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + σ'),
            ∀ x' : (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.M,
            riemannianEDistOf ((X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.S.base.metric
                (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + σ')) (xs j) x' ≤ ENNReal.ofReal (ρ / 4) →
            |centredPoleCoordsGen B y s p (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) a t' x'| ≤ K

/-! ## (TL-b2-Gen) over (L-a) and (L-b) -/

/-- **(TL-b2-Gen) over (L-a) and (L-b)** (port of
`centredLimitWindowLinkTimeLipschitzGen_of_scaleSup`). With `r = min ρ 1` (`ρ` from (L-a)), (L-b) at
scale `r` bounds `Yₐ` on the cylinder of `caloricLaplacianInteriorBoundScale` at
`T = sⱼ + 1/2 + σ`, so `|Δ Yₐ|(xⱼ, T) ≤ Cl K / r²`; `∂_σ Yₐ(sⱼ + 1/2 + σ, xⱼ) = Δ Yₐ` and the mean
value inequality on `[τ, -1/2]` give the bound `Cl K / r² · (-1/2 - τ)`. -/
theorem centredWindowTimeLinkWorldlineRowLipschitzGen_of_children {n : ℕ}
    (hA : CentredWindowTimeLinkRowRmFloorStatementGen.{u} E n)
    (hB : CentredWindowTimeLinkRowCoordSupStatementGen.{u} E n) :
    CentredWindowTimeLinkWorldlineRowLipschitzStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend τ₀ hτ₀ xs hx0 hxτ
  obtain ⟨ρ, hρ0, hρev⟩ := hA hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend τ₀ hτ₀ xs hx0 hxτ
  set r : ℝ := min ρ 1 with hrdef
  have hr0 : 0 < r := lt_min hρ0 one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrev : ∀ τ ∈ Ioo τ₀ (-1 / 2), ∀ᶠ j in atTop, ∀ σ' ∈ Icc τ (-1 / 2),
      ENNReal.ofReal r ≤ curvatureRadius (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.S (xs j)
        (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + σ') := by
    intro τ hτ
    filter_upwards [hρev τ hτ] with j hj σ' hσ'
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hj σ' hσ')
  obtain ⟨K, hKev⟩ := hB hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend τ₀ hτ₀ xs hx0 hxτ
    r hr0 hr1 hrev
  obtain ⟨Cl, hCl⟩ := caloricLaplacianInteriorBoundScale (E := E)
  refine ⟨Cl * K / r ^ 2, fun a τ hτ => ?_⟩
  have hτ1 : -3 / 4 < τ := by linarith [htw.1, hτ₀.1, hτ.1]
  filter_upwards [hrev τ hτ, hKev a τ hτ] with j hj1 hj2
  set m := φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j) with hm
  set J := Icc (splittingStart (s m) (δ m) 1) (s m + 1) with hJ
  have hst := h.pastStartAdd m
  have hsmh := poleShifted_linearAction_smooth_heat (X m).data.S.base.metric J (y m) (B m)
    (s m) (p m) (h.smooth m) (fun i t ht x => h.heat m i t ht x)
  let Ya : ℝ → (X m).data.M → ℝ :=
    splittingLinearAction (B m) (poleShiftedCoordinates (y m) (s m) (p m)) a
  let f : ℝ → ℝ := fun σ' => Ya (s m + 1 / 2 + σ') (xs j)
  have hmaps : MapsTo (fun σ' : ℝ => s m + 1 / 2 + σ') (Icc τ (-1 / 2)) J :=
    fun σ' hσ' => ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩
  have hderiv : ∀ σ' ∈ Icc τ (-1 / 2), HasDerivWithinAt f
      (sliceLaplacian (X m).data.S.base.metric (s m + 1 / 2 + σ')
        (Ya (s m + 1 / 2 + σ')) (xs j)) (Icc τ (-1 / 2)) σ' := by
    intro σ' hσ'
    have h1 := hsmh.2 a _ (hmaps hσ') (xs j)
    have h2 : HasDerivWithinAt (fun σ' : ℝ => s m + 1 / 2 + σ') 1 (Icc τ (-1 / 2)) σ' :=
      ((hasDerivAt_id σ').const_add _).hasDerivWithinAt
    have h3 := h1.comp σ' h2 hmaps
    rw [mul_one] at h3
    exact h3
  have hbound : ∀ σ' ∈ Icc τ (-1 / 2),
      ‖sliceLaplacian (X m).data.S.base.metric (s m + 1 / 2 + σ')
        (Ya (s m + 1 / 2 + σ')) (xs j)‖ ≤ Cl * K / r ^ 2 := by
    intro σ' hσ'
    rw [Real.norm_eq_abs]
    have hreg : Icc (s m + 1 / 2 + σ' - 1) (s m + 1 / 2 + σ' + 1) ⊆ (X m).domain.regular :=
      fun t' ht' => h.regular m ⟨by linarith [ht'.1, hσ'.1], by linarith [ht'.2, hσ'.2]⟩
    exact hCl (X m).data.M (X m).domain (X m).data.S (X m).data.isSolution
      (s m + 1 / 2 + σ') (splittingStart (s m) (δ m) 1) (s m + 1) K r (xs j)
      Ya hr0 hr1 hreg (hj1 σ' hσ') (by linarith [hσ'.1]) (by linarith [hσ'.2])
      (hsmh.1 a) (hsmh.2 a) (fun t' ht' x' hx' => hj2 σ' hσ' t' ht' x' hx')
  have hmv := (convex_Icc τ (-1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ⟨hτ.2.le, le_rfl⟩ ⟨le_rfl, hτ.2.le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith [hτ.2] : τ - -1 / 2 < 0),
    show -(τ - -1 / 2) = -1 / 2 - τ by ring] at hmv
  exact hmv

/-- **(TL-b-Gen) over (L-a) and (L-b)** ((TL-b1-Gen) proved, J383). -/
theorem centredWindowTimeLinkApproachGen_of_rowChildren {n : ℕ}
    (hA : CentredWindowTimeLinkRowRmFloorStatementGen.{u} E n)
    (hB : CentredWindowTimeLinkRowCoordSupStatementGen.{u} E n) :
    CentredWindowTimeLinkApproachStatementGen.{u} E n :=
  centredWindowTimeLinkApproachGen_of_rowLipschitz
    (centredWindowTimeLinkWorldlineRowLipschitzGen_of_children hA hB)

/-- **(SR-3-Gen) over (L-a) and (L-b)** ((TL-a-Gen) proved, J384). -/
theorem centredWindowTimeLinkGen_of_rowChildren {n : ℕ}
    (hA : CentredWindowTimeLinkRowRmFloorStatementGen.{u} E n)
    (hB : CentredWindowTimeLinkRowCoordSupStatementGen.{u} E n) :
    CentredWindowTimeLinkStatementGen.{u} E n :=
  centredWindowTimeLinkGen_of_approach (centredWindowTimeLinkApproachGen_of_rowChildren hA hB)

/-! ## (L-a), proved: port of `centredLimitWindowLinkRmScaleGen`

The private helpers of `CentredLimitWindowLinkTimeLipschitzGenSplit.lean` are copied with the
prefix `wtlr_`. -/

section RowRmFloor

open DifferentialGeometry.Analysis.Parabolic Bamler.SmoothFlow
  Bamler.MetricFlow.SmoothConvergence

private theorem wtlr_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

private theorem wtlr_radius_of_restrict {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] {D D' : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (x : N) {t r : ℝ} (hr : 0 < r)
    (hsub : Icc (t - r ^ 2) (t + r ^ 2) ⊆ D'.carrier)
    (hlt : ENNReal.ofReal r < curvatureRadius (S.timeRestrict D') x t) :
    ENNReal.ofReal r ≤ curvatureRadius S x t := by
  have h := isCurvatureRadius_of_lt (S.timeRestrict D') hr hlt
  refine IsParabolicBoundRadius.le_radius ⟨hr, fun s _ hst y hy => h.2 s ?_ hst y hy⟩
  rw [abs_le] at hst
  exact hsub ⟨by linarith [hst.1], by linarith [hst.2]⟩

private theorem wtlr_half_le {a b d : ℝ≥0∞} {ρ : ℝ} (hρ : 0 < ρ) (ha : ENNReal.ofReal ρ ≤ a)
    (hab : a ≤ b + d) (hd : d < ENNReal.ofReal (ρ / 2)) : ENNReal.ofReal (ρ / 2) ≤ b := by
  by_contra hb
  rw [not_le] at hb
  have h := ENNReal.add_lt_add hb hd
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
  exact absurd (ha.trans hab) (not_le.2 h)

/-- **(L-a), proved** (port of `centredLimitWindowLinkRmScaleGen`). `[τ₀, -1/2]` is interior to the
times of `c''`; the glued maps `Dg` on the window `(-7/4, 0)` give a floor `ρ` at the static points
`Pⱼ = Dg.map j (c''(b, -1/2))` on `[τ₀, -1/2]`; for each `τ`, the convergence at `τ` and the
forward static distortion (span `≤ 1/4`) keep `d(Pⱼ, xⱼ) < ρ₁/2` at every `Tⱼ + σ`, `σ ∈ [τ, -1/2]`,
and the `1`-Lipschitz bound moves the floor to `xⱼ`. -/
theorem centredWindowTimeLinkRowRmFloorGen (n : ℕ) :
    CentredWindowTimeLinkRowRmFloorStatementGen.{u} E n := by
  intro _ _ _ _ _ A X y s p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc _ ψ hψ yS _ _ _ ξ hξ u' Ψ _ _ q' c'' b t _ h₁ htw hIcc hend
    τ₀ hτ₀ xs _ hxτ
  have hσ : StrictMono ((κ ∘ κ' ∘ ψ) ∘ ξ) := (hκ.comp (hκ'.comp hψ)).comp hξ
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨-1 / 2, h₁⟩) (hend ▸ hreg12)
  have hO : Ioo t (-1 / 2) ⊆ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans hIcc)
  have hIcc0 : Icc τ₀ (-1 / 2) ⊆ c''.times := (Icc_subset_Icc hτ₀.1.le le_rfl).trans hIcc
  have h₂ : τ₀ ∈ c''.times := hIcc0 ⟨le_rfl, hτ₀.2.le⟩
  have hint' : Icc τ₀ (-1 / 2) ⊆ interior c''.times := by
    intro r hr
    have hRt : R.times ∈ 𝓝 r := by
      rw [hR]
      exact Iic_mem_nhds (by linarith [hr.2])
    have hot : r ∈ c''.openTimes := by
      rcases eq_or_lt_of_le hr.2 with e2 | e2
      · exact e2 ▸ ho12
      · exact hO ⟨by linarith [hr.1, hτ₀.1], e2⟩
    have hh := hot.2
    rw [nhdsWithin_eq_nhds.2 hRt] at hh
    exact mem_interior_iff_mem_nhds.2 hh
  -- glued maps on the window `(-7/4, 0)`
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-7 / 4)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-7 / 4) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-7 / 4) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hstar : ∀ (r : ℝ) (hr : r ∈ c''.times), r ∈ Icc τ₀ (-1 / 2) →
      c''.toSpaceTime (b, ⟨r, hr⟩) ∈
        limitRowStar (h.pastLimitRow Y hent) φ R C N (-7 / 4) hI hIn hcompat :=
    fun r hr hrI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c''.isRegularPoint (b, ⟨r, hr⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hrI))))
        (show r ∈ Ioo (-7 / 4) 0 from
          ⟨by linarith [hrI.1, hτ₀.1, htw.1], by linarith [hrI.2]⟩)
  -- the floor along the static points `Pₖ = D.map k (c''(b, -1/2))`
  obtain ⟨ρ, hρ, hfl⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.pastLimitRow Y hent) htol φ R C hlim (-7 / 4) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c'' b (-1 / 2) τ₀ h₁ h₂ hτ₀.2.le hint' hstar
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
  set Lf : ℝ := Real.exp (Kc * (1 / 4)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (1 / 4))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε : ℝ := ρ₁ / 2 with hε
  set e₀ : ℝ := min R₀ (ε / Lf) with he₀
  have he₀0 : 0 < e₀ := lt_min hR₀0 (by positivity)
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (-7 / 4) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c'' b (-1 / 2) τ₀
    h₁ h₂ hτ₀.2.le hint' hstar (e₀ / 2) (half_pos he₀0)
  refine ⟨ε, by positivity, fun τ hτ => ?_⟩
  have hτm : τ ∈ c''.times := hIcc0 ⟨hτ.1.le, hτ.2.le⟩
  have hτI : τ ∈ Icc τ₀ (-1 / 2) := ⟨hτ.1.le, hτ.2.le⟩
  have hτ1 : -3 / 4 < τ := by linarith [htw.1, hτ₀.1, hτ.1]
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg (hstar τ hτm hτI) hσ (hxτ τ hτm hτ)
  have hσt := hσ.tendsto_atTop
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hfl,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0)] with k hnN hnfl hnst hnx σ' hσ'
  set Xr := (h.pastLimitRow Y hent) (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) k)) with hXr
  have hXa : Xr.shiftStart < -7 / 4 := by
    have hh := hlt (((κ ∘ κ' ∘ ψ) ∘ ξ) k - N)
    rwa [Nat.sub_add_cancel hnN] at hh
  set P := Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := xs k with hxn
  -- closeness at `τ`
  have hcτ := hnst τ hτm hτI
  have hxτ' : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ))
      (Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨τ, hτm⟩))) xn <
        ENNReal.ofReal (e₀ / 2) := hnx
  have hPx : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn < ENNReal.ofReal e₀ := by
    calc riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn
        ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P
            (Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨τ, hτm⟩))) +
          riemannianEDistOf (Xr.S.base.metric (Xr.T + τ))
            (Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨τ, hτm⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hxτ'
          rw [riemannianEDistOf_comm]
          exact hcτ
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + σ'`
  obtain ⟨hslab, hregs⟩ := wtlr_slab Xr (t := σ') (t' := τ) (by linarith)
    (by linarith [hσ'.2])
  have hfl' : ∀ s' ∈ Icc (Xr.T + τ) (Xr.T + σ'),
      ENNReal.ofReal ρ ≤ curvatureRadius Xr.S P s' := by
    intro s' hs'
    have hh := hnfl (s' - Xr.T) ⟨by linarith [hs'.1, hτ.1], by linarith [hs'.2, hσ'.2]⟩
    rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
  have hba : Xr.T + σ' - (Xr.T + τ) = σ' - τ := by ring
  have hspan : σ' - τ ≤ 1 / 4 := by linarith [hσ'.2]
  have hspan0 : 0 ≤ σ' - τ := by linarith [hσ'.1]
  have hexp : Real.exp (-(Kc * (1 / 4))) ≤ Real.exp (-(Kc * (σ' - τ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (Xr.T + σ' - (Xr.T + τ))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρ
    (by linarith [hσ'.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (σ' - τ)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith)
  have hdist : riemannianEDistOf (Xr.S.base.metric (Xr.T + σ')) P xn < ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (σ' - τ))) *
          riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (σ' - τ))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- the floor at `P` for the unrestricted row, then at `xn`
  have hcyl : Icc (Xr.T + σ' - ρ₁ ^ 2) (Xr.T + σ' + ρ₁ ^ 2) ⊆ Xr.D.carrier := by
    have hq2 : ρ₁ ^ 2 ≤ 1 / 16 := by nlinarith
    refine (Icc_subset_Icc ?_ ?_).trans (wtlr_slab Xr (t := -1 / 4) (t' := -7 / 4) hXa
      (by norm_num)).1
    · linarith [hσ'.1]
    · linarith [hσ'.2]
  have hPfl : ENNReal.ofReal ρ₁ ≤
      curvatureRadius (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) k))).data.S P (Xr.T + σ') :=
    wtlr_radius_of_restrict (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) k))).data.S P hρ₁0 hcyl
      (((ENNReal.ofReal_lt_ofReal_iff hρ).2 hρ₁ρ).trans_le
        (hnfl σ' ⟨by linarith [hσ'.1, hτ.1], hσ'.2⟩))
  exact wtlr_half_le hρ₁0 hPfl (curvatureRadius_le_add_riemannianEDistOf _ P xn _) hdist

end RowRmFloor

/-- **(TL-b2-Gen) over (L-b) alone**, with (L-a) proved. -/
theorem centredWindowTimeLinkWorldlineRowLipschitzGen_of_coordSup {n : ℕ}
    (hB : CentredWindowTimeLinkRowCoordSupStatementGen.{u} E n) :
    CentredWindowTimeLinkWorldlineRowLipschitzStatementGen.{u} E n :=
  centredWindowTimeLinkWorldlineRowLipschitzGen_of_children (centredWindowTimeLinkRowRmFloorGen n)
    hB

/-- **(SR-3-Gen) over (L-b) alone** ((TL-a-Gen), (TL-b1-Gen), (L-a) proved). -/
theorem centredWindowTimeLinkGen_of_rowCoordSup {n : ℕ}
    (hB : CentredWindowTimeLinkRowCoordSupStatementGen.{u} E n) :
    CentredWindowTimeLinkStatementGen.{u} E n :=
  centredWindowTimeLinkGen_of_rowChildren (centredWindowTimeLinkRowRmFloorGen n) hB

end RicciFlow.Bamler.Structure
