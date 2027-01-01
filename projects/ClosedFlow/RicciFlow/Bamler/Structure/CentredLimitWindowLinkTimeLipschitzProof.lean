/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkDriftChildren
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundProof
import RicciFlow.Bamler.Structure.CentredBlowDownSubseqEntropyProof
import RicciFlow.Bamler.Structure.CaloricLaplacianInteriorBoundProof

/-! # (κ1b-1), the time-Lipschitz bound along a window link, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 (`Lem_conv_P_star`) and
TeX l.6454 (`Lem_splitting_map_HE_control_beyond`); Bamler II Theorem 9.31; Bamler, Inventiones
2023, Lemma 9.15(b). `centredLimitWindowLinkTimeLipschitz_of_children` proves the frozen
(κ1b-1) `CentredLimitWindowLinkTimeLipschitzStatement` (`CentredLimitWindowLinkDriftChildren.lean`)
over three children, the first two with the binders of (κ1b):

* (κ1b-1a) `CentredLimitWindowLinkRmScaleStatement`: a curvature-radius floor `ρ` at the link
  points `xₙ = Lc.chart n x`, row times `Tₙ + s`, `s ∈ [-5/8, -1/2]`;
* (κ1b-1b) `CentredLimitWindowLinkCoordSupStatement`: a bound `K` of the centred coordinates on
  the backward cylinders `B(xₙ, Tₙ + s, 1/4) × [Tₙ + s - 1/8, Tₙ + s]`;
* (κ1b-1c) `CaloricLaplacianInteriorBoundScaleStatement` (generic): the interior Laplacian bound
  for caloric functions at scale `ρ`.

Proved here: the row times `Tₙ + s ∈ [zₙ - 1/8, zₙ]` lie in the heat band and the regular
window, so (c) at `T = Tₙ + s` bounds `|Δ Yₐ|(xₙ, Tₙ + s) ≤ C K / ρ²` (`ρ ≤ 1` shrinks the
cylinder of (b)); `∂ₛ Yₐ(Tₙ + s, xₙ) = Δ Yₐ` (`CentredPastRows.heat`,
`poleShifted_linearAction_smooth_heat`), and the mean value inequality on `[-5/8, -1/2]` gives the
Lipschitz bound with `K' = C K / ρ²`.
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

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (κ1b-1a): a curvature-radius scale along the link** (Bamler II Theorem 9.31,
`radius_lower`, and (c) convergence within `C` of regular points). The binders of (κ1b). There is
`ρ > 0` with `r_Rm(xₙ, Tₙ + s) ≥ ρ` for `s ∈ [-5/8, -1/2]`, eventually, where
`xₙ = Lc.chart n x`.

*Truth check.* By the reach and the forward transport (as in (κ1a),
`centredLimitWindowLinkTransport`, run to every `s ∈ [-5/8, -1/2]` on the link chart `c'`, whose
times contain `[-5/8, -1/2]` in their interior), `(xₙ, Tₙ + s)` converges within `C` to
`c'(b, s)`; the segment `{c'(b, s)}` is a compact subset of `ℛ`, on which the rows' curvature
radii are bounded below along the glued maps (`limitRowGlueRadiusFloorClosed`), and the
static-point transfer of `limitRowImageWorldlineFloor_of_static` (forward mirror in
`CentredBaseKernelChartTimeShiftForward.lean`) moves the floor to the fixed point `xₙ`, with the
`1`-Lipschitz bound `curvatureRadius_le_add_riemannianEDistOf`. Not vacuous (flat rows:
`r_Rm = ⊤`). Size: 200–350, mostly reuse of the forward transport internals. -/
def CentredLimitWindowLinkRmScaleStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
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
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    ∀ (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4) →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          ENNReal.ofReal ρ ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S
            (Lc.chart ((κ ∘ κ' ∘ ψ) n) x)
            ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)

/-- **Child (κ1b-1b): the coordinates are bounded on a fixed backward cylinder around the link
points** (Bamler III `Lem_splitting_map_HE_control_beyond`, TeX l.6454, and its use at l.7129).
The binders of (κ1b). For each `a` there is `K` with, eventually, `|Yₐ(t, x')| ≤ K` whenever
`s ∈ [-5/8, -1/2]`, `t ∈ [Tₙ + s - 1/8, Tₙ + s]` and `d_{Tₙ + s}(xₙ, x') ≤ 1/4`, where
`Y = Bₙ(yₙ - yₙ(pₙ, zₙ))` and `xₙ = Lc.chart n x`.

*Truth check.* `Lem_splitting_map_HE_control_beyond` bounds `|Y|` by `C (1 + d_{P*})` from the base
point `(pₙ, zₙ)`, in the form `centredPolePStarLinearBound` (any `Λ`, bound `C₀ (1 + Λ)`). The
points `(xₙ, Tₙ + s)` converge within `C` to `c'(b, s)` (as in (κ1a)), and `(pₙ, zₙ)` to
`c₀(q₀, -1/2)` along `κ`; both limits lie in the limit flow, so the `P*`-distances are bounded
along the sequence; `d_{Tₙ+s}(xₙ, x') ≤ 1/4` and `|t - (Tₙ + s)| ≤ 1/8` add a bounded amount
(`W₁` monotonicity, variance bound `H_n`). This needs no regularity of `x'`. Not vacuous (flat rows,
linear `y`: `|Y| ≤ |B| (|x'| + ...)` on bounded sets). Size: 250–400. -/
def CentredLimitWindowLinkCoordSupStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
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
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    ∀ (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4) →
        ∀ a, ∃ K : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          ∀ t ∈ Icc ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s - 1 / 8)
            ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s),
          ∀ x' : (X (φ ((κ ∘ κ' ∘ ψ) n))).data.M,
          riemannianEDistOf ((X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s))
            (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) x' ≤ ENNReal.ofReal (1 / 4) →
          |centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a t x'| ≤ K

variable (E) in
/-- **Child (κ1b-1c): the interior Laplacian bound for caloric functions at scale `ρ`**
(generic; Bamler, Inventiones 2023, Lemma 9.15(b); the `ρ = 1` case is the proved
`caloricLaplacianInteriorBound`). There is `C = C(n)` such that: for a Ricci flow regular on
`[T - 1, T + 1]` with `r_Rm(p, T) ≥ ρ`, `0 < ρ ≤ 1`, and `u` smooth on `[a, b] × M`
(`a ≤ T - 1/8`, `T < b`) solving `∂ₜ u = Δ u`, if `|u| ≤ K` on
`{(x, s) : s ∈ [T - ρ²/8, T], d_T(p, x) ≤ ρ/4}`, then `|Δ_{g(T)} u(T)|(p) ≤ C K / ρ²`.

*Truth check.* The proof of `caloricLaplacianInteriorBound` at the single time `T`, with
lengths scaled by `ρ`: `ρ/2` is an admissible radius, so `|Rm| ≤ 4ρ⁻² ≤ (rρ)⁻²` on
`B(p, T, ρ/2) × [T - ρ²/4, T + ρ²/4]` (`r = caloricLapRadius n ≤ 1/4`), and the standard estimate
`stdParabolicInteriorModelAt_two` on `B(p, T, rρ) × [T - (rρ)², T]` gives
`|∇²u|(p, T) ≤ C₂ K (rρ)⁻²`. Not vacuous (flat torus, `u = 0`). Proved below
(`caloricLaplacianInteriorBoundScale`). -/
def CaloricLaplacianInteriorBoundScaleStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ C : ℝ,
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [CompactSpace N] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D), IsSolutionOn S →
  ∀ (T a b K ρ : ℝ) (p : N) (u : ℝ → N → ℝ), 0 < ρ → ρ ≤ 1 →
    Icc (T - 1) (T + 1) ⊆ D.regular → ENNReal.ofReal ρ ≤ curvatureRadius S p T →
    a ≤ T - 1 / 8 → T < b →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ) →
    (∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x)
      (sliceLaplacian S.base.metric s (u s) x) (Icc a b) s) →
    (∀ s ∈ Icc (T - ρ ^ 2 / 8) T, ∀ x,
      riemannianEDistOf (S.base.metric T) p x ≤ ENNReal.ofReal (ρ / 4) → |u s x| ≤ K) →
    |sliceLaplacian S.base.metric T (u T) p| ≤ C * K / ρ ^ 2

/-- **(κ1b-1) over its three children.** At `T = Tₙ + s` (in the heat band and the regular
window of the row) child (c) with the scale `min ρ 1` of child (a) and the cylinder bound of child
(b) bounds `|Δ Yₐ|(xₙ, Tₙ + s)` by `C K / (min ρ 1)²`; the mean value inequality for
`s ↦ Yₐ(Tₙ + s, xₙ)`, whose derivative is that Laplacian, gives the Lipschitz bound. -/
theorem centredLimitWindowLinkTimeLipschitz_of_children
    (hA : CentredLimitWindowLinkRmScaleStatement.{u} E)
    (hB : CentredLimitWindowLinkCoordSupStatement.{u} E)
    (hC : CaloricLaplacianInteriorBoundScaleStatement.{u} E) :
    CentredLimitWindowLinkTimeLipschitzStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
    hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  obtain ⟨ρ, hρ0, hρev⟩ := hA hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl
  obtain ⟨K, hKev⟩ := hB hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  obtain ⟨Cl, hCl⟩ := hC
  set r : ℝ := min ρ 1 with hrdef
  have hr0 : 0 < r := lt_min hρ0 one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
  refine ⟨Cl * K / r ^ 2, ?_⟩
  filter_upwards [hρev, hKev] with n hn1 hn2 s hs s' hs'
  set m := φ ((κ ∘ κ' ∘ ψ) n) with hm
  set xn := Lc.chart ((κ ∘ κ' ∘ ψ) n) x with hxn
  have hT : (h.limitRow Y hent m).T = (z m).time + 1 / 2 := rfl
  set J := Icc (splittingStart (z m).time (δ m) 1) ((z m).time + 1) with hJ
  have hst := h.start_add m
  have hsmh := poleShifted_linearAction_smooth_heat (X m).data.S.base.metric J (y m) (B m)
    (z m).time (p m) (h.smooth m) (fun j t ht x => h.heat m j t ht x)
  let Ya : ℝ → (X m).data.M → ℝ :=
    splittingLinearAction (B m) (poleShiftedCoordinates (y m) (z m).time (p m)) a
  let f : ℝ → ℝ := fun σ => Ya ((h.limitRow Y hent m).T + σ) xn
  have hmaps : MapsTo (fun σ : ℝ => (h.limitRow Y hent m).T + σ) (Icc (-5 / 8 : ℝ) (-1 / 2)) J :=
    fun σ hσ => ⟨by rw [hT]; linarith [hσ.1], by rw [hT]; linarith [hσ.2]⟩
  have hderiv : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2), HasDerivWithinAt f
      (sliceLaplacian (X m).data.S.base.metric ((h.limitRow Y hent m).T + σ)
        (Ya ((h.limitRow Y hent m).T + σ)) xn) (Icc (-5 / 8 : ℝ) (-1 / 2)) σ := by
    intro σ hσ
    have h1 := hsmh.2 a _ (hmaps hσ) xn
    have h2 : HasDerivWithinAt (fun σ : ℝ => (h.limitRow Y hent m).T + σ) 1
        (Icc (-5 / 8 : ℝ) (-1 / 2)) σ := ((hasDerivAt_id σ).const_add _).hasDerivWithinAt
    have h3 := h1.comp σ h2 hmaps
    rw [mul_one] at h3
    exact h3
  have hbound : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
      ‖sliceLaplacian (X m).data.S.base.metric ((h.limitRow Y hent m).T + σ)
        (Ya ((h.limitRow Y hent m).T + σ)) xn‖ ≤ Cl * K / r ^ 2 := by
    intro σ hσ
    rw [Real.norm_eq_abs]
    have hreg : Icc ((h.limitRow Y hent m).T + σ - 1) ((h.limitRow Y hent m).T + σ + 1) ⊆
        (X m).domain.regular := fun t ht =>
      h.regular m ⟨by rw [hT] at ht; linarith [ht.1, hσ.1], by rw [hT] at ht; linarith [ht.2, hσ.2]⟩
    have hrad : ENNReal.ofReal r ≤
        curvatureRadius (X m).data.S xn ((h.limitRow Y hent m).T + σ) :=
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hn1 σ hσ)
    refine hCl (X m).data.M (X m).domain (X m).data.S (X m).data.isSolution
      ((h.limitRow Y hent m).T + σ) (splittingStart (z m).time (δ m) 1) ((z m).time + 1) K r xn
      Ya hr0 hr1 hreg hrad (by rw [hT]; linarith [hσ.1]) (by rw [hT]; linarith [hσ.2])
      (hsmh.1 a) (hsmh.2 a) ?_
    intro t ht x' hx'
    refine hn2 σ hσ t ⟨by linarith [ht.1], ht.2⟩ x' (hx'.trans (ENNReal.ofReal_le_ofReal ?_))
    linarith
  have hmv := (convex_Icc (-5 / 8 : ℝ) (-1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hs' hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis.Parabolic Bamler.StdParabolic in
/-- **Child (κ1b-1c), proved.** The interior order-two estimate
`stdParabolicInteriorModelAt_two` at the single time `T` and scale `R = r ρ`,
`r = caloricLapRadius n`, with `C = √n C₂ r⁻²`. -/
theorem caloricLaplacianInteriorBoundScale : CaloricLaplacianInteriorBoundScaleStatement.{u} E := by
  intro _
  obtain ⟨C₂, hC₂, h2⟩ := stdParabolicInteriorModelAt_two.{u, uE} (Module.finrank ℝ E)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set r : ℝ := caloricLapRadius n with hrdef
  have hr0 : 0 < r := caloricLapRadius_pos n
  have hr4 : r ≤ 1 / 4 := caloricLapRadius_le n
  refine ⟨Real.sqrt n * (C₂ * (r ^ 2)⁻¹), ?_⟩
  intro N _ _ _ _ _ D S hS T a b K ρ p u hρ0 hρ1 hreg hrad ha hb hu hdu hK
  have hcar : Icc (T - 1) (T + 1) ⊆ D.carrier := hreg.trans D.regular_subset
  set R : ℝ := r * ρ with hR
  have hR0 : 0 < R := by positivity
  have hR4 : R ≤ ρ / 4 := by nlinarith
  have hR2p : 0 < R ^ 2 := by positivity
  have hR2 : R ^ 2 ≤ ρ ^ 2 / 16 := by nlinarith
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hρ2' : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  have hrad' : IsCurvatureRadius S p T (ρ / 2) :=
    isCurvatureRadius_of_lt S (by positivity)
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)) hrad)
  have hab : a < b := by linarith
  have hlow : a ≤ T - R ^ 2 := by linarith
  have hwin : uIcc T (T + -R ^ 2) = Icc (T - R ^ 2) T := by
    rw [uIcc_of_ge (by linarith)]
    ring_nf
  have hB : HypB S (RealTimeInterval.closed a b hab.le) u p T R (R ^ 2) K 0 :=
    { r_pos := hR0
      tau_pos := hR2p
      tau_le := le_rfl
      isCompact_closure := isClosed_closure.isCompact
      volume_ge := by simp
      carrier := fun σ hσ => hcar ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      regular := fun σ hσ => hreg ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      curvature := by
        rintro ⟨σ, w⟩ ⟨hσ, hw⟩
        rw [hwin] at hσ
        have hw' : riemannianEDistOf (S.base.metric T) p w < ENNReal.ofReal R := hw
        have hpw : riemannianEDistOf (S.base.metric T) p w < ENNReal.ofReal (ρ / 2) :=
          hw'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
        have hσT : |σ - T| ≤ (ρ / 2) ^ 2 := by
          rw [abs_le, hρ2']
          constructor <;> linarith [hσ.1, hσ.2]
        have hbd := hrad'.2 σ (hcar ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) hσT w hpw
        change Real.sqrt (normSq0S (S.base.metric σ) w 4 (S.base.rm04 σ w)) ≤ (R ^ 2)⁻¹
        refine hbd.trans ?_
        rw [inv_pow]
        exact inv_anti₀ hR2p (by rw [hρ2']; linarith)
      heat := caloricLap_isHeatOn_closed S hab hu hdu
      heat_carrier := fun σ hσ => ⟨hlow.trans hσ.1, hσ.2.trans hb.le⟩
      heat_regular := fun σ hσ => ⟨hlow.trans_lt hσ.1, hσ.2.trans hb⟩
      bound := by
        rintro ⟨σ, w⟩ ⟨hσ, hw⟩
        rw [hwin] at hσ
        have hw' : riemannianEDistOf (S.base.metric T) p w < ENNReal.ofReal R := hw
        exact hK σ ⟨by linarith [hσ.1], hσ.2⟩ w
          (hw'.le.trans (ENNReal.ofReal_le_ofReal hR4)) }
  have hC := h2 E rfl N D S hS _ u p T R K 0 hB
    (fun σ hσ => hreg ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    (fun σ hσ => ⟨hlow.trans_lt hσ.1, hσ.2.trans_lt hb⟩)
  have hmin : min (R ^ 2) (R ^ 2 / 4) = R ^ 2 / 4 := min_eq_right (by linarith)
  have hmem : (T, p) ∈ Bamler.StdParabolic.parabolicNbhd S.base.metric p T (R / 2)
      (-min (R ^ 2) (R ^ 2 / 4)) := by
    refine ⟨?_, ?_⟩
    · rw [hmin, uIcc_of_ge (by linarith)]
      exact ⟨by linarith, le_rfl⟩
    · change riemannianEDistOf (S.base.metric T) p p < ENNReal.ofReal (R / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
  have hp := hC.1 rfl (T, p) hmem
  simp only [mul_zero, add_zero, zpow_neg, zpow_natCast, mixedDerivNorm,
    iteratedDeriv_zero] at hp
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u T) :=
    caloricLap_slice_contMDiff hu ⟨by linarith, hb.le⟩
  rw [funDerivNorm_two_eq_sqrt_normSq_hessTensorAt _ hsm] at hp
  have hl := laplacian_sq_le_dim_mul_normSq_hessTensorAt (S.base.metric T) hsm p
  have habs : |sliceLaplacian S.base.metric T (u T) p| ≤
      Real.sqrt n * Real.sqrt (normSq0S (S.base.metric T) p 2
        (hessTensorAt (S.base.metric T) (u T) p)) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.abs_le_sqrt hl
  calc |sliceLaplacian S.base.metric T (u T) p|
      ≤ Real.sqrt n * (C₂ * K * (R ^ 2)⁻¹) :=
        habs.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
    _ = Real.sqrt n * (C₂ * (r ^ 2)⁻¹) * K / ρ ^ 2 := by
      rw [hR]
      field_simp

/-- **(κ1b-1) over children (a) and (b)**, child (c) being `caloricLaplacianInteriorBoundScale`. -/
theorem centredLimitWindowLinkTimeLipschitz_of_scaleSup
    (hA : CentredLimitWindowLinkRmScaleStatement.{u} E)
    (hB : CentredLimitWindowLinkCoordSupStatement.{u} E) :
    CentredLimitWindowLinkTimeLipschitzStatement.{u} E :=
  centredLimitWindowLinkTimeLipschitz_of_children hA hB caloricLaplacianInteriorBoundScale

end RicciFlow.Bamler.Structure
