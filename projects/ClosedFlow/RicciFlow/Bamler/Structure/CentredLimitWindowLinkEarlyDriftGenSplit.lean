/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberConstancyGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderFloorCaptureProof
import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderCaptureProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkWorldlineConvergeProof

/-! # (κ1b-2-P-Gen) the early-drift chain in dimension `n`, split along its six closers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131; Bamler II,
arXiv:2008.09298v2, Theorems 9.24 and 9.31. Target: the port child
`CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen E n`
(`CentredLimitWindowFiberConstancyGenSplit.lean:453`), i.e. (17-Gen) ⟹ (κ1b-2-Gen).

At `n = 4` this implication is a chain of six proved closers. Here each cut of the chain is a
Gen node statement (the `n = 4` text with `4 ↦ n`, `Fin 2 ↦ Fin (n - 2)`, `h.limitRow ↦
h.pastLimitRow`, `h.poleSource ↦ h.pastPoleSource`, `(z m).time ↦ s m`, `window… ↦ window…Gen`):

* `CentredLimitWindowCylinderFloorCaptureStatementGen` (cut after closer 1),
* `CentredLimitWindowCylinderCaptureStatementGen` (after 2),
* `CentredLimitWindowLinkCylinderSubconvergeStatementGen` (after 3),
* `CentredLimitWindowLinkKernelFloorStatementGen` (after 4),
* `CentredLimitWindowLinkRateDecayStatementGen` (after 5);

and each closer is a named step implication `…Gen_of_…StepStatement`.
`centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_steps` proves (κ1b-2-P-Gen) from the six
steps. Proved here:

* step 1 `centredLimitWindowCylinderFloorCaptureGen_of_link` (port of
  `centredLimitWindowCylinderFloorCapture_of_link`, `CentredLimitWindowCylinderFloorCaptureProof
  .lean:145`): midpoints and backward steps, dimension-free;
* step 2 `centredLimitWindowCylinderCaptureGen_of_floorCapture` (port of
  `centredLimitWindowCylinderCapture_of_floorCapture`, `CentredLimitWindowCylinderCaptureProof
  .lean:158`): the dimension-free `cylinderBackwardCurvatureScale`;
* step 3 `centredLimitWindowLinkCylinderSubconvergeGen_of_capture` (port of
  `centredLimitWindowLinkCylinderSubconverge_of_capture`, `CentredLimitWindowLinkWorldlineConverge
  Proof.lean:359`, with `centredLimitWindowLinkWorldlineConvergeGen'`, port of
  `centredLimitWindowLinkWorldlineConverge'` :186): only limit-row lemmas, reused unchanged;
* step 6 `centredLimitWindowLinkEarlyDriftGen_of_rateDecay` (port of
  `centredLimitWindowLinkEarlyDrift_of_rateDecay`, `CentredLimitWindowLinkRateProof.lean:79`,
  with the rate `centredLimitWindowLinkRateGen_hasDerivWithinAt`, port of
  `centredLimitWindowLinkRate` :44): the heat equation `CentredSplitRowsGen.heat` and the mean
  value inequality.

Hence `centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_children` closes (κ1b-2-P-Gen) over
the two open port steps 4 and 5.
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

/-! ## The five Gen nodes (cuts of the `n = 4` chain) -/

/-- **Node (κ1b-2-i-b-1-2-a-Gen): cylinder capture under a cylinder floor** (Bamler II,
arXiv:2008.09298v2, Theorems 9.24 and 9.31(c); Bamler III lines 7127–7131). Row points
`(xₖ, T + sₖ)`, `sₖ ∈ [-5/8, -1/2]`, converging within `C` along `σ` to `x∞ ∈ ℛ`, `0 < r ≤ 1`,
and an eventual floor `r_Rm ≥ ρ` on the cylinder `B_{T+sₖ}(xₖ, r/2) × [T + sₖ - (r/2)², T + sₖ]`:
every choice of cylinder points has a subsequence converging within `C` to a point of `ℛ`.

*Why true.* The `n = 4` text `CentredLimitWindowCylinderFloorCaptureStatement`
(`CentredLimitWindowCylinderCaptureChildren.lean:67`) with `4 ↦ n`, `Fin 2 ↦ Fin (n - 2)`,
`h.limitRow ↦ h.pastLimitRow`; reached from (17-Gen) by a chain of midpoints and backward steps,
which never reads the dimension (`centredLimitWindowCylinderFloorCaptureGen_of_link`, proved
here). *Size.* Port of the 145-line `n = 4` closer. -/
def CentredLimitWindowCylinderFloorCaptureStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (xr : ∀ k, (X (φ (σ k))).data.M) (sq : ℕ → ℝ)
      (xinf : R.flow.SpaceTime), xinf ∈ R.flow.regularPart →
      (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ sq xr xinf →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ ρ : ℝ, 0 < ρ →
      (∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((X (φ (σ k))).data.S.base.metric
          ((h.pastLimitRow Y hent (φ (σ k))).T + sq k)) (xr k) (r / 2),
        ∀ s' ∈ Icc ((h.pastLimitRow Y hent (φ (σ k))).T + sq k - (r / 2) ^ 2)
          ((h.pastLimitRow Y hent (φ (σ k))).T + sq k),
          ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (σ k))).data.S w' s') →
    ∀ (s'q : ℕ → ℝ) (wq : ∀ k, (X (φ (σ k))).data.M),
      (∀ k, s'q k ∈ Icc ((h.pastLimitRow Y hent (φ (σ k))).T + sq k - (r / 2) ^ 2)
        ((h.pastLimitRow Y hent (φ (σ k))).T + sq k)) →
      (∀ k, wq k ∈ riemannianBallOf ((X (φ (σ k))).data.S.base.metric
        ((h.pastLimitRow Y hent (φ (σ k))).T + sq k)) (xr k) (r / 2)) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf : R.flow.SpaceTime, yinf ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ')
          (fun k => s'q (μ' k) - (h.pastLimitRow Y hent (φ (σ (μ' k)))).T)
          (fun k => wq (μ' k)) yinf

/-- **Node (κ1b-2-i-b-1-2-Gen): cylinder capture** (Bamler II Theorems 9.24 and 9.31(c)). Row
points `(xₖ, T + sₖ)`, `sₖ ∈ [-5/8, -1/2]`, converging within `C` along `σ` to `x∞ ∈ ℛ`, with an
eventual floor `r_Rm(xₖ, T + sₖ) ≥ r`, `0 < r ≤ 1`: every choice of cylinder points
`w'ₖ ∈ B_{T+sₖ}(xₖ, r/2)` at times `s'ₖ ∈ [T + sₖ - (r/2)², T + sₖ]` has a subsequence along which
`(w'ₖ, s'ₖ - T)` converges within `C` to a point of `ℛ`.

*Why true.* The `n = 4` text `CentredLimitWindowCylinderCaptureStatement`
(`CentredLimitWindowLinkCylinderSubconvergeChildren.lean:134`) with the Gen vocabulary; the floor
spreads to the cylinder by the dimension-free `cylinderBackwardCurvatureScale`
(`centredLimitWindowCylinderCaptureGen_of_floorCapture`, proved here). *Size.* Port of the
20-line `n = 4` closer. -/
def CentredLimitWindowCylinderCaptureStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (xr : ∀ k, (X (φ (σ k))).data.M) (sq : ℕ → ℝ)
      (xinf : R.flow.SpaceTime), xinf ∈ R.flow.regularPart →
      (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ sq xr xinf →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal r ≤ curvatureRadius (X (φ (σ k))).data.S (xr k)
        ((h.pastLimitRow Y hent (φ (σ k))).T + sq k)) →
    ∀ (s'q : ℕ → ℝ) (wq : ∀ k, (X (φ (σ k))).data.M),
      (∀ k, s'q k ∈ Icc ((h.pastLimitRow Y hent (φ (σ k))).T + sq k - (r / 2) ^ 2)
        ((h.pastLimitRow Y hent (φ (σ k))).T + sq k)) →
      (∀ k, wq k ∈ riemannianBallOf ((X (φ (σ k))).data.S.base.metric
        ((h.pastLimitRow Y hent (φ (σ k))).T + sq k)) (xr k) (r / 2)) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf : R.flow.SpaceTime, yinf ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ')
          (fun k => s'q (μ' k) - (h.pastLimitRow Y hent (φ (σ (μ' k)))).T)
          (fun k => wq (μ' k)) yinf

/-- **Node (κ1b-2-i-b-1-Gen): the cylinder points subconverge to `ℛ` before the pole** (Bamler III
lines 7127–7131). The binders of (κ1b-2-Gen) with a slack `ε ∈ (0, 1/8)`, a scale `r ∈ (0, 1]` and
a link floor `r_Rm(xⱼ, T + τ) ≥ r` on `J_ε = [-5/8, -1/2 - ε]`: for every subsequence `μ`, slice
times `sₖ ∈ J_ε`, times `s'ₖ ∈ [T + sₖ - (r/2)², T + sₖ]` and points `w'ₖ ∈ B_{T+sₖ}(x_{μ k}, r/2)`,
a further subsequence converges within `C` to a regular point `x∞` with `𝔱(x∞) < -1/2`.

*Why true.* The `n = 4` text `CentredLimitWindowLinkCylinderSubconvergeStatement`
(`CentredLimitWindowLinkKernelFloorChildren.lean:80`) with the Gen vocabulary; at `n = 4` it
follows from the cylinder capture and the link-worldline convergence
(`centredLimitWindowLinkCylinderSubconverge_of_capture`,
`CentredLimitWindowLinkWorldlineConvergeProof.lean:359`, with the proved
`centredLimitWindowLinkWorldlineConverge'` :186), which reads the rows only through their limit
rows. Port proved below (step 3). -/
def CentredLimitWindowLinkCylinderSubconvergeStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (τ : ℝ), τ ∈ c.times → τ < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric τ) q = 0) →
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
        ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ r : ℝ, 0 < r → r ≤ 1 →
          (∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ENNReal.ofReal r ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)) →
          ∀ μ : ℕ → ℕ, StrictMono μ → ∀ (sq s'q : ℕ → ℝ)
            (wq : ∀ k, (X (φ ((κ ∘ κ' ∘ ψ) (μ k)))).data.M),
            (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) →
            (∀ k, s'q k ∈ Icc
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ k)))).T + sq k - (r / 2) ^ 2)
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ k)))).T + sq k)) →
            (∀ k, wq k ∈ riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) (μ k)))).data.S.base.metric
                ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ k)))).T + sq k))
                (Lc.chart ((κ ∘ κ' ∘ ψ) (μ k)) x) (r / 2)) →
            ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ xinf : R.flow.SpaceTime,
              xinf ∈ R.flow.regularPart ∧ (xinf.time : ℝ) < -1 / 2 ∧
              CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ')
                (fun k => s'q (μ' k) - (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ (μ' k))))).T)
                (fun k => wq (μ' k)) xinf

/-- **Node (κ1b-2-i-b-Gen): conjugate kernel floor on the cylinder at the link points** (Bamler
III line 7131). The binders of (κ1b-2-Gen), a slack `ε ∈ (0, 1/8)`, a scale `r ∈ (0, 1]` and a link
floor `r_Rm(xⱼ, T + τ) ≥ r` on `J_ε`. Then for some `c > 0`, eventually, for all `τ ∈ J_ε`,
`s' ∈ [T + τ - (r/2)², T + τ]` and `w' ∈ B_{T+τ}(xⱼ, r/2)`, `K(pₘ, sₘ; w', s') ≥ c`, the kernel
of `h.pastPoleSource m`.

*Why true.* The `n = 4` text `CentredLimitWindowLinkKernelFloorStatement`
(`CentredLimitWindowLinkRateDecayFloorChildren.lean:183`) with the Gen vocabulary
(`h.poleSource ↦ h.pastPoleSource`, `(z m).time ↦ s m`); at `n = 4` it follows from the cylinder
subconvergence (`centredLimitWindowLinkKernelFloor_of_cylinderSubconverge`,
`CentredLimitWindowLinkKernelFloorProof.lean:255`) by contradiction along a subsequence and the
positivity of the limit kernel on `ℛ`. *Size.* About 250 lines of port (step 4 below). -/
def CentredLimitWindowLinkKernelFloorStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (τ : ℝ), τ ∈ c.times → τ < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric τ) q = 0) →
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
        ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ r : ℝ, 0 < r → r ≤ 1 →
          (∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ENNReal.ofReal r ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)) →
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ∀ s' ∈ Icc ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ - (r / 2) ^ 2)
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ),
            ∀ w' ∈ riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) j))).data.S.base.metric
                ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ))
                (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) (r / 2),
              c ≤ (h.pastPoleSource (φ ((κ ∘ κ' ∘ ψ) j))).kernel (p (φ ((κ ∘ κ' ∘ ψ) j)))
                (s (φ ((κ ∘ κ' ∘ ψ) j))) w' s'

/-- **Node (κ1b-2-i-Gen): the coordinate rate decays on `J_ε`** (Bamler III lines 7127–7131,
`∂_t y∞ = Δ y∞ = 0` on `ℛ_{(-∞,-1/2)}`). The binders of (κ1b-2-Gen), a slack `ε ∈ (0, 1/8)` and
any `Dr` that is eventually a derivative within `J_ε` of `uⱼ(τ) = yⱼᵃ(T + τ, xⱼ)`: for every
`η > 0`, eventually `|Dr j τ| ≤ η` on `J_ε`.

*Why true.* The `n = 4` text `CentredLimitWindowLinkRateDecayStatement`
(`CentredLimitWindowLinkEarlyDriftChildren.lean:75`) with the Gen vocabulary; at `n = 4` it follows
from the kernel floor and the ball-volume floor by the Hessian subsolution and the mean value
inequality (`centredLimitWindowLinkRateDecay_of_floors`,
`CentredLimitWindowLinkRateDecayProof.lean:161`), whose one dimension input
`LimitFromStrongSplittingHessianSmallDim` is stated for `2 ≤ finrank E`. *Size.* About 900 lines
of port (step 5 below, with the ball volume and the curvature-radius scale). -/
def CentredLimitWindowLinkRateDecayStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (τ : ℝ), τ ∈ c.times → τ < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric τ) q = 0) →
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
        ∀ a, ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ Dr : ℕ → ℝ → ℝ,
          (∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            HasDerivWithinAt
              (fun σ => centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + σ)
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x))
              (Dr j τ) (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) τ) →
          ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε), |Dr j τ| ≤ η

/-! ## The six steps (closers of the `n = 4` chain) -/

/-- **Step 1 (Gen)**: (17-Gen) ⟹ (κ1b-2-i-b-1-2-a-Gen). Port of
`centredLimitWindowCylinderFloorCapture_of_link` (`CentredLimitWindowCylinderFloorCaptureProof
.lean:145`). Proved below. -/
def CentredLimitWindowCylinderFloorCaptureGen_of_linkStepStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredLimitWindowLinkStepCaptureStatementGen.{u} E n →
    CentredLimitWindowCylinderFloorCaptureStatementGen.{u} E n

/-- **Step 2 (Gen)**: (κ1b-2-i-b-1-2-a-Gen) ⟹ (κ1b-2-i-b-1-2-Gen). Port of
`centredLimitWindowCylinderCapture_of_floorCapture` (`CentredLimitWindowCylinderCaptureProof
.lean:158`). Proved below. -/
def CentredLimitWindowCylinderCaptureGen_of_floorCaptureStepStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredLimitWindowCylinderFloorCaptureStatementGen.{u} E n →
    CentredLimitWindowCylinderCaptureStatementGen.{u} E n

/-- **Step 3 (Gen)**: (κ1b-2-i-b-1-2-Gen) ⟹ (κ1b-2-i-b-1-Gen). Proved below
(`centredLimitWindowLinkCylinderSubconvergeGen_of_capture`).

*Why true.* At `n = 4`: `centredLimitWindowLinkCylinderSubconverge_of_capture`
(`CentredLimitWindowLinkWorldlineConvergeProof.lean:359`) with the proved link-worldline
convergence `centredLimitWindowLinkWorldlineConverge'` (:186). The worldline convergence reads
the rows only through the limit rows (`LimitRow` lemmas, reused unchanged) and the window chart
only through `SliceConvergence`; port `h.limitRow ↦ h.pastLimitRow`, `windowSlice… ↦
windowSlice…Gen`, `c.dim = 4 ↦ c.dim = n`. *Size.* About 300 lines (the 401-line `n = 4` file
minus its private `LimitRow` helpers, which are dimension-free). -/
def CentredLimitWindowLinkCylinderSubconvergeGen_of_captureStepStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredLimitWindowCylinderCaptureStatementGen.{u} E n →
    CentredLimitWindowLinkCylinderSubconvergeStatementGen.{u} E n

/-- **Step 4 (Gen), open port child**: (κ1b-2-i-b-1-Gen) ⟹ (κ1b-2-i-b-Gen).

*Why true.* At `n = 4`: `centredLimitWindowLinkKernelFloor_of_cylinderSubconverge`
(`CentredLimitWindowLinkKernelFloorProof.lean:255`, with `lkf_kernel_tendsto`,
`lkf_limitKernel_pos`, `lkf_centred_floor`): a failing floor gives a subsequence of cylinder
points with kernel `→ 0`, which subconverges to `x∞ ∈ ℛ` with `𝔱(x∞) < -1/2`, where the limit
kernel is positive. The kernel convergence is stated for limit rows (any `Z : ℕ → LimitRow E Y`);
port `h.poleSource ↦ h.pastPoleSource`, `(z m).time ↦ s m`, `start_add ↦ pastStartAdd`.
*Size.* About 250 lines (the 301-line `n = 4` file). -/
def CentredLimitWindowLinkKernelFloorGen_of_cylinderSubconvergeStepStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredLimitWindowLinkCylinderSubconvergeStatementGen.{u} E n →
    CentredLimitWindowLinkKernelFloorStatementGen.{u} E n

/-- **Step 5 (Gen), open port child**: (κ1b-2-i-b-Gen) ⟹ (κ1b-2-i-Gen).

*Why true.* At `n = 4`: `centredLimitWindowLinkRateDecay_of_floors`
(`CentredLimitWindowLinkRateDecayProof.lean:161`) over the kernel floor and the proved ball
volume `centredLimitWindowLinkBallVolume` (`CentredLimitWindowLinkBallVolumeProof.lean:174`),
using the proved curvature-radius scale `centredLimitWindowLinkRmScale`
(`CentredLimitWindowLinkRmScaleProof.lean:82`): the Hessian subsolution and the local mean value
inequality at a curvature radius (`LimitFromStrongSplittingHessianSmallDim`, stated for
`2 ≤ finrank E`, reused unchanged), and `|Δ U| ≤ √n |∇² U|`. The ball volume and the scale need
Gen versions (they read the rows through `CentredPastRows`); split by file: (5a) ball volume
(~400), (5b) Rm scale (~200), (5c) the closer (~250). -/
def CentredLimitWindowLinkRateDecayGen_of_kernelFloorStepStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredLimitWindowLinkKernelFloorStatementGen.{u} E n →
    CentredLimitWindowLinkRateDecayStatementGen.{u} E n

/-- **Step 6 (Gen)**: (κ1b-2-i-Gen) ⟹ (κ1b-2-Gen). Port of
`centredLimitWindowLinkEarlyDrift_of_rateDecay` (`CentredLimitWindowLinkRateProof.lean:79`).
Proved below. -/
def CentredLimitWindowLinkEarlyDriftGen_of_rateDecayStepStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredLimitWindowLinkRateDecayStatementGen.{u} E n →
    CentredLimitWindowLinkEarlyDriftStatementGen.{u} E n

/-! ## The glue -/

/-- **(κ1b-2-P-Gen) over the six steps.** -/
theorem centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_steps {n : ℕ}
    (h1 : CentredLimitWindowCylinderFloorCaptureGen_of_linkStepStatement.{u} E n)
    (h2 : CentredLimitWindowCylinderCaptureGen_of_floorCaptureStepStatement.{u} E n)
    (h3 : CentredLimitWindowLinkCylinderSubconvergeGen_of_captureStepStatement.{u} E n)
    (h4 : CentredLimitWindowLinkKernelFloorGen_of_cylinderSubconvergeStepStatement.{u} E n)
    (h5 : CentredLimitWindowLinkRateDecayGen_of_kernelFloorStepStatement.{u} E n)
    (h6 : CentredLimitWindowLinkEarlyDriftGen_of_rateDecayStepStatement.{u} E n) :
    CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n :=
  fun hL => h6 (h5 (h4 (h3 (h2 (h1 hL)))))

/-! ## Step 1, proved -/

/-- **Step 1 (Gen), proved** (port of `centredLimitWindowCylinderFloorCapture_of_link`): from the
anchor spread the floor along a chain of approximate midpoints (spatially) and of backward
steps of length `(ρ/32)²` along a static worldline (in time). -/
theorem centredLimitWindowCylinderFloorCaptureGen_of_link {n : ℕ} :
    CentredLimitWindowCylinderFloorCaptureGen_of_linkStepStatement.{u} E n := by
  intro hL _ hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim σ hσ xr sq xinf _hxinf hsq hconv r
    hr0 hr1 ρ hρ hfl s'q wq hs'q hwq
  set ρ₁ : ℝ := min ρ 1 with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hρ one_pos
  have hρ₁1 : ρ₁ ≤ 1 := min_le_right _ _
  have hρ₁ρ : ENNReal.ofReal ρ₁ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  set c : ℝ := ρ₁ / 32 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : (ρ₁ / 32) ^ 2 = c ^ 2 := by rw [hc]
  have hstep := hL hdim hn2 A X y s p B δ D h Y hent φ R C hlim
  -- the spatial chain: targets within `R ≤ 2ᵐ c` of the anchor, by midpoints
  have hsp : ∀ m : ℕ, ∀ σ' : ℕ → ℕ, StrictMono σ' → ∀ (a : ∀ k, (X (φ (σ' k))).data.M)
      (uq : ℕ → ℝ) (y0 : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ' uq a y0 → ∀ Rr : ℝ, Rr ≤ 2 ^ m * c →
      (∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((X (φ (σ' k))).data.S.base.metric
          ((h.pastLimitRow Y hent (φ (σ' k))).T + uq k)) (a k) Rr,
        ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' k))).data.S w'
          ((h.pastLimitRow Y hent (φ (σ' k))).T + uq k)) →
      ∀ b : ∀ k, (X (φ (σ' k))).data.M,
      (∀ k, riemannianEDistOf ((X (φ (σ' k))).data.S.base.metric
        ((h.pastLimitRow Y hent (φ (σ' k))).T + uq k)) (a k) (b k) < ENNReal.ofReal Rr) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime, y' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ' ∘ μ') (fun k => uq (μ' k)) (fun k => b (μ' k)) y' := by
    intro m
    induction m with
    | zero =>
      intro σ' hσ' a uq y0 hu hc' Rr hRr hfl' b hb
      have hRr0 : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (by positivity) (hb 0))
      have hRr' : Rr ≤ ρ₁ / 32 := by simpa using hRr
      refine hstep σ' hσ' a uq y0 hu hc' ρ₁ hρ₁0 hρ₁1 ?_ uq b
        (fun k => ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩)
        fun k => (hb k).trans_le (ENNReal.ofReal_le_ofReal hRr')
      filter_upwards [hfl'] with k hk
      refine hk (a k) ?_
      change riemannianEDistOf _ (a k) (a k) < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hRr0
    | succ m ih =>
      intro σ' hσ' a uq y0 hu hc' Rr hRr hfl' b hb
      have hRr0 : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (by positivity) (hb 0))
      choose mid hmid1 hmid2 using fun k => closedSource_exists_half_point (X (φ (σ' k)))
        ((h.pastLimitRow Y hent (φ (σ' k))).T + uq k) (a k) (b k) (hb k)
      have hR2 : Rr / 2 ≤ 2 ^ m * c := by
        rw [pow_succ] at hRr
        linarith
      have hfl₀ : ∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((X (φ (σ' k))).data.S.base.metric
          ((h.pastLimitRow Y hent (φ (σ' k))).T + uq k)) (a k) (Rr / 2),
          ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' k))).data.S w'
            ((h.pastLimitRow Y hent (φ (σ' k))).T + uq k) := by
        filter_upwards [hfl'] with k hk w' hw'
        exact hk w' (riemannianBallOf_mono (r := Rr / 2) _ _ (by linarith) hw')
      obtain ⟨μ₁, hμ₁, y₁, -, hc₁⟩ := ih σ' hσ' a uq y0 hu hc' (Rr / 2) hR2 hfl₀ mid hmid1
      have hfl₁ : ∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf
          ((X (φ (σ' (μ₁ k)))).data.S.base.metric
          ((h.pastLimitRow Y hent (φ (σ' (μ₁ k)))).T + uq (μ₁ k))) (mid (μ₁ k)) (Rr / 2),
          ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' (μ₁ k)))).data.S w'
            ((h.pastLimitRow Y hent (φ (σ' (μ₁ k)))).T + uq (μ₁ k)) := by
        filter_upwards [hμ₁.tendsto_atTop.eventually hfl'] with k hk w' hw'
        refine hk w' ?_
        change riemannianEDistOf _ _ _ < _
        calc _ ≤ _ := riemannianEDistOf_triangle _ _ (mid (μ₁ k)) _
          _ < ENNReal.ofReal (Rr / 2) + ENNReal.ofReal (Rr / 2) :=
              ENNReal.add_lt_add (hmid1 _) hw'
          _ = ENNReal.ofReal Rr := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
              ring_nf
      obtain ⟨μ₂, hμ₂, y₂, hy₂, hc₂⟩ := ih (σ' ∘ μ₁) (hσ'.comp hμ₁) (fun k => mid (μ₁ k))
        (fun k => uq (μ₁ k)) y₁ (fun k => hu (μ₁ k)) hc₁ (Rr / 2) hR2 hfl₁ (fun k => b (μ₁ k))
        fun k => hmid2 (μ₁ k)
      exact ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, y₂, hy₂, hc₂⟩
  -- the backward chain along a static worldline: times in `[u - j c², u]`
  have hbk : ∀ j : ℕ, ∀ σ' : ℕ → ℕ, StrictMono σ' → ∀ (a : ∀ k, (X (φ (σ' k))).data.M)
      (uq : ℕ → ℝ) (y0 : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ' uq a y0 → ∀ vq : ℕ → ℝ,
      (∀ k, vq k ∈ Icc (uq k - j * c ^ 2) (uq k)) → (∀ k, -7 / 8 ≤ vq k) →
      (∀ᶠ k in atTop, ∀ s' ∈ Icc ((h.pastLimitRow Y hent (φ (σ' k))).T + vq k)
          ((h.pastLimitRow Y hent (φ (σ' k))).T + uq k),
        ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' k))).data.S (a k) s') →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime, y' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ' ∘ μ') (fun k => vq (μ' k)) (fun k => a (μ' k)) y' := by
    intro j
    induction j with
    | zero =>
      intro σ' hσ' a uq y0 hu hc' vq hv _ hfl'
      have hvu : vq = uq := funext fun k => le_antisymm (hv k).2 (by simpa using (hv k).1)
      rw [hvu] at hfl' ⊢
      refine hstep σ' hσ' a uq y0 hu hc' ρ₁ hρ₁0 hρ₁1 ?_ uq a
        (fun k => ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩) fun k => ?_
      · filter_upwards [hfl'] with k hk
        exact hk _ ⟨le_rfl, le_rfl⟩
      · rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.2 (by positivity)
    | succ j ih =>
      intro σ' hσ' a uq y0 hu hc' vq hv hv7 hfl'
      set wt : ℕ → ℝ := fun k => min (uq k) (vq k + c ^ 2) with hwt
      have hj : ∀ k, uq k - j * c ^ 2 ≤ vq k + c ^ 2 := fun k => by
        have h1 := (hv k).1
        have h2 : ((j + 1 : ℕ) : ℝ) * c ^ 2 = j * c ^ 2 + c ^ 2 := by push_cast; ring
        rw [h2] at h1
        linarith
      have hjc : 0 ≤ (j : ℝ) * c ^ 2 := by positivity
      have hw : ∀ k, wt k ∈ Icc (uq k - j * c ^ 2) (uq k) := fun k =>
        ⟨le_min (by linarith) (hj k), min_le_left _ _⟩
      have hw7 : ∀ k, -7 / 8 ≤ wt k := fun k =>
        le_min (hu k).1 (by nlinarith [hv7 k])
      have hvw : ∀ k, vq k ≤ wt k := fun k => le_min (hv k).2 (by nlinarith)
      have hwv : ∀ k, wt k ≤ vq k + c ^ 2 := fun k => min_le_right _ _
      have hwu : ∀ k, wt k ≤ uq k := fun k => min_le_left _ _
      obtain ⟨μ₁, hμ₁, y₁, -, hc₁⟩ := ih σ' hσ' a uq y0 hu hc' wt hw hw7
        (hfl'.mono fun k hk s' hs' => hk s' ⟨by linarith [hs'.1, hvw k], hs'.2⟩)
      have hfl₁ : ∀ᶠ k in atTop, ENNReal.ofReal ρ₁ ≤ curvatureRadius
          (X (φ (σ' (μ₁ k)))).data.S (a (μ₁ k))
          ((h.pastLimitRow Y hent (φ (σ' (μ₁ k)))).T + wt (μ₁ k)) := by
        filter_upwards [hμ₁.tendsto_atTop.eventually hfl'] with k hk
        exact hk _ ⟨by linarith [hvw (μ₁ k)], by linarith [hwu (μ₁ k)]⟩
      obtain ⟨μ₂, hμ₂, y₂, hy₂, hc₂⟩ := hstep (σ' ∘ μ₁) (hσ'.comp hμ₁) (fun k => a (μ₁ k))
        (fun k => wt (μ₁ k)) y₁ (fun k => ⟨hw7 _, (hwu _).trans (hu _).2⟩) hc₁ ρ₁ hρ₁0 hρ₁1
        hfl₁ (fun k => vq (μ₁ k)) (fun k => a (μ₁ k))
        (fun k => ⟨by linarith [hwv (μ₁ k), hc2], hvw _⟩)
        fun k => by
          rw [riemannianEDistOf_self]
          exact ENNReal.ofReal_pos.2 (by positivity)
      exact ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, y₂, hy₂, hc₂⟩
  -- the assembly: spatially from `xₖ` to `wₖ`, then backward to `s'ₖ`
  have hr2 : (r / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / 2 / c) (by norm_num : (1 : ℝ) < 2)
  have hRm : r / 2 ≤ 2 ^ m * c := ((div_lt_iff₀ hc0).1 hm).le
  have hsq' : ∀ k, sq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2) := fun k =>
    ⟨by linarith [(hsq k).1], (hsq k).2⟩
  obtain ⟨μ₁, hμ₁, y₁, -, hc₁⟩ := hsp m σ hσ xr sq xinf hsq' hconv (r / 2) hRm
    (hfl.mono fun k hk w' hw' => hρ₁ρ.trans (hk w' hw' _ ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩))
    wq hwq
  obtain ⟨J, hJ⟩ := exists_nat_ge ((r / 2) ^ 2 / c ^ 2)
  have hJc : (r / 2) ^ 2 ≤ J * c ^ 2 := (div_le_iff₀ (by positivity)).1 hJ
  have hflb : ∀ᶠ k in atTop, ∀ s' ∈ Icc ((h.pastLimitRow Y hent (φ (σ (μ₁ k)))).T +
      (s'q (μ₁ k) - (h.pastLimitRow Y hent (φ (σ (μ₁ k)))).T))
      ((h.pastLimitRow Y hent (φ (σ (μ₁ k)))).T + sq (μ₁ k)),
      ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ (μ₁ k)))).data.S (wq (μ₁ k)) s' := by
    filter_upwards [hμ₁.tendsto_atTop.eventually hfl] with k hk s' hs'
    exact hρ₁ρ.trans (hk _ (hwq _) s'
      ⟨by linarith [hs'.1, (hs'q (μ₁ k)).1], hs'.2⟩)
  have hvb : ∀ k, s'q (μ₁ k) - (h.pastLimitRow Y hent (φ (σ (μ₁ k)))).T ∈
      Icc (sq (μ₁ k) - J * c ^ 2) (sq (μ₁ k)) := fun k => by
    have h1 := hs'q (μ₁ k)
    rw [mem_Icc] at h1 ⊢
    exact ⟨(sub_le_sub_left hJc _).trans (by linarith [h1.1]), by linarith [h1.2]⟩
  have hv7 : ∀ k, -7 / 8 ≤ s'q (μ₁ k) - (h.pastLimitRow Y hent (φ (σ (μ₁ k)))).T := fun k => by
    have h1 := hs'q (μ₁ k)
    have h2 := hsq (μ₁ k)
    rw [mem_Icc] at h1 h2
    linarith [h1.1, h2.1, hr2]
  obtain ⟨μ₂, hμ₂, y₂, hy₂, hc₂⟩ := hbk J (σ ∘ μ₁) (hσ.comp hμ₁) (fun k => wq (μ₁ k))
    (fun k => sq (μ₁ k)) y₁ (fun k => hsq' _) hc₁
    (fun k => s'q (μ₁ k) - (h.pastLimitRow Y hent (φ (σ (μ₁ k)))).T)
    hvb hv7 hflb
  exact ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, y₂, hy₂, hc₂⟩

/-! ## Step 2, proved -/

/-- **Step 2 (Gen), proved** (port of `centredLimitWindowCylinderCapture_of_floorCapture`): the
floor at the row points spreads to the cylinder by `cylinderBackwardCurvatureScale`; the rows are
regular on `[splittingStart, s + 100] ∋ T + sₖ - (r/2)², T + sₖ`. -/
theorem centredLimitWindowCylinderCaptureGen_of_floorCapture {n : ℕ} :
    CentredLimitWindowCylinderCaptureGen_of_floorCaptureStepStatement.{u} E n := by
  intro hF _ hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim σ hσ xr sq xinf hxinf hsq hconv r
    hr0 hr1 hfl s'q wq hs'q hwq
  obtain ⟨c₀, hc₀, hcyl⟩ := cylinderBackwardCurvatureScale.{u} (E := E)
  refine hF hdim hn2 A X y s p B δ D h Y hent φ R C hlim σ hσ xr sq xinf hxinf hsq hconv r
    hr0 hr1 (c₀ * r) (by positivity) ?_ s'q wq hs'q hwq
  filter_upwards [hfl] with k hk w' hw' s' hs'
  have hT : (h.pastLimitRow Y hent (φ (σ k))).T = s (φ (σ k)) + 1 / 2 := rfl
  have hregk : Icc ((h.pastLimitRow Y hent (φ (σ k))).T + sq k - (r / 2) ^ 2)
      ((h.pastLimitRow Y hent (φ (σ k))).T + sq k) ⊆ (X (φ (σ k))).domain.regular := by
    have hr2 : (r / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    refine (Icc_subset_Icc ?_ ?_).trans (h.regular (φ (σ k)))
    · rw [hT]
      linarith [h.pastStartAdd (φ (σ k)), (hsq k).1]
    · rw [hT]
      linarith [(hsq k).2]
  exact hcyl (X (φ (σ k))) (xr k) w' _ s' r hr0 hregk hk hw' hs'

/-! ## Step 6, proved -/

/-- **(κ1b-2-ii-Gen) the rate** (port of `centredLimitWindowLinkRate`): on `J_ε` the row time
`T + τ = sᵢ + 1/2 + τ` lies in the heat window `[splittingStart, sᵢ + 1]`, so the coordinate
`uᵢ(τ) = (Bᵢ (yᵢ(T + τ, x) - yᵢ(sᵢ, pᵢ)))_a` has derivative `(Bᵢ Δyᵢ)_a` within `J_ε`. -/
theorem centredLimitWindowLinkRateGen_hasDerivWithinAt [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {Ψ : FiberFloorPack.{u} E (n - 2)} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    (h : CentredSplitRowsGen n Ψ A X y s p B δ D) (Y : ℝ) (hent : h.PastPoleEntropy Y)
    (i : ℕ) (x : (X i).data.M) (a : Fin (n - 2)) {ε : ℝ} (hε : 0 < ε) {τ : ℝ}
    (hτ : τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) :
    HasDerivWithinAt
      (fun σ => centredPoleCoordsGen B y s p i a ((h.pastLimitRow Y hent i).T + σ) x)
      (∑ b, B i a b * sliceLaplacian (X i).data.S.base.metric ((h.pastLimitRow Y hent i).T + τ)
        (y i b ((h.pastLimitRow Y hent i).T + τ)) x)
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) τ := by
  have hsub : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε), (h.pastLimitRow Y hent i).T + σ ∈
      Icc (splittingStart (s i) (δ i) 1) (s i + 1) := by
    intro σ hσ
    have h100 := h.pastStartAdd i
    change s i + 1 / 2 + σ ∈ _
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hterm : ∀ b : Fin (n - 2), HasDerivWithinAt
      (fun σ => B i a b * (y i b ((h.pastLimitRow Y hent i).T + σ) x - y i b (s i) (p i)))
      (B i a b * sliceLaplacian (X i).data.S.base.metric ((h.pastLimitRow Y hent i).T + τ)
        (y i b ((h.pastLimitRow Y hent i).T + τ)) x)
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) τ := by
    intro b
    have hh := h.heat i b _ (hsub τ hτ) x
    have hc := hh.comp τ
      ((hasDerivAt_id τ).const_add ((h.pastLimitRow Y hent i).T)).hasDerivWithinAt
      (fun σ hσ => hsub σ hσ)
    rw [mul_one] at hc
    exact (hc.sub_const _).const_mul _
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun b _ => hterm b
  convert hsum using 1
  funext σ
  simp only [Finset.sum_apply, centredPoleCoordsGen, splittingLinearAction,
    poleShiftedCoordinates]

/-- **Step 6 (Gen), proved** (port of `centredLimitWindowLinkEarlyDrift_of_rateDecay`): with the
rate of `centredLimitWindowLinkRateGen_hasDerivWithinAt` and `|Dr j τ| ≤ η` on `J_ε`, the mean
value inequality gives `|uⱼ(-1/2 - ε) - uⱼ(-5/8)| ≤ η (1/8 - ε) < η`. -/
theorem centredLimitWindowLinkEarlyDriftGen_of_rateDecay {n : ℕ} :
    CentredLimitWindowLinkEarlyDriftGen_of_rateDecayStepStatement.{u} E n := by
  intro h1 _ hEps hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8
  obtain ⟨Dr, hDr⟩ : ∃ Dr : ℕ → ℝ → ℝ, ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
      HasDerivWithinAt
        (fun σ => centredPoleCoordsGen B y s p (φ ((κ ∘ κ' ∘ ψ) j)) a
          ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + σ) (Lc.chart ((κ ∘ κ' ∘ ψ) j) x))
        (Dr j τ) (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) τ :=
    ⟨_, Eventually.of_forall fun j τ hτ =>
      centredLimitWindowLinkRateGen_hasDerivWithinAt h Y hent _ _ a hε hτ⟩
  have hdec := h1 hEps hdim hn2 A X y s p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS
    hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8 Dr hDr
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hDr, hdec η hη] with j hd hb
  have hm : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε) := ⟨le_rfl, by linarith⟩
  have he : (-1 / 2 - ε : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε) := ⟨by linarith, le_rfl⟩
  have hmv := (convex_Icc (-5 / 8 : ℝ) (-1 / 2 - ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun τ hτ => by simpa [Real.norm_eq_abs] using hb τ hτ) hm he
  rw [Real.dist_eq, sub_zero]
  simp only [Real.norm_eq_abs] at hmv
  have hlen : |(-1 / 2 - ε) - (-5 / 8 : ℝ)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  calc _ ≤ η * |(-1 / 2 - ε) - (-5 / 8 : ℝ)| := hmv
    _ < η * 1 := by gcongr
    _ = η := mul_one η

/-! ## Step 3, proved (port of `CentredLimitWindowLinkWorldlineConvergeProof.lean`) -/

section WorldlineGen

open DifferentialGeometry.Analysis.Parabolic Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence

/-- **Link-worldline convergence before the pole (Gen)** (Bamler II Theorem 9.31(a), (c)); the
`n = 4` text `CentredLimitWindowLinkWorldlineConvergeStatement'`
(`CentredLimitWindowLinkWorldlineConvergeProof.lean:57`) with the Gen vocabulary. -/
def CentredLimitWindowLinkWorldlineConvergeStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = n)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)))
      (κ₁ : ℕ → ℕ), StrictMono κ₁ →
    ∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      CentredLimitPointsConverge C κ₁ (fun _ => -5 / 8) (fun j => Lc.chart (κ₁ j) x)
        (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) →
    ∀ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₂ : (-5 / 8 : ℝ) ∈ c'.times),
      uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times →
      c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) =
        (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) →
    ∀ ν : ℕ → ℕ, StrictMono ν → ∀ sq : ℕ → ℝ, (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) →
    ∀ (sinf : ℝ) (hs : sinf ∈ c'.times), sinf < -1 / 2 → Tendsto sq atTop (𝓝 sinf) →
      CentredLimitPointsConverge C (κ₁ ∘ ν) sq (fun k => Lc.chart (κ₁ (ν k)) x)
        (c'.toSpaceTime (b, ⟨sinf, hs⟩))

private theorem wlcg_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- Every limit row starts at or below `-1`. -/
private theorem wlcg_shiftStart_le {Y : ℝ} (Z : LimitRow.{u} E Y) : Z.shiftStart ≤ -1 := by
  have h0 := Z.tolerance_mem.1
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ h0).2 Z.tolerance_mem.2.le
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem wlcg_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  have hm : Z.shiftMetric (τ : ℝ) = Z.S.base.metric (Z.T + (τ : ℝ)) := by
    change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + (τ : ℝ) / 1)) = _
    rw [div_one]
    exact SmoothRiemannianMetric.ext_inner fun x v w => by
      rw [scaleMetric_inner, one_mul]
  rw [← hm]
  rfl

/-- **Forward closeness from `-5/8` along a floor.** For `ρ, ε > 0` there is `e₀ > 0` such that,
along a static point `P` with `r_Rm(P) ≥ ρ` on `[T - 5/8, T + s]`, `s ∈ [-5/8, -1/2]`, every
`y` with `d_{T-5/8}(P, y) < e₀` has `d_{T+s}(P, y) < ε`. -/
private theorem wlcg_fwd {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ {Y : ℝ} (Xr : LimitRow.{u} E Y) (s : ℝ), Xr.shiftStart < -5 / 8 →
      s ∈ Icc (-5 / 8 : ℝ) (-1 / 2) → ∀ P y : Xr.M,
      (∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + s), ENNReal.ofReal ρ ≤ curvatureRadius Xr.S P s') →
      riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P y < ENNReal.ofReal e₀ →
      riemannianEDistOf (Xr.S.base.metric (Xr.T + s)) P y < ENNReal.ofReal ε := by
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 8)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (1 / 8))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  refine ⟨min R₀ (ε / Lf), lt_min hR₀0 (by positivity), ?_⟩
  intro Y Xr s hX hs P y hfl hPy
  obtain ⟨hslab, hregs⟩ := wlcg_slab Xr (t := s) (t' := -5 / 8) hX (by linarith [hs.2])
  have hba : Xr.T + s - (Xr.T + -5 / 8) = s + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (s + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P y <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (Xr.T + s - (Xr.T + -5 / 8))))) := by
    rw [hba]
    refine hPy.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρ
    (by linarith [hs.1]) hslab hregs P y hfl hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (s + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  refine hd.trans_lt ?_
  calc ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) *
        riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P y
      < ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top (hPy.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hLf0.le]
        congr 1
        field_simp

/-- Two `ε/2` bounds give an `ε` bound. -/
private theorem wlcg_add_half {a b : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) (ha : a < ENNReal.ofReal (ε / 2))
    (hb : b < ENNReal.ofReal (ε / 2)) : a + b < ENNReal.ofReal ε := by
  calc a + b < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add ha hb
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Times on a subsequence `σ` extended to all indices: the time of the last subsequence index
not beyond `k`. -/
private theorem wlcg_extend {σ : ℕ → ℕ} (hσ : StrictMono σ) {sq : ℕ → ℝ} {sinf : ℝ}
    (hsq : Tendsto sq atTop (𝓝 sinf)) :
    ∃ g : ℕ → ℝ, (∀ n, g (σ n) = sq n) ∧ Tendsto g atTop (𝓝 sinf) ∧
      ∀ k, ∃ n, g k = sq n := by
  refine ⟨fun k => sq (Nat.findGreatest (fun m => σ m ≤ k) k), fun n => ?_, ?_,
    fun k => ⟨_, rfl⟩⟩
  · change sq (Nat.findGreatest (fun m => σ m ≤ σ n) (σ n)) = sq n
    congr 1
    rw [Nat.findGreatest_eq_iff]
    refine ⟨hσ.id_le n, fun _ => le_rfl, fun j hj _ hjle => ?_⟩
    exact absurd hjle (not_le.2 (hσ hj))
  · refine hsq.comp (tendsto_atTop.2 fun m => eventually_atTop.2 ⟨σ m, fun k hk => ?_⟩)
    exact Nat.le_findGreatest ((hσ.id_le m).trans hk) hk

/-- **Link-worldline convergence below the top of the link, proved.** -/
theorem centredLimitWindowLinkWorldlineConvergeGen' {n : ℕ} :
    CentredLimitWindowLinkWorldlineConvergeStatementGen'.{u} E n := by
  intro _ _ _ _ A X y s p B δ D h Y hent φ R C hlim c₀ q₀ hc₀d hc₀t Lc κ₁ hκ₁ x hreach
    c' b h₂ hsub hb ν hν sq hsq sinf hs hslt hsl
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  have hinf58 : -5 / 8 ≤ sinf := ge_of_tendsto' hsl fun k => (hsq k).1
  set t : ℝ := (sinf + -1 / 2) / 2 with htdef
  have hst : sinf < t := by linarith
  have ht2 : t < -1 / 2 := by linarith
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hsub
  have ht : t ∈ c'.times := hIcc ⟨by linarith, ht2.le⟩
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (hb ▸ ((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
  have hint' : Icc (-5 / 8 : ℝ) t ⊆ interior c'.times := by
    intro s hsI
    rcases eq_or_lt_of_le hsI.1 with e1 | e1
    · subst e1
      have hRt : R.times ∈ 𝓝 (-5 / 8 : ℝ) := by
        rw [hR]
        exact Iic_mem_nhds (by norm_num)
      have hh := ho58.2
      rw [nhdsWithin_eq_nhds.2 hRt] at hh
      exact mem_interior_iff_mem_nhds.2 hh
    · exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
        (Ioo_mem_nhds e1 (show s < -1 / 2 by linarith [hsI.2]))
        fun r hr => hIcc ⟨hr.1.le, hr.2.le⟩)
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
  have hstar : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) t →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.pastLimitRow Y hent) φ R C N (-5 / 8 - 1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
        (show s ∈ Ioo (-5 / 8 - 1) 0 from ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hint'' : Icc (-5 / 8 : ℝ) sinf ⊆ interior c'.times :=
    (Icc_subset_Icc le_rfl hst.le).trans hint'
  have hstar' : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) sinf →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.pastLimitRow Y hent) φ R C N (-5 / 8 - 1) hI hIn hcompat :=
    fun s hs hsI => hstar s hs ⟨hsI.1, hsI.2.trans hst.le⟩
  -- the reach along `σ = κ₁ ∘ ν`
  set σ : ℕ → ℕ := κ₁ ∘ ν with hσdef
  have hσ : StrictMono σ := hκ₁.comp hν
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun n => Lc.chart (σ n) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [hb]
    exact hreach.comp hν
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hstar (-5 / 8) h₂ ⟨le_rfl, by linarith⟩) hσ hconv
  -- the floor along `P = ψ_k c'(b, t)`
  obtain ⟨ρ, hρ, hfl⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.pastLimitRow Y hent) htol φ R C hlim (-5 / 8 - 1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b t (-5 / 8) ht h₂ (by linarith) hint' hstar
  -- closeness of `Q = ψ_k c'(b, s∞)` and of `xₙ` to `P` at `T + sₖ`
  have hclose : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      riemannianEDistOf ((h.pastLimitRow Y hent (φ (σ n))).S.base.metric
        ((h.pastLimitRow Y hent (φ (σ n))).T + sq n))
        (Dg.map (σ n) (c'.toSpaceTime (b, ⟨sinf, hs⟩))) (Lc.chart (σ n) x) <
        ENNReal.ofReal r := by
    intro r hr
    obtain ⟨e₀, he₀, hfwd⟩ := wlcg_fwd (E := E) hρ (half_pos hr)
    have hst1 := limitRowImageWorldlineStatic (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
      (-5 / 8 - 1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b t (-5 / 8)
      ht h₂ (by linarith) hint' hstar (e₀ / 4) (by positivity)
    have hst2 := limitRowImageWorldlineStatic (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
      (-5 / 8 - 1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b sinf (-5 / 8)
      hs h₂ hinf58 hint'' hstar' (e₀ / 4) (by positivity)
    have hσt := hσ.tendsto_atTop
    filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hfl,
      hσt.eventually hst1, hσt.eventually hst2, h1 (e₀ / 4) (by positivity),
      hsl.eventually (gt_mem_nhds hst)] with n hnN hnfl hn1 hn2 hnx hnt
    set Xr := (h.pastLimitRow Y hent) (φ (σ n)) with hXr
    have hXa : Xr.shiftStart < -5 / 8 := by
      have hh := hlt (σ n - N)
      rw [Nat.sub_add_cancel hnN] at hh
      linarith
    set P := Dg.map (σ n) (c'.toSpaceTime (b, ⟨t, ht⟩)) with hP
    set M₀ := Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) with hM₀
    set Q := Dg.map (σ n) (c'.toSpaceTime (b, ⟨sinf, hs⟩)) with hQ
    set g₀ := Xr.S.base.metric (Xr.T + -5 / 8) with hg₀
    have hPM : riemannianEDistOf g₀ P M₀ < ENNReal.ofReal (e₀ / 4) := by
      rw [riemannianEDistOf_comm]
      exact hn1 (-5 / 8) h₂ ⟨le_rfl, by linarith⟩
    have hMQ : riemannianEDistOf g₀ M₀ Q < ENNReal.ofReal (e₀ / 4) :=
      hn2 (-5 / 8) h₂ ⟨le_rfl, hinf58⟩
    have hMx : riemannianEDistOf g₀ M₀ (Lc.chart (σ n) x) < ENNReal.ofReal (e₀ / 4) := hnx
    have hhalf : e₀ / 4 = e₀ / 2 / 2 := by ring
    have hPQ : riemannianEDistOf g₀ P Q < ENNReal.ofReal e₀ :=
      (riemannianEDistOf_triangle _ _ _ _).trans_lt
        ((wlcg_add_half (half_pos he₀) (hhalf ▸ hPM) (hhalf ▸ hMQ)).trans
          ((ENNReal.ofReal_lt_ofReal_iff he₀).2 (half_lt_self he₀)))
    have hPx : riemannianEDistOf g₀ P (Lc.chart (σ n) x) < ENNReal.ofReal e₀ :=
      (riemannianEDistOf_triangle _ _ _ _).trans_lt
        ((wlcg_add_half (half_pos he₀) (hhalf ▸ hPM) (hhalf ▸ hMx)).trans
          ((ENNReal.ofReal_lt_ofReal_iff he₀).2 (half_lt_self he₀)))
    have hfl' : ∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + sq n),
        ENNReal.ofReal ρ ≤ curvatureRadius Xr.S P s' := by
      intro s' hs'
      have hh := hnfl (s' - Xr.T) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
    have hQ' := hfwd Xr (sq n) hXa (hsq n) P Q hfl' hPQ
    have hx' := hfwd Xr (sq n) hXa (hsq n) P (Lc.chart (σ n) x) hfl' hPx
    rw [riemannianEDistOf_comm] at hQ'
    exact (riemannianEDistOf_triangle _ _ _ _).trans_lt (wlcg_add_half hr hQ' hx')
  -- the images `(Q, sₖ)` converge within `C` (times extended to the whole sequence)
  obtain ⟨g, hgσ, hgt, hgv⟩ := wlcg_extend hσ hsl
  have hgmem : ∀ k, g k ∈ Ico ((h.pastLimitRow Y hent) (φ k)).shiftStart 0 := fun k => by
    obtain ⟨n, hn⟩ := hgv k
    rw [hn]
    exact ⟨(wlcg_shiftStart_le _).trans (by linarith [(hsq n).1]), by linarith [(hsq n).2]⟩
  obtain ⟨ys, hys, hc⟩ := (Dg.point_tendsto (c'.toSpaceTime (b, ⟨sinf, hs⟩))
    (hstar sinf hs ⟨hinf58, hst.le⟩) g hgt hgmem).comp' hσ
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n => by
    rw [(hys n).1]
    change g (σ n) < 0
    rw [hgσ n]
    linarith [(hsq n).2]
  let xs : ∀ n, ((h.pastLimitRow Y hent) (φ (σ n))).slabPair.flow.SpaceTime :=
    fun n => ((h.pastLimitRow Y hent) (φ (σ n))).slabPointAt (ys n).time (hyneg n)
      (Lc.chart (σ n) x)
  unfold CentredLimitPointsConverge
  refine ⟨xs, fun n => ⟨(hys n).1.trans (hgσ n), rfl⟩, ?_⟩
  let Xo : ∀ o : Option ℕ, (limitRowFamily (h.pastLimitRow Y hent) φ R (o.map σ)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.pastLimitRow Y hent) φ R (o.map σ))
      (c'.toSpaceTime (b, ⟨sinf, hs⟩)) ys
  let yo : ∀ o : Option ℕ,
      (limitRowFamily (h.pastLimitRow Y hent) φ R (o.map σ)).flow.Slice (Xo o).time := fun o =>
    match o with
    | none => (c'.toSpaceTime (b, ⟨sinf, hs⟩)).point
    | some n => (xs n).point
  have hd : Tendsto (fun n => edist (yo (some n)) (Xo (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [hclose ε.toReal (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := wlcg_slab_edist_eq ((h.pastLimitRow Y hent) (φ (σ n))) (ys n).time (sq n)
      ((hys n).1.trans (hgσ n)) (ys n).point (xs n).point
    rw [(hys n).2] at he
    exact ((edist_comm _ _).trans he).trans_le (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have hfin := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(Xo o).time, yo o⟩ :
      (limitRowFamily (h.pastLimitRow Y hent) φ R (o.map σ)).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily (h.pastLimitRow Y hent) φ R (o.map σ))
        (c'.toSpaceTime (b, ⟨sinf, hs⟩)) xs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 hfin

/-- **(κ1b-2-i-b-1) over the cylinder capture alone.** The proof of
`centredLimitWindowLinkCylinderSubconverge_of_children`, with link-worldline convergence from
`centredLimitWindowLinkWorldlineConvergeGen'` (the limit time is `≤ -1/2 - ε < -1/2`). -/
theorem centredLimitWindowLinkCylinderSubconvergeGen_of_capture {n : ℕ} :
    CentredLimitWindowLinkCylinderSubconvergeGen_of_captureStepStatement.{u} E n := by
  intro h2 _ _hEps hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim _hflat κ hκ c₀ q₀ _hq₀ hc₀d
    hc₀t _hp κ' hκ' c _q hq _yinf _hcd _hci _hcq _hsm _hid _hy0 _hconv _hcpt _hext Lc hreach ψ hψ
    _yS _hcoord _hgram _hhess _Φ _hΦ _hΦ0 _hadd _hvec x q' hlink ε hε _hε8 r hr0 hr1 hrev μ hμ
    sq s'q wq hsq hs'q hwq
  obtain ⟨c', b, _h₁, h₂, hsub, -, hb⟩ := hlink
  obtain ⟨sinf, hsinf, ν, hν, hlimν⟩ := isCompact_Icc.tendsto_subseq hsq
  have hsc : sinf ∈ c'.times :=
    hsub (Icc_subset_uIcc ⟨hsinf.1, by linarith [hsinf.2]⟩)
  have hlt : sinf < -1 / 2 := by linarith [hsinf.2]
  have hreg : c'.toSpaceTime (b, ⟨sinf, hsc⟩) ∈ R.flow.regularPart := by
    rcases eq_or_lt_of_le hsinf.1 with h58 | h58
    · subst h58
      exact (show c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) ∈ R.flow.regularPart by
        rw [hb]
        exact ((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
    · exact ⟨c', mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds h58 hlt)
        fun t ht => hsub (Icc_subset_uIcc (Ioo_subset_Icc_self ht))), ⟨(b, ⟨sinf, hsc⟩), rfl⟩⟩
  have hsq' : ∀ k, (sq ∘ ν) k ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := fun k =>
    ⟨(hsq (ν k)).1, show sq (ν k) ≤ -1 / 2 by linarith [(hsq (ν k)).2]⟩
  have hc1 := centredLimitWindowLinkWorldlineConvergeGen' hdim hn2 A X y s p B δ D h Y hent φ
    R C hlim c₀ q₀ hc₀d hc₀t Lc (κ ∘ κ') (hκ.comp hκ') x (hreach x) c' b h₂ hsub hb
    (ψ ∘ μ ∘ ν) (hψ.comp (hμ.comp hν)) (sq ∘ ν) hsq' sinf hsc hlt hlimν
  have hfloor : ∀ᶠ k in atTop, ENNReal.ofReal r ≤
      curvatureRadius (X (φ ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)))).data.S
        (Lc.chart ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)) x)
        ((h.pastLimitRow Y hent (φ ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)))).T + (sq ∘ ν) k) :=
    ((hμ.comp hν).tendsto_atTop.eventually hrev).mono fun k hk => hk _ (hsq (ν k))
  obtain ⟨μ'', hμ'', xinf, hxreg, hxc⟩ := h2 hdim hn2 A X y s p B δ D h Y hent φ R C hlim
    ((κ ∘ κ') ∘ (ψ ∘ μ ∘ ν)) ((hκ.comp hκ').comp (hψ.comp (hμ.comp hν)))
    (fun k => Lc.chart ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)) x) (sq ∘ ν)
    (c'.toSpaceTime (b, ⟨sinf, hsc⟩)) hreg hsq' hc1 r hr0 hr1
    hfloor (s'q ∘ ν) (fun k => wq (ν k)) (fun k => hs'q (ν k)) (fun k => hwq (ν k))
  refine ⟨ν ∘ μ'', hν.comp hμ'', xinf, hxreg, ?_, hxc⟩
  have ht := centredLimitPointsConverge_tendsto_time hxc
  have hle := le_of_tendsto' ht fun k =>
    sub_le_iff_le_add.mpr ((hs'q (ν (μ'' k))).2.trans
      ((add_le_add (le_refl _) (hsq (ν (μ'' k))).2).trans_eq (add_comm _ _)))
  linarith

end WorldlineGen

/-! ## (κ1b-2-P-Gen) over the two open port steps -/

/-- **(κ1b-2-P-Gen) over steps 4 and 5**, with steps 1, 2, 3, 6 proved above. -/
theorem centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_children {n : ℕ}
    (h4 : CentredLimitWindowLinkKernelFloorGen_of_cylinderSubconvergeStepStatement.{u} E n)
    (h5 : CentredLimitWindowLinkRateDecayGen_of_kernelFloorStepStatement.{u} E n) :
    CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_steps
    centredLimitWindowCylinderFloorCaptureGen_of_link
    centredLimitWindowCylinderCaptureGen_of_floorCapture
    centredLimitWindowLinkCylinderSubconvergeGen_of_capture h4 h5
    centredLimitWindowLinkEarlyDriftGen_of_rateDecay

end RicciFlow.Bamler.Structure
