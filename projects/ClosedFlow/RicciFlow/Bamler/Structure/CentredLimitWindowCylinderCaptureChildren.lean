/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCylinderSubconvergeChildren

/-! # Child of (κ1b-2-i-b-1-2) cylinder capture: capture under a cylinder floor

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`SYNConvParabNbhd`, journal; `thm924`) and
Theorem 9.31(c). The frozen child `CentredLimitWindowCylinderCaptureStatement`
(`CentredLimitWindowLinkCylinderSubconvergeChildren.lean`) is closed in
`CentredLimitWindowCylinderCaptureProof.lean` over the one child below and the proved
backward-cylinder floor `cylinderBackwardCurvatureScale`.

## The child

* `CentredLimitWindowCylinderFloorCaptureStatement`: the cylinder capture with the curvature
  floor `r_Rm ≥ ρ` assumed at every point of the cylinder `B_{T+sₖ}(xₖ, r/2) × [T + sₖ - (r/2)²,
  T + sₖ]` (eventually), in place of the floor at the row points `(xₖ, T + sₖ)` only.

## Why true

As for the parent: a finite chain (length depending only on `r/ρ` and `n`) of `thm924`
neighbourhoods `P°(·; ρ'/2, -(ρ'/2)², ·)` at a fixed scale `ρ' ≍ ρ` joins `(xₖ, T + sₖ)` to
`(w'ₖ, s'ₖ)`, spatially along a minimizing `g(T + sₖ)`-geodesic and then backward along the
static worldline of `w'ₖ`; every chain point lies in the cylinder, so `selbr_window_rows_thm924`
is fed by this statement's own floor binder (`selbrRowRadius` is `curvatureRadius` of the row at
the untranslated time). Each link converges, after a subsequence, within `C` to a point of
`ℛ* ⊆ ℛ` (`limitRowRegularStar`) by Theorem 9.31(c). All times lie in `[-7/8, -1/2]`, so only
backward neighbourhoods are used.

## Refutation pass

* **Not vacuous.** Static flat rows `ℝ² × T²` (identity slice charts, `r_Rm = ∞`): all
  hypotheses hold and the conclusion holds with the obvious limits.
* **Strength.** It is the parent with a stronger floor hypothesis (the parent's floor at the
  row points is the case `w' = xₖ`, `s' = T + sₖ`), so it is no harder than the parent.
* **Indexing.** The floor is eventual and the conclusion is along a further subsequence.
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

/-- **Child (κ1b-2-i-b-1-2-a): cylinder capture under a cylinder floor** (Bamler II Theorems
9.24 and 9.31(c)). As `CentredLimitWindowCylinderCaptureStatement`, with the floor `r_Rm ≥ ρ`
eventually at every point of the cylinder `B_{T+sₖ}(xₖ, r/2) × [T + sₖ - (r/2)², T + sₖ]`.

*Refute verdict.* True; see the module docstring. -/
def CentredLimitWindowCylinderFloorCaptureStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ρ : ℝ, 0 < ρ →
      (∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((X (φ (σ k))).data.S.base.metric
          ((h.limitRow Y hent (φ (σ k))).T + sq k)) (xr k) (r / 2),
        ∀ s' ∈ Icc ((h.limitRow Y hent (φ (σ k))).T + sq k - (r / 2) ^ 2)
          ((h.limitRow Y hent (φ (σ k))).T + sq k),
          ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (σ k))).data.S w' s') →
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
