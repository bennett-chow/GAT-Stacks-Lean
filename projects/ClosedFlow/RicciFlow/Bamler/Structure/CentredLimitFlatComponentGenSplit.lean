/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit
import RicciFlow.Bamler.Structure.CentredLimitFlatProductComponentChildren
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationChartBetaProof

/-! # The flat component in dimension `n` (child 5 of the past curvature decay), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7129–7146). Target: `CentredLimitFlatComponentStatementGen E n`
(`CentredPastCurvatureDecayGenSplit.lean`, child 5, job J52). Units and pointing as there: the
rows `CentredSplitRowsGen.pastLimitRow` are pointed at `(pᵢ, sᵢ + 1/2)` (paper time `0`), so
shifted time `σ` is paper time divided by two, and the centre `(pᵢ, sᵢ)` sits at `σ = -1/2`.

## The `n = 4` model

`centredLimitFlatComponent_of_children` (`CentredLimitFlatComponentChildren.lean:488`) closes
the `n = 4` statement over 7a `CentredLimitFiberSurvivalStatement` (proved:
`centredLimitFiberSurvival_of_component`, over 7a-1 tie, 7a-2 identities, 7a-3 tube and
`centredLimitComponentForwardSurvival_of_floor`) and 7b `hprod`
`CentredLimitFlatProductComponentStatement` (open; 17 leaves in
`the project notes`). At `n = 4`, 7b ⇐ 7b-1 (translation chart) with the proved
generic 7b-2 (`regularChartRicciFlatConstant`) and 7b-3 (`regularChartTranslationComplete`);
7b-1 ⇐ (α) `CentredLimitFlatTranslationSliceStatement` and the proved (β)
`flowOutTranslationChart`. All 17 S1 leaves lie under (α).

## This file

* `centredSplitCoordGen`: the normalized coordinates `B (y - y(q, t))` with `k` components;
* child (a) `CentredLimitFiberSurvivalStatementGen` (7a in dimension `n`);
* child (b) `CentredLimitFlatProductComponentStatementGen` (`hprod` in dimension `n`);
* `centredLimitFlatComponentGen_of_children`: the target over (a) and (b);
* `isCompact_closure_ball_of_translationsGen`, `flowOutTranslationChartGen`: (β) and 7b-3 with
  `ℝ²` replaced by `ℝᵏ` and the slice dimension `4` by `d` (ports of proved `n = 4` proofs);
* child (b-α) `CentredLimitFlatTranslationSliceStatementGen` ((α) in dimension `n`);
* `centredLimitFlatProductComponentGen_of_translationSlice`: (b) over (b-α);
* `centredLimitFlatComponentGen_of_fiber_translationSlice`: the target over (a) and (b-α).

The substitution throughout is `Fin 4 ↦ Fin n` (chart dimension `4 ↦ n`), `Fin 2 ↦ Fin (n - 2)`
(`ℝ² ↦ ℝ^{n-2}`), and the `n = 4` row bundle (`e`, `w`, `T₀`, `L`, `z`) with centre time
`(zᵢ).time` replaced by `CentredSplitRowsGen n (fiberFloorGen (n - 2))` with row times `sᵢ`.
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

/-- The normalized splitting coordinates `B (y - y(q, t))` of a row with `k` coordinates, read
at time `t` (dimension-`n` form of `centredSplitCoord`, `k = n - 2`). -/
def centredSplitCoordGen {M : Type*} {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (y : Fin k → ℝ → M → ℝ) (t : ℝ) (q : M) (a : Fin k) (x : M) : ℝ :=
  splittingLinearAction B (poleShiftedCoordinates y t q) a t x

/-! ## Child (a): the fiber survival -/

/-- **Child (a), 7a in dimension `n`: the tied coordinate chart, the complete fiber and its
survival** (Bamler III lines 7129–7142). Port of `CentredLimitFiberSurvivalStatement`,
**proved at `n = 4`** (`centredLimitFiberSurvival_of_component`,
`CentredLimitFiberSurvivalComponent.lean:31`, over 7a-1 `CentredLimitSplitTieStatement`, 7a-2
`CentredLimitTieIdentitiesStatement`, 7a-3 `CentredLimitFiberTubeStatement` and
`centredLimitComponentForwardSurvival_of_floor` over 7a-4 `CentredLimitFiberFloorLimitStatement`,
all proved; `Prop171FourFrontierV13.lean` rests on `hprod` and `hDevWA` only). Along every
`𝔽`-limit of the rows and every subsequence `κ` along which the centres converge to the
Claim's point `c₀(q₀, -1/2)`, after a further subsequence `κ'` there are an `n`-dimensional
regular chart `c` through that point with `-1/2` an interior time, and coordinates
`y∞ : c → ℝ^{n-2}` with:

* smoothness, orthonormal gradients and zero Hessian at the slice `-1/2`;
* `y∞ = 0` at the centre, and the tie: `y∞(q') = lim B(yᵢ - yᵢ(pᵢ, sᵢ))(xᵢ)` for row points
  `xᵢ → c(q', -1/2)` at row time `sᵢ`;
* completeness of the fiber: `{y∞ = 0}` meets every closed slice ball about the centre in a
  compact set;
* survival: the worldline of every fiber point reaches every shifted time in `(-3/4, -1/4)`
  (paper `(-3/2, -1/2)`) inside one regular chart.

*Why true.* Lines 7129–7130 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`): the
`n - 2` maps converge `C^∞_loc` on `ℛ`, which gives the tie; `Thm_limit_from_strong_splitting`
(line 7131) gives the identities. Lines 7138–7140: `Σ∞ = y∞⁻¹(0) ∩ ℛ_{-1}` contains `x∞` and
is a totally geodesic `2`-dimensional submanifold. Line 7141: by the implicit function theorem
its points are limits of fiber points `x'ᵢ ∈ Σᵢ`. Line 7142: the floor
`fiberFloorGen (n - 2)` (`IntrinsicFiberFloorAtGen`, `r_Rm ≥ 1/2` on the intrinsic
`Dᵢ`-ball of the fiber through `pᵢ`, `Dᵢ → ∞`) passes to the limit, so `Σ⁰∞` is complete and
every point survives on `(-3/2, -1/2)` (`SYNChangeBaseConv`). The tube `Σ⁰∞ × B^{n-2}_ρ` over a
short time interval is the chart `c`. The fiber of `fiberFloorGen` is `y(sᵢ, ·)⁻¹(a)` with
`pᵢ` on it, i.e. the zero level of `B(y - y(pᵢ, sᵢ))` since `B` is invertible.

*Paper check.* `n = 2` (`k = 0`): `Fin 0`, so the identities and the tie are empty, `{y∞ = 0}`
is the whole carrier, and the fiber of the floor is the whole slice; the statement says the
chart contains the complete component of `ℛ_{-1}` through `x∞` (the floor `r_Rm ≥ 1/2` on the
whole `Dᵢ`-ball passes to the limit) and every point survives on `(-3/2, -1/2)`: the paper's
argument with `Σ = M`. `n = 3` (`k = 1`): one coordinate, `Σ⁰∞` a complete flat surface in a
`3`-dimensional chart. *Size.* Port of the proved `n = 4` tree: P2 assembly 66 lines, the
7a-1..7a-4 files and P2's open/closed child (several hundred lines in total; split per 7a-i if
a port passes ~300). -/
def CentredLimitFiberSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n ∧ (-1 / 2 : ℝ) ∈ interior c.times ∧
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∧
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) ∧
      (∀ a, yinf a q = 0) ∧
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) ∧
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) ∧
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩))

/-! ## Child (b): `hprod` in dimension `n` -/

/-- **Child (b), `hprod` in dimension `n`: the product `ℝ^{n-2} × (fiber)` and the complete
flat component** (Bamler III lines 7131–7136 and 7143–7146). Port of
`CentredLimitFlatProductComponentStatement` (7b), **open at `n = 4`** (17 leaves,
`the project notes`). Prop 16.1 enters as the binder
`EpsRegCodimTwoDomainStatement E`. The input is child (a)'s data (chart `c`, coordinates
`y∞ : c → ℝ^{n-2}` with the tie, the complete fiber `{y∞ = 0}`, survival), and `Rm ≡ 0` on
every `n`-dimensional chart slice before `-1/2`. The output is the conclusion of
`CentredLimitFlatComponentStatementGen`: an `n`-dimensional regular chart over `(-3/4, -1/2)`
with constant metric and relatively compact slice balls, through `c₀(q₀, -5/8)`.

*Why true.* Line 7131 (`Thm_limit_from_strong_splitting`, Proposition 16.1
`Prop_eps_reg_codim_2`, TeX 5862): `y∞` induces `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}` (eq. 7133),
`ℛ'` with `2`-dimensional slices; the tie identifies `y∞` with the chart coordinates of (a).
Line 7136: `Ric ≡ 0`, hence `Rm ≡ 0` (the flatness binder). Lines 7143–7145: the time flow-out
`Σ⁰∞(t)` of the fiber is `ℛ'⁰_t × {0}`, and `ℛ'⁰ = ⋃ₜ ℛ'⁰_t` is a constant flow on a complete
flat surface (complete by (a); constant since `∂ₜ g = -2 Ric = 0`). Line 7146: the component
of `ℛ_{(-3/2,-1)}` meeting the worldline of `x∞` is the constant flow on `ℝⁿ/Γ`, which is
complete, so its slice balls are relatively compact; `c₀(q₀, -5/8)` lies on it because `x∞`
survives on `(-3/4, -1/4)` and `-5/8` lies there. This child is implied by the target
`CentredLimitFlatComponentStatementGen` (drop the extra binders), so it is no stronger.

*Paper check.* `n = 2` (`k = 0`): there is no splitting (`ℛ' = ℛ`, `ℝ⁰`), Prop 16.1 is not
needed, and the conclusion is the constant flow on the complete flat component `ℛ'⁰` through
the worldline (complete by (a), constant by `Rm ≡ 0`). `n = 3` (`k = 1`):
`ℛ_{(-∞,-1)} ≅ ℛ' × ℝ`, the component is `ℛ'⁰ × ℝ = ℝ³/Γ` with `ℛ'⁰` a complete flat
surface. *Size.* Reduced below to (b-α)
(`centredLimitFlatProductComponentGen_of_translationSlice`). -/
def CentredLimitFlatProductComponentStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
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
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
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
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-5 / 8 : ℝ) ∈ c.times)
      (hq' : (-5 / 8 : ℝ) ∈ c₀.times), c.dim = n ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times ∧
      (∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ t' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        c.metric t = c.metric t') ∧
      (∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
        IsCompact (closure (riemannianBallOf (c.metric t) q' r))) ∧
      c.toSpaceTime (q, ⟨-5 / 8, hq⟩) = c₀.toSpaceTime (q₀, ⟨-5 / 8, hq'⟩)

/-- **`CentredLimitFlatComponentStatementGen` over children (a) and (b).** Child (a)'s data
are obtained once and passed to child (b); Prop 16.1 enters only through the target's binder.
Port of `centredLimitFlatComponent_of_children`. -/
theorem centredLimitFlatComponentGen_of_children {n : ℕ}
    (hfib : CentredLimitFiberSurvivalStatementGen.{u} E n)
    (hprod : CentredLimitFlatProductComponentStatementGen.{u} E n) :
    CentredLimitFlatComponentStatementGen.{u} E n := by
  intro _ hP161 hdim h2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv
  obtain ⟨κ', hκ', c, q, hq, yinf, hcd, hint, hx, hsm, hid, hzero, htie, hcpl, hsurv⟩ :=
    hfib hdim h2 A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  exact hprod hP161 hdim h2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
    hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hcpl hsurv


/-! ## The two dimension-free steps under (b), with `ℝ²` replaced by `ℝᵏ` -/

section Leaves

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]

/-- **7b-3 with `k` translation directions.** Translations of a complete fiber by `ℝᵏ` give
compact closed balls (port of the proved `isCompact_closure_ball_of_translations`, `ℝ² ↦ ℝᵏ`;
Bamler III line 7146, `ℛ'⁰_t × ℝ^{n-2}` is complete). -/
theorem isCompact_closure_ball_of_translationsGen {k : ℕ} (g : SmoothRiemannianMetric (𝓡 d) M)
    (yb : M → EuclideanSpace ℝ (Fin k)) (Φ : M × EuclideanSpace ℝ (Fin k) → M)
    (hΦ : Continuous Φ) (h0 : ∀ x, yb (Φ (x, -yb x)) = 0)
    (hback : ∀ x, Φ (Φ (x, -yb x), yb x) = x)
    (hmove : ∀ x v, riemannianEDistOf g x (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖)
    (hlip : ∀ x x', edist (yb x) (yb x') ≤ riemannianEDistOf g x x')
    (hfib : ∀ (q' : M) (r : ℝ), IsCompact ({x | yb x = 0} ∩
      closure (riemannianBallOf g q' r)))
    (q : M) (r : ℝ) : IsCompact (closure (riemannianBallOf g q r)) := by
  set ρ : ℝ := ‖yb q‖ + max r 0 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hK := hfib q (max r 0 + ρ)
  have hS : IsCompact (Φ '' (({x | yb x = 0} ∩
      closure (riemannianBallOf g q (max r 0 + ρ))) ×ˢ Metric.closedBall 0 ρ)) :=
    (hK.prod (isCompact_closedBall _ _)).image hΦ
  refine hS.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS.isClosed)
  intro x hx
  have hx' : riemannianEDistOf g q x < ENNReal.ofReal r := hx
  have hr : 0 < r := by
    by_contra hr
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hr)] at hx'
    simp at hx'
  have hmax : max r 0 = r := max_eq_left hr.le
  have hdy : dist (yb x) (yb q) < r :=
    edist_lt_ofReal.1 ((hlip x q).trans_lt (by rwa [riemannianEDistOf_comm]))
  have hyx : ‖yb x‖ < ρ := by
    have := norm_sub_norm_le (yb x) (yb q)
    rw [dist_eq_norm] at hdy
    rw [hρ, hmax]
    linarith
  have hm := hmove x (-yb x)
  rw [norm_neg] at hm
  refine ⟨(Φ (x, -yb x), yb x), ⟨⟨h0 x, subset_closure ?_⟩, ?_⟩, hback x⟩
  · change riemannianEDistOf g q (Φ (x, -yb x)) < ENNReal.ofReal (max r 0 + ρ)
    calc riemannianEDistOf g q (Φ (x, -yb x))
        ≤ riemannianEDistOf g q x + riemannianEDistOf g x (Φ (x, -yb x)) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal ρ :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm) hx'
            (hm.trans (ENNReal.ofReal_le_ofReal hyx.le))
      _ = ENNReal.ofReal (max r 0 + ρ) := by rw [hmax, ENNReal.ofReal_add hr.le hρ0]
  · simpa [Metric.mem_closedBall, dist_zero_right] using hyx.le

end Leaves

/-- **(β) with slice dimension `d` and `k` translation directions: the flow-out chart**
(Bamler III lines 7143–7146; Bamler II Theorem 9.12, the flow-box chart). Port of the proved
`FlowOutTranslationChartStatement` (`d = 4`, `k = 2`). For an `H`-concentrated metric flow over
an interval with at least two points containing `(-3/4, -1/2)`, slice data `s₀, ȳ, Φ` on an
open set `S` of `SliceManifold F (-5/8) d` each of whose points lies on a regular chart over
`(-3/4, -1/2)` are carried by the flow-box chart over `S`, of dimension `d`. -/
def FlowOutTranslationChartStatementGen : Prop :=
  ∀ (d k : ℕ) {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}, F.IsHConcentrated H →
    I.OrdConnected → I.Nontrivial → Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ I →
    ∀ (S : Opens (SliceManifold F (-5 / 8) d)) (s₀ : S)
      (yb : S → EuclideanSpace ℝ (Fin k)) (Φ : S × EuclideanSpace ℝ (Fin k) → S),
    (∀ x ∈ S, ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-5 / 8 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
      c'.toSpaceTime (b, ⟨-5 / 8, h₁⟩) = ((x : F.regularPart) : F.SpaceTime)) →
    Continuous Φ → (∀ x, yb (Φ (x, -yb x)) = 0) → (∀ x, Φ (Φ (x, -yb x), yb x) = x) →
    (∀ x v, riemannianEDistOf ((SliceManifold.metric F (-5 / 8) d).restrictOpen S) x
      (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖) →
    (∀ x x', edist (yb x) (yb x') ≤
      riemannianEDistOf ((SliceManifold.metric F (-5 / 8) d).restrictOpen S) x x') →
    (∀ (q' : S) (r : ℝ), IsCompact ({x | yb x = 0} ∩
      closure (riemannianBallOf ((SliceManifold.metric F (-5 / 8) d).restrictOpen S) q' r))) →
    ∃ (c₁ : F.RegularChart) (q₁ : c₁.Carrier) (hq₁ : (-5 / 8 : ℝ) ∈ c₁.times)
      (yb' : c₁.Carrier → EuclideanSpace ℝ (Fin k))
      (Φ' : c₁.Carrier × EuclideanSpace ℝ (Fin k) → c₁.Carrier),
      c₁.dim = d ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c₁.times ∧
      c₁.toSpaceTime (q₁, ⟨-5 / 8, hq₁⟩) =
        (((s₀ : SliceManifold F (-5 / 8) d) : F.regularPart) : F.SpaceTime) ∧
      Continuous Φ' ∧ (∀ x, yb' (Φ' (x, -yb' x)) = 0) ∧ (∀ x, Φ' (Φ' (x, -yb' x), yb' x) = x) ∧
      (∀ x v, riemannianEDistOf (c₁.metric (-5 / 8)) x (Φ' (x, v)) ≤ ENNReal.ofReal ‖v‖) ∧
      (∀ x x', edist (yb' x) (yb' x') ≤ riemannianEDistOf (c₁.metric (-5 / 8)) x x') ∧
      ∀ (q' : c₁.Carrier) (r : ℝ), IsCompact ({x | yb' x = 0} ∩
        closure (riemannianBallOf (c₁.metric (-5 / 8)) q' r))

/-- **(β) in dimension `d`, proved** (verbatim port of `flowOutTranslationChart`). -/
theorem flowOutTranslationChartGen : FlowOutTranslationChartStatementGen.{u} := by
  intro d k I F H hF hI hIn hJI S s₀ yb Φ hS hΦ h0 hback hmove hlip hyfib
  have hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hF)
  have hJ : ∀ r ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), Ioo (-3 / 4 : ℝ) (-1 / 2) ∈ 𝓝[I] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
  have hsurv : ∀ x ∈ S, Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart) := by
    intro x hx r hr
    obtain ⟨c', b, h₁, hc'J, hb⟩ := hS x hx
    have hopen : ∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), s ∈ c'.openTimes := fun s hs =>
      ⟨hc'J hs, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hc'J)⟩
    have hφ : c'.toRegularPartChart ∈ (F.regularPartSpacetime hI hIn hcompat).atlas := ⟨c', rfl⟩
    have h := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := F.regularPartSpacetime hI hIn hcompat) (φ := c'.toRegularPartChart) hφ b
      (hopen _ neg_five_eighths_mem_window) (hopen r hr)
    have hx' : c'.toRegularPartChart (b, ⟨-5 / 8, hopen _ neg_five_eighths_mem_window⟩) =
        (x : F.regularPart) := Subtype.ext hb
    rw [hx'] at h
    exact h.mem_survivalTimes
  have hmet := MetricFlow.SliceManifold.flowBoxMetric_self hI hIn hcompat S
  refine ⟨MetricFlow.RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv, s₀,
    neg_five_eighths_mem_window, yb, Φ, rfl, subset_rfl,
    MetricFlow.RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ
      hsurv neg_five_eighths_mem_window s₀, hΦ, h0, hback, ?_, ?_, ?_⟩
  · rw [← hmet] at hmove
    exact hmove
  · rw [← hmet] at hlip
    exact hlip
  · rw [← hmet] at hyfib
    exact hyfib

/-! ## Child (b-α): the translations on the slice `-5/8`, and (b) over it -/

/-- **Child (b-α), (α) in dimension `n`: the translations on the slice `-5/8`** (Bamler III
lines 7129–7146). Port of `CentredLimitFlatTranslationSliceStatement` (`n = 4`, open: all 17 S1
leaves of `hprod` lie under it). With all binders of child (b), there are an open set `S` of the
`n`-dimensional slice manifold `SliceManifold R.flow (-5/8) n`, a point `s₀ ∈ S` over
`c₀(q₀, -5/8)`, a map `ȳ : S → ℝ^{n-2}` and a continuous `Φ : S × ℝ^{n-2} → S` such that every
point of `S` lies at time `-5/8` on a regular chart whose times contain `(-3/4, -1/2)`, and, for
the restricted slice metric `g = g_{-5/8}|_S`: `Φ(·, -ȳ)` moves every point into `{ȳ = 0}` and
`Φ(·, ȳ)` moves it back, `d_g(x, Φ(x, v)) ≤ |v|`, `ȳ` is `1`-Lipschitz, and `{ȳ = 0}` meets
every closed `g`-ball of `S` in a compact set.

*Why true.* Lines 7129–7131: `Lem_conv_P_star`, `Thm_limit_from_strong_splitting` (TeX 5331)
and Proposition 16.1 (TeX 5862, the binder) extend `y∞` from (a)'s chart to `ℛ_{(-∞,-1)}` with
orthonormal parallel gradients and complete gradient flows, `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}`
(eq. at 7133). Line 7136 and the flatness binder: the metric is constant on `(-3/4, -1/2)`.
Lines 7143–7145: (a)'s complete fiber and its survival carry `Σ⁰∞` to `ℛ'⁰_{-5/8} × {0}`.
`S = ℛ'⁰_{-5/8} × ℝ^{n-2}` (the slice of the component of `ℛ_{(-3/4,-1/2)}` through the worldline
of `x∞`), `Φ` the translations of the `ℝ^{n-2}`-factor, `ȳ = y∞|_S`: translations move by
exactly `|v|`, the projection of a Riemannian product is `1`-Lipschitz, and
`{ȳ = 0} = ℛ'⁰_{-5/8} × {0}` is complete and closed in `S` (Hopf–Rinow).

*Paper check.* `n = 2` (`k = 0`): `ℝ⁰`, so `Φ(x, 0) = x` (distance clause), `ȳ` is trivial,
and the clauses say that `S` (the slice of the flat component through the worldline) is
complete and lies on charts over `(-3/4, -1/2)`: lines 7142–7145 with `ℛ' = ℛ`. `n = 3`
(`k = 1`): `S = ℛ'⁰_{-5/8} × ℝ`, `Φ` the translations along the line. Not vacuous: flat `ℝⁿ`
rows with `y` linear give the static `ℝⁿ`, `S` the whole slice.

*Next split (S1's 17 `n = 4` leaves grouped by proof step; `n = 4` closer
`centredLimitFlatTranslationSlice_of_children''`, `CentredLimitParallelLinesChildren.lean:287`,
proved inputs α1′, α2b, αL, α3b′):*
(G1) the spacetime splitting node in dimension `n` (`CentredLimitSpacetimeSplittingStatement`;
Thm 15.50, l.5331–5434; leaves 1–12: S3′ slice action, S2′ tied lines/coordinate bound/base
change, Thm 15.50 completeness via the line-slice Green identity), feeding α2a′;
(G2) the fiber constancy κ1 (leaf 17, LinkStepCapture; Bamler II Thm 9.24, 9.31(c)), feeding
α3a′ via κ1, κ3; (G3) the level survival AC-L (leaves 13–16, l.7137–7143), feeding α3a′ via κ4.
*Size.* Beyond 400; port the α closer first over (G1)–(G3). -/
def CentredLimitFlatTranslationSliceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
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
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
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
    ∃ (S : Opens (SliceManifold R.flow (-5 / 8) n)) (s₀ : S) (hq' : (-5 / 8 : ℝ) ∈ c₀.times)
      (yb : S → EuclideanSpace ℝ (Fin (n - 2))) (Φ : S × EuclideanSpace ℝ (Fin (n - 2)) → S),
      (((s₀ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) =
        c₀.toSpaceTime (q₀, ⟨-5 / 8, hq'⟩) ∧
      (∀ x ∈ S, ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₁ : (-5 / 8 : ℝ) ∈ c'.times),
        Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-5 / 8, h₁⟩) = ((x : R.flow.regularPart) : R.flow.SpaceTime)) ∧
      Continuous Φ ∧ (∀ x, yb (Φ (x, -yb x)) = 0) ∧ (∀ x, Φ (Φ (x, -yb x), yb x) = x) ∧
      (∀ x v, riemannianEDistOf ((SliceManifold.metric R.flow (-5 / 8) n).restrictOpen S) x
        (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖) ∧
      (∀ x x', edist (yb x) (yb x') ≤
        riemannianEDistOf ((SliceManifold.metric R.flow (-5 / 8) n).restrictOpen S) x x') ∧
      ∀ (q' : S) (r : ℝ), IsCompact ({x | yb x = 0} ∩
        closure (riemannianBallOf ((SliceManifold.metric R.flow (-5 / 8) n).restrictOpen S)
          q' r))

/-- **Child (b) over child (b-α).** (b-α)'s slice data are obtained once; (β) in dimension `n`
(`flowOutTranslationChartGen`, `H`-concentration from the limit) makes them a regular chart
`c₁` over `(-3/4, -1/2)`; the flatness binder and the proved 7b-2
(`regularChartRicciFlatConstant`) make its metric constant there; 7b-3 with `ℝ^{n-2}`
(`isCompact_closure_ball_of_translationsGen`) gives compact closed balls at `-5/8`, moved to
every slice by constancy. Port of `centredLimitFlatProductComponent_of_children` and
`centredLimitFlatTranslationChart_of_children`. -/
theorem centredLimitFlatProductComponentGen_of_translationSlice {n : ℕ}
    (hα : CentredLimitFlatTranslationSliceStatementGen.{u} E n) :
    CentredLimitFlatProductComponentStatementGen.{u} E n := by
  intro _ hP161 hdim h2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  obtain ⟨S, s₀, hq', yb, Φ, hs₀, hS, hΦ, h0, hback, hmove, hlip, hyfib⟩ :=
    hα hP161 hdim h2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
      hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  obtain ⟨hI, hIn, hJ⟩ := iic_zero_window_facts hlim.2.1
  obtain ⟨c₁, q₁, hq₁, yb', Φ', hd, hti, hpt, hΦ', h0', hback', hmove', hlip', hyfib'⟩ :=
    flowOutTranslationChartGen n (n - 2) R.flow (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
      hI hIn hJ S s₀ yb Φ hS hΦ h0 hback hmove hlip hyfib
  have hc : ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ t' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
      c₁.metric t = c₁.metric t' :=
    regularChartRicciFlatConstant c₁ _ _ hti fun t ht q' => hRm c₁ t (hti ht) ht.2 hd q'
  refine ⟨c₁, q₁, hq₁, hq', hd, hti, hc, fun t ht q' r => ?_, hpt.trans hs₀⟩
  rw [hc t ht _ neg_five_eighths_mem_window]
  exact isCompact_closure_ball_of_translationsGen (c₁.metric (-5 / 8)) yb' Φ' hΦ' h0' hback'
    hmove' hlip' hyfib' q' r

/-- **`CentredLimitFlatComponentStatementGen` over (a) and (b-α).** -/
theorem centredLimitFlatComponentGen_of_fiber_translationSlice {n : ℕ}
    (hfib : CentredLimitFiberSurvivalStatementGen.{u} E n)
    (hα : CentredLimitFlatTranslationSliceStatementGen.{u} E n) :
    CentredLimitFlatComponentStatementGen.{u} E n :=
  centredLimitFlatComponentGen_of_children hfib
    (centredLimitFlatProductComponentGen_of_translationSlice hα)

end RicciFlow.Bamler.Structure
