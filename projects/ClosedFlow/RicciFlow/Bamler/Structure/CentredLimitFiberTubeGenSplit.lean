/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitTieIdentitiesGenProof
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren

/-! # Child (a3) of the fiber survival in dimension `n`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7139–7142: "the component `Σ⁰∞` of `Σ∞` that contains `x∞` is complete and every point of
`Σ⁰∞` survives within `ℛ` until any time of `(-3/2, -1/2)`" (paper units `t₀ = -1`, `r² = 2`;
here the centre is at `-1/2` and the window is `(-3/4, -1/4)`). Target:
`CentredLimitFiberTubeSurvivalStatementGen E n` (`CentredLimitFiberSurvivalGenProof.lean:197`).

The `n = 4` model is open as well: `centredLimitFiberSurvival_of_component`
(`CentredLimitFiberSurvivalComponent.lean:31`) uses 7a-3 (`CentredLimitFiberTubeStatement`,
closed over open children by `centredLimitFiberTube_of_children`,
`CentredLimitFiberTubeChildren.lean:402`) and P2
(`CentredLimitComponentForwardSurvivalStatement`). Here:

* `CentredLimitFiberTubeStatementGen`, the port of 7a-3, is closed by
  `centredLimitFiberTubeGen_of_children` (port of the `n = 4` assembly) over the proved (a2)
  `centredLimitTieIdentitiesGen`, the three dimension-generic open children of the `n = 4` tree
  (`SliceSplitIdentitiesStatement`, `ParallelLevelTubeStatement`,
  `RetractionProperLevelStatement`, used at `(n, n - 2)`) and two new Gen children:
  (a3-i) `CentredLimitSliceFiberFloorStatementGen` and
  (a3-ii) `CentredLimitSliceComponentSurvivalStatementGen`;
* (a3-iii) `CentredLimitComponentForwardSurvivalStatementGen`, the port of P2;
* `centredLimitFiberTubeSurvivalGen_of_children`: (a3) over the tube and (a3-iii), the port of
  `CentredLimitFiberSurvivalComponent.lean:44–64` (the preconnected fiber lies in the component
  through the point over `x∞`, where `y∞` vanishes by the tie at the centres);
* `centredLimitFiberTubeSurvivalGen_of_slice`: the composite.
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

/-! ## The statements -/

/-- **7a-3 in dimension `n`: the tube chart with the complete fiber** (port of
`CentredLimitFiberTubeStatement`, `CentredLimitFiberSurvivalChildren.lean:251`; Bamler III lines
7140–7142). For every tied `y∞`, a regular chart `c` of dimension `n` with `-1/2` an interior
chart time passes through `x∞ = c₀(q₀, -1/2)`; its fiber `{y∞ ∘ c(·, -1/2) = 0}` is preconnected
and meets every closed slice ball about the point over `x∞` in a compact set.

*Why true.* As at `n = 4` with `n - 2` coordinates: `Σ⁰∞` is a totally geodesic surface (the
identities (a2)), with the uniform floor passed from the rows' `fiberFloorGen (n - 2)`, hence
complete; the normal tube `Σ⁰∞ × B^{n-2}_ρ` flowed over `(-1/2 - ρ², -1/2 + ρ²)` is `c`, with
fiber `Σ⁰∞ × {0}`. *Paper check.* `n = 2`: `Fin 0`, the fiber is the whole chart slice, the
complete component of `ℛ_{-1/2}` through `x∞`. -/
def CentredLimitFiberTubeStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times),
      c.dim = n ∧ (-1 / 2 : ℝ) ∈ interior c.times ∧
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∧
      IsPreconnected {q' | ∀ a, yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) = 0} ∧
      ∀ r : ℝ, IsCompact ({q' | ∀ a, yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))

/-- **Child (a3-i): the fiber floor on the slice manifold in dimension `n`** (port of
`CentredLimitSliceFiberFloorStatement`, `CentredLimitFiberTubeChildren.lean:220`; Bamler III
line 7141 and the first half of line 7142, assumption (v) of `Lem_improve_rrm_10`). With the
binders of 7a-3 and the point `s₀` of `N = SliceManifold R.flow (-1/2) n` over `x∞`, every point
`x'` of the component `Σ⁰∞` through `s₀` of `{y∞ ∘ val = 0}` is, along a further subsequence
`κ''`, a within-`C` limit of row points `x'ᵢ` with `r_Rm(x'ᵢ, sᵢ) ≥ 1/2`.

*Why true.* `Σ⁰∞` is a component of a regular level (orthonormal gradients), so a smooth path
`γ` in the level joins `s₀` to `x'`. The `C¹_loc` convergence of the normalized coordinates
`Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` to `y∞` near `γ` (the tie) and the implicit function theorem lift `γ` to
paths in the row fibers `{yᵢ(sᵢ, ·) = yᵢ(sᵢ, pᵢ)}` from `pᵢ`, of length `≤ ℓ(γ) + 1 < Dᵢ` for large
`i`; the source floor `fiberFloorGen (n - 2)` (`IntrinsicFiberFloorAtGen` on the intrinsic
`Dᵢ`-ball about `pᵢ`) gives `r_Rm ≥ 1/2` at their endpoints. Size: the `n = 4` estimate
250–380 (cover of `γ` by charts, then the chart form 7a-4), with `n - 2` coordinates.
*Paper check.* Not vacuous (flat rows `ℝ²×ℝ^{n-2}`: `Σ⁰∞ = ℝ² × {0}`, radius `∞`). `n = 2`:
`Σ⁰∞` is the component of `N` through `s₀` and the floor is on the whole `Dᵢ`-balls. The
restriction to the component through `s₀` is necessary (other components carry no floor). -/
def CentredLimitSliceFiberFloorStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∀ s₀ : SliceManifold R.flow (-1 / 2) n,
      ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    ∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) n |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ xs : ∀ j, (X (φ (κ (κ' (κ'' j))))).data.M,
        (∀ j, ENNReal.ofReal (1 / 2) ≤
          curvatureRadius (X (φ (κ (κ' (κ'' j))))).data.S (xs j) (s (φ (κ (κ' (κ'' j)))))) ∧
        CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) xs
          ((x' : R.flow.regularPart) : R.flow.SpaceTime)

/-- **Child (a3-ii): uniform survival of the floored component in dimension `n`** (port of
`CentredLimitSliceComponentSurvivalStatement`, `CentredLimitFiberTubeChildren.lean:278`;
Bamler III line 7142, Bamler II `SYNConvParabNbhd`, Theorem 9.58). With the binders of 7a-3,
`s₀` over `x∞`, and the floor of (a3-i) at every point of `Σ⁰∞`: there is `ρ ∈ (0, 1/2)` such
that every `ρ`-ball of `N` about a point of `Σ⁰∞` is relatively compact, and every point of `N`
within `ρ` of `Σ⁰∞` lies at time `-1/2` on a regular chart whose times contain
`(-1/2 - ρ², -1/2 + ρ²)`.

*Why true.* As at `n = 4`: the floor gives the rows' radius `≥ 1/2` along `Σ⁰∞`; Theorem 9.58
gives, for `A < 1/2`, unscathed `P(x'; A, -A²)` with relatively compact `B(x', A)` at each point
of `Σ⁰∞`, and the forward half by the open/closed argument on the connected `Σ⁰∞` (as in
(a3-iii)); take `ρ < A` and charts over `P(x'; A, -A², A²)` containing the `ρ`-ball. Size: the
`n = 4` estimate 300–400; the dimension enters only through `SliceManifold _ _ n`.
*Paper check.* Not vacuous (flat rows; every ball survives on `(-∞, 0)`). `ρ < 1/2` keeps the
window inside `(-3/4, -1/4)`. One `ρ` for all of `Σ⁰∞` (the uniformity the tube needs). -/
def CentredLimitSliceComponentSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∀ s₀ : SliceManifold R.flow (-1 / 2) n,
      ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    (∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) n |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ xs : ∀ j, (X (φ (κ (κ' (κ'' j))))).data.M,
        (∀ j, ENNReal.ofReal (1 / 2) ≤
          curvatureRadius (X (φ (κ (κ' (κ'' j))))).data.S (xs j) (s (φ (κ (κ' (κ'' j)))))) ∧
        CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) xs
          ((x' : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
      (∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) n |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
        IsCompact (closure (riemannianBallOf (SliceManifold.metric R.flow (-1 / 2) n) x' ρ))) ∧
      ∀ z' : SliceManifold R.flow (-1 / 2) n, (∃ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) n |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
        riemannianEDistOf (SliceManifold.metric R.flow (-1 / 2) n) x' z' < ENNReal.ofReal ρ) →
      ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        Ioo (-1 / 2 - ρ ^ 2) (-1 / 2 + ρ ^ 2) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((z' : R.flow.regularPart) : R.flow.SpaceTime)

/-- **Child (a3-iii), P2 in dimension `n`: the half-radius chart at every point of the fiber
component** (port of `CentredLimitComponentForwardSurvivalStatement`,
`CentredLimitComponentForwardSurvival.lean:108`; Bamler III lines 7139–7142). With the binders
of 7a-3, a chart `c` of dimension `n` with `-1/2` an interior chart time and a point `q` with
`c(q, -1/2) = x∞`: every point `q'` of the component through `q` of `{y∞ ∘ c(·, -1/2) = 0}` lies
at time `-1/2` on a regular chart `c'` whose times contain `(-3/4, -1/4)`.

*Why true.* As at `n = 4` (where P2 is closed by `centredLimitComponentForwardSurvival_of_floor`
over the chart floor 7a-4, the centre case and the open/closed child): each point of the
component is a limit of row points with `r_Rm ≥ 1/2` (the floor, as in (a3-i)); survival on
`[-1/2, -1/4)` holds at `q` (the Claim of the proof: `P(x∞; √2, -T⁻, T⁺)` unscathed in paper
units) and is open and closed along the connected component (Theorem 9.58 at radii
`r' ∈ (1/4, 1/2)`); backward survival is Theorem 9.58 directly. A ball `B(x', 1/8)` then survives
on all of `(-3/4, -1/4)` (union over `r' < 1/2`), giving `c'`. Size: the `n = 4` tree, about 900
lines over row-glue children; to be split next.
*Paper check.* Not vacuous (flat rows: `c'` the whole `ℝⁿ` chart over `(-1, 0)`). Restricting to
the component through `x∞` is necessary (other components may die: a neck may pinch out). -/
def CentredLimitComponentForwardSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      ∀ q' ∈ connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
      ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hc⟩)

/-! ## The assemblies -/

/-- **7a-3 in dimension `n` over its children** (port of `centredLimitFiberTube_of_children`,
`CentredLimitFiberTubeChildren.lean:402`). The point `s₀` of the slice manifold over `x∞` is the
slice of `c₀`; `y∞(s₀) = 0` is the tie at the centres. `u = y∞ ∘ val` is smooth on `N` with the
identities of `SliceSplitIdentitiesStatement` at `(n, n - 2)`, fed by the proved (a2)
`centredLimitTieIdentitiesGen`. (a3-i) gives the floor along `Σ⁰∞`, (a3-ii) the uniform `ρ`;
`ParallelLevelTubeStatement` the tube `U` with its retraction, `RetractionProperLevelStatement`
the compactness on `U`; the proved flow box `exists_regularChart_of_sliceOpens_fiber` the
chart. -/
theorem centredLimitFiberTubeGen_of_children {n : ℕ}
    (hslice : SliceSplitIdentitiesStatement.{u})
    (hfl : CentredLimitSliceFiberFloorStatementGen.{u} E n)
    (hsv : CentredLimitSliceComponentSurvivalStatementGen.{u} E n)
    (htube : ParallelLevelTubeStatement.{u})
    (hprop : RetractionProperLevelStatement.{u}) :
    CentredLimitFiberTubeStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT
  obtain ⟨hI, hIn, -⟩ := iic_zero_window_facts hlim.2.1
  have hIt : R.times ∈ 𝓝 (-1 / 2 : ℝ) := by
    rw [hlim.2.1]
    exact Iic_mem_nhds (by norm_num)
  have hint₀ : (-1 / 2 : ℝ) ∈ interior c₀.times :=
    interior_mono hc₀t (by rw [interior_Ioo]; constructor <;> norm_num)
  have hop₀ : (-1 / 2 : ℝ) ∈ c₀.openTimes :=
    ⟨hq₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint₀)⟩
  let s₀ : SliceManifold R.flow (-1 / 2) n := c₀.toSliceManifold hop₀ hc₀d q₀
  have hs₀ : ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) =
      c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) := rfl
  have hzero : ∀ a, yfun a ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = 0 := by
    intro a
    rw [hs₀]
    obtain ⟨-, htc⟩ := hT c₀ hq₀ hint₀ hc₀d
    refine tendsto_nhds_unique (htc q₀ _ (hconv.comp hκ') a) ?_
    simp only [Function.comp_apply, centredSplitCoordGen_self]
    exact tendsto_const_nhds
  have hsm : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z' : SliceManifold R.flow (-1 / 2) n =>
      yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) := fun a =>
    contMDiff_sliceManifold_of_charts R.flow hIt (yfun a) fun c hc hint hcd =>
      (hT c hc hint hcd).1 a
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have := SliceManifold.sigmaCompactSpace (F := R.flow) (t := (-1 / 2 : ℝ)) (n := n) hI hIn
  obtain ⟨hON, hHess⟩ := hslice R.flow hI hIn (-1 / 2) n (n - 2) hIt yfun
    (fun c hc hint hcd => centredLimitTieIdentitiesGen hdim hn A X y s p B δ D h Y hent φ R C
      hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd)
    (fun c hc hint hcd => (hT c hc hint hcd).1)
  have hfloor := hfl hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' yfun hT s₀ hs₀
  obtain ⟨ρ, hρ, hρ2, hcb, hsurv⟩ := hsv hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT s₀ hs₀ hfloor
  obtain ⟨U, hx₀, hnb, hpre, π, hπ0, hπfix, hπlip, δ', hδ', hball⟩ :=
    htube n (n - 2) (SliceManifold R.flow (-1 / 2) n) (SliceManifold.metric R.flow (-1 / 2) n)
      (fun a z' => yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) hsm hON hHess s₀
      hzero ρ hρ hcb
  have hclosed : IsClosed {z' : U | ∀ a, yfun a
      (((z' : SliceManifold R.flow (-1 / 2) n) : R.flow.regularPart) : R.flow.SpaceTime) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a =>
      isClosed_eq ((hsm a).continuous.comp continuous_subtype_val) continuous_const
  have hcpt := hprop n U ((SliceManifold.metric R.flow (-1 / 2) n).restrictOpen U) _ hclosed π
    hπ0 hπfix hπlip δ' hδ' hball ⟨s₀, hx₀⟩ hzero
  have hJI : Ioo (-1 / 2 - ρ ^ 2) (-1 / 2 + ρ ^ 2) ⊆ R.times := by
    rw [hlim.2.1]
    intro r hr
    have : ρ ^ 2 < 1 / 4 := by nlinarith
    exact show r ≤ 0 by linarith [hr.2]
  obtain ⟨c, q, hq, hcd, hct, hcx, hcpre, hccpt⟩ := exists_regularChart_of_sliceOpens_fiber R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hI hIn (pow_pos hρ 2) hJI U ⟨s₀, hx₀⟩
    (fun x hx => hsurv x (hnb x hx)) yfun hpre hcpt
  have hρ0 := pow_pos hρ 2
  refine ⟨c, q, hq, hcd, interior_mono hct ?_, hcx.trans hs₀, hcpre, hccpt⟩
  rw [interior_Ioo]
  constructor <;> linarith

/-- **(a3) over the tube and P2 in dimension `n`** (port of
`CentredLimitFiberSurvivalComponent.lean:44–64`). The tube gives the chart `c` through `x∞` with
preconnected fiber and compact traces; `y∞` vanishes at the point `q` over `x∞` (the tie at the
centres, whose normalized coordinates vanish), so the fiber lies in its component through `q`,
where (a3-iii) gives the charts over `(-3/4, -1/4)`. -/
theorem centredLimitFiberTubeSurvivalGen_of_children {n : ℕ}
    (htube : CentredLimitFiberTubeStatementGen.{u} E n)
    (hcomp : CentredLimitComponentForwardSurvivalStatementGen.{u} E n) :
    CentredLimitFiberTubeSurvivalStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT
  obtain ⟨c, q, hq, hcd, hint, hx, hpre, hcpt⟩ :=
    htube hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT
  obtain ⟨-, htc⟩ := hT c hq hint hcd
  have hconv' : CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
      (fun j => p (φ (κ (κ' j)))) (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) := by
    rw [hx]
    exact hconv.comp hκ'
  have hzero : ∀ a, yfun a (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) = 0 := by
    intro a
    refine tendsto_nhds_unique (htc q _ hconv' a) ?_
    simp only [Function.comp_apply, centredSplitCoordGen_self]
    exact tendsto_const_nhds
  refine ⟨c, q, hq, hcd, hint, hx, hcpt, fun q' hq' => ?_⟩
  exact hcomp hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT c hq hint hcd q hx q' (hpre.subset_connectedComponentIn hzero subset_rfl hq')

/-- **(a3) in dimension `n` over (a3-i), (a3-ii), (a3-iii)** and the three dimension-generic
children of the `n = 4` tube tree. -/
theorem centredLimitFiberTubeSurvivalGen_of_slice {n : ℕ}
    (hslice : SliceSplitIdentitiesStatement.{u})
    (hfl : CentredLimitSliceFiberFloorStatementGen.{u} E n)
    (hsv : CentredLimitSliceComponentSurvivalStatementGen.{u} E n)
    (htube : ParallelLevelTubeStatement.{u})
    (hprop : RetractionProperLevelStatement.{u})
    (hcomp : CentredLimitComponentForwardSurvivalStatementGen.{u} E n) :
    CentredLimitFiberTubeSurvivalStatementGen.{u} E n :=
  centredLimitFiberTubeSurvivalGen_of_children
    (centredLimitFiberTubeGen_of_children hslice hfl hsv htube hprop) hcomp

end RicciFlow.Bamler.Structure
