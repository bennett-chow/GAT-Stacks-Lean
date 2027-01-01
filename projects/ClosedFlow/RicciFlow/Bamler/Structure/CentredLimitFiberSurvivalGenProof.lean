/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentGenSplit
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren

/-! # Child (a) of the flat component in dimension `n` (7a-Gen), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7142. Target: `CentredLimitFiberSurvivalStatementGen E n`
(`CentredLimitFlatComponentGenSplit.lean:114`). Units and pointing as there: the rows
`CentredSplitRowsGen.pastLimitRow` are pointed at `(pᵢ, sᵢ + 1/2)`, and the centre `(pᵢ, sᵢ)`
sits at shifted time `-1/2`; the rows are read at row time `sᵢ`.

## The `n = 4` model and the classification

`centredLimitFiberSurvival_of_component` (`CentredLimitFiberSurvivalComponent.lean:31`) closes
`n = 4` over 7a-1 tie (`CentredLimitFiberSurvivalChildren.lean:146`), 7a-2 identities (`:192`),
7a-3 tube (`:251`) and P2 (`CentredLimitComponentForwardSurvival.lean:108`, proved over 7a-4
floor `:306`, the centre survival and the open/closed child). Every one of these four is stated
over the `n = 4` bundle `CentredPastRows` (`h.limitRow`, `zᵢ`, `Fin 2`, `c.dim = 4`), so none is
reused unchanged; each needs a row-glue port. Their `n = 4` proof trees are 234 (tie, over
pointwise + smooth children), 199 (identities, over the space-time tie and the chart-slice
limit), 468 (tube children, over 7a-2, the slice floor, the slice component survival and the
dimension-parametric `SliceSplitIdentitiesStatement`, `ParallelLevelTubeStatement`,
`RetractionProperLevelStatement`) and about 900 (P2: 338 + 231 + the open/closed 213, the
death density 301, the transport 166, plus `centredLimitHalfRadiusSmoothNbhd`) lines, each over
further row-glue children. That is past the job size, so this file closes the target over three
named Gen children:

* (a1) `CentredLimitSplitTieStatementGen`: port of 7a-1;
* (a2) `CentredLimitTieIdentitiesStatementGen`: port of 7a-2;
* (a3) `CentredLimitFiberTubeSurvivalStatementGen`: 7a-3 and P2 together (the tube chart with
  the compact fiber, and survival of every fiber point of that chart); it is the `n = 4`
  assembly lines 44–64 applied to ports of 7a-3 and P2, so it splits into those two ports
  (the tube's preconnected fiber puts each fiber point in the component through `x∞`).

`centredLimitFiberSurvivalGen_of_children` is the port of the `n = 4` assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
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

/-- The normalized splitting coordinates vanish at the pole point (any `k`). -/
theorem centredSplitCoordGen_self {M : Type*} {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (y : Fin k → ℝ → M → ℝ) (t : ℝ) (q : M) (a : Fin k) :
    centredSplitCoordGen B y t q a q = 0 := by
  simp [centredSplitCoordGen, splittingLinearAction, poleShiftedCoordinates]

/-! ## Vocabulary -/

/-- **The tie in dimension `n`** (port of `CentredLimitSplitTie`,
`CentredLimitFiberSurvivalChildren.lean:99`). The function `yfun` on the space-time of the
limit is, on the slice `-1/2` of every regular chart of dimension `n` with `-1/2` an interior
chart time, smooth, and the pointwise limit along `κ` of the rows' normalized splitting
coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` read at row time `sᵢ`, along every row sequence converging
within `C` to the chart point. Values of `yfun` off these chart slices are never read. -/
def CentredLimitSplitTieGen [NeZero (Module.finrank ℝ E)] {n : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    {h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D} {Y : ℝ}
    {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ) : Prop :=
  ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
    (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n →
    (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))) ∧
    ∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ j))).data.M),
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) xs (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) →
      ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ j))) (y (φ (κ j))) (s (φ (κ j)))
        (p (φ (κ j))) a (xs j)) atTop (𝓝 (yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))))

/-! ## The children -/

/-- **Child (a1), 7a-1 in dimension `n`: the tied coordinate limit** (Bamler III lines
7127–7129, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`). Port of
`CentredLimitSplitTieStatement` (`CentredLimitFiberSurvivalChildren.lean:146`, proved at `n = 4`
by `centredLimitSplitTie`, `Prop171FourFrontierV12.lean:43`, over
`centredLimitSplitTie_of_children`, `CentredLimitSplitTieProof.lean:214`). With all binders of
the target, along a further subsequence `κ'` of the Claim's `κ` there is a single `y∞` on the
limit space-time tied to the rows along `κ ∘ κ'`.

*Why true.* As at `n = 4` with `n - 2` coordinates: the normalized splitting maps are heat
solutions on the regular window around `sᵢ`, locally uniformly bounded with all derivatives on
`P*`-neighbourhoods (`Lem_splitting_map_HE_control_beyond`); the slice convergence of the rows on
regular chart slices and a diagonal subsequence give a `C^∞_loc` limit (`Lem_conv_P_star`).
*Paper check.* `n = 2`: `Fin 0`, the tie is only the (empty) smoothness and limit clauses, so
`κ' = id` and the empty `yfun` witness it. `n = 3`: one coordinate. -/
def CentredLimitSplitTieStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
      CentredLimitSplitTieGen C (κ ∘ κ') yfun

/-- **Child (a2), 7a-2 in dimension `n`: the identities of the tied limit at the slice `-1/2`**
(Bamler III lines 7130–7131, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`). Port
of `CentredLimitTieIdentitiesStatement` (`CentredLimitFiberSurvivalChildren.lean:192`, proved at
`n = 4` by `centredLimitTieIdentities`, `Prop171FourFrontierV12.lean:35`, over
`centredLimitTieIdentities_of_children`, `CentredLimitTieIdentitiesProof.lean:181`). For every
tied `y∞`, on every regular chart of dimension `n` with `-1/2` an interior chart time, the
slice functions `y∞ ∘ c(·, -1/2)` have orthonormal gradients and vanishing Hessians.

*Why true.* As at `n = 4`: the strong splitting integrals of the rows (`CentredSplitRowsGen`,
the split clause on the window before `sᵢ`) give `⟨∇y∞ᵃ, ∇y∞ᵇ⟩ = δᵃᵇ` and `∇²y∞ = 0` on slices
`s < -1/2`, and continuity in time of the smooth limit carries both to `-1/2`.
*Paper check.* `n = 2`: `Fin 0`, both clauses are empty. `n = 3`: one unit parallel gradient. -/
def CentredLimitTieIdentitiesStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n →
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q'
          (gradientFun (c.metric (-1 / 2)) (fun q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)))
            q')
          (gradientFun (c.metric (-1 / 2)) (fun q'' => yfun b (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)))
            q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2))
          (fun q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩))) q' = 0

/-- **Child (a3), 7a-3 and P2 in dimension `n`: the tube chart with the complete fiber, and the
survival of its fiber points** (Bamler III lines 7139–7142). Ports of
`CentredLimitFiberTubeStatement` (`CentredLimitFiberSurvivalChildren.lean:251`, proved at
`n = 4` over `centredLimitFiberTube_of_children`, `CentredLimitFiberTubeChildren.lean:402`) and
`CentredLimitComponentForwardSurvivalStatement` (`CentredLimitComponentForwardSurvival.lean:108`,
proved at `n = 4` by `centredLimitComponentForwardSurvival_of_floor`,
`CentredLimitCentreForwardSurvivalClosed.lean:35`, over 7a-4). For every tied `y∞`, there is a
regular chart `c` of dimension `n` with `-1/2` an interior chart time, through
`x∞ = c₀(q₀, -1/2)`, whose fiber `{y∞ ∘ c(·, -1/2) = 0}` meets every closed slice ball about the
point over `x∞` in a compact set, and every point of that fiber lies, at time `-1/2`, on a
regular chart whose times contain `(-3/4, -1/4)`.

*Why true.* 7a-3: `Σ⁰∞`, the component through `x∞` of `y∞⁻¹(0) ∩ ℛ_{-1/2}`, is a totally
geodesic `2`-dimensional submanifold (by (a2)) with the uniform floor `r̃ ≥ 1/2` passed from the
rows' `fiberFloorGen (n - 2)` (line 7141), hence complete, and the tube `Σ⁰∞ × B^{n-2}_ρ` flowed
over a short time interval is the chart `c`, whose fiber is `Σ⁰∞ × {0}`: connected, with compact
closed-ball traces. P2: survival on `[-1/2, -1/4)` holds at the centre and is open and closed on
the connected fiber (Bamler II Theorem 9.58 at radius `r' < 1/2`, line 7142,
`SYNChangeBaseConv`). The `n = 4` assembly (`CentredLimitFiberSurvivalComponent.lean:44–64`)
derives this child from the two ports.
*Paper check.* `n = 2`: `Fin 0`, the fiber is the whole chart slice, the chart is the complete
component of `ℛ_{-1}` through `x∞` (the floor on the whole `Dᵢ`-balls), and every point
survives. `n = 3`: `Σ⁰∞` a complete flat surface in a `3`-dimensional tube. -/
def CentredLimitFiberTubeSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) ∧
      ∀ q' : c.Carrier, (∀ a, yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) = 0) →
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
            c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)

/-! ## The assembly -/

/-- **7a-Gen (`CentredLimitFiberSurvivalStatementGen`) over (a1), (a2), (a3)** (port of
`centredLimitFiberSurvival_of_component`, `CentredLimitFiberSurvivalComponent.lean:31`). The tie
gives `κ'` and `y∞`; (a3) gives the chart `c` through `x∞`; smoothness and the tie at `c` are
(a1), the identities are (a2). The zero at the point over `x∞` is the tie at the centres `pᵢ`,
whose normalized coordinates vanish; survival on the window `(-3/4, -1/4) ⊇ uIcc t (-1/2)` is
(a3). -/
theorem centredLimitFiberSurvivalGen_of_children {n : ℕ}
    (htie : CentredLimitSplitTieStatementGen.{u} E n)
    (hid : CentredLimitTieIdentitiesStatementGen.{u} E n)
    (htube : CentredLimitFiberTubeSurvivalStatementGen.{u} E n) :
    CentredLimitFiberSurvivalStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨κ', hκ', yfun, hT⟩ :=
    htie hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨c, q, hq, hcd, hint, hx, hcpt, hsurv⟩ :=
    htube hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT
  obtain ⟨hsm, htc⟩ := hT c hq hint hcd
  have hconv' : CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
      (fun j => p (φ (κ (κ' j)))) (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) := by
    rw [hx]
    exact hconv.comp hκ'
  have hzero : ∀ a, yfun a (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) = 0 := by
    intro a
    refine tendsto_nhds_unique (htc q _ hconv' a) ?_
    simp only [Function.comp_apply, centredSplitCoordGen_self]
    exact tendsto_const_nhds
  refine ⟨κ', hκ', c, q, hq, fun a q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)), hcd, hint,
    hx, hsm, fun {_} => hid hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d
      hc₀t hconv κ' hκ' yfun hT c hq hint hcd, hzero, htc, hcpt, ?_⟩
  intro q' hq' t ht
  obtain ⟨c', q'', h₁, hwin, heq⟩ := hsurv q' hq'
  have hhalfmem : (-1 / 2 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by norm_num
  exact ⟨c', q'', h₁, hwin ht, (ordConnected_Ioo.uIcc_subset ht hhalfmem).trans hwin, heq⟩

end RicciFlow.Bamler.Structure
