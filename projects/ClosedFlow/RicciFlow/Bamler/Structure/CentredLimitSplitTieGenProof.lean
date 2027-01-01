/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalGenProof

/-! # Child (a1) in dimension `n`, the tied coordinate limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`). Target:
`CentredLimitSplitTieStatementGen E n` (`CentredLimitFiberSurvivalGenProof.lean:96`). Units and
pointing as there: the rows `CentredSplitRowsGen.pastLimitRow` are pointed at `(pᵢ, sᵢ + 1/2)`,
the centre `(pᵢ, sᵢ)` sits at shifted time `-1/2`, and the rows are read at row time `sᵢ`.

## Classification of the `n = 4` tree

At `n = 4` the target is `centredLimitSplitTie` (`Prop171FourFrontierV12.lean:43`), i.e.
`centredLimitSplitTie_of_children` (`CentredLimitSplitTieProof.lean:214`, the 21-line
assembly) over

* 7a-1a `CentredLimitSplitPointwiseStatement` (`CentredLimitSplitTieProof.lean:132`), proved by
  `centredLimitSplitPointwise_of_children` (`CentredLimitSplitPointwiseProof.lean:177`) over
  DenseReach (`CentredLimitRowKernelTransferProof.lean:93`, `CentredLimitSplitDenseReachProof`)
  and DenseExtend (`CentredLimitSplitDenseExtendChildren.lean:312`, over GradBound
  `CentredLimitSplitGradPointwiseProof.lean:374` and RowDistance
  `CentredLimitSplitRowDistanceProof.lean:59`); about 1050 lines;
* 7a-1b `CentredLimitSplitSmoothStatement` (`CentredLimitSplitTieProof.lean:180`), proved by
  `centredLimitSplitSmooth_of_spaceTimeSlice` (`CentredLimitFiberLiftChildren.lean:275`) over
  the space-time slice child `CentredLimitTieSpaceTimeSliceStatement`
  (`CentredLimitPastSplittingPrime.lean:380`, the chart-family / jet-bound / coordinate-PDE tree
  of `Prop171FourFrontierV9.lean:61`).

All of these are stated over the `n = 4` bundle `CentredPastRows` (`h.limitRow`, `zᵢ`, `Fin 2`,
`c.dim = 4`), so none is reused unchanged. The assembly is ported here
(`centredLimitSplitTieGen_of_children`); the two children are ported as named Gen Props:

* (a1-P) `CentredLimitSplitPointwiseStatementGen`, port of 7a-1a;
* (a1-S) `CentredLimitSplitSmoothStatementGen`, port of 7a-1b.

Port dictionary: `h.limitRow Y hent ↦ h.pastLimitRow Y hent`, `Fin 2 ↦ Fin (n - 2)`,
`c.dim = 4 ↦ c.dim = n`, row time `(z i).time ↦ s i`, `centredSplitCoord ↦ centredSplitCoordGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary -/

/-- **The point tie in dimension `n`** (port of `CentredLimitPointTie`,
`CentredLimitSplitTieProof.lean:66`). At the space-time point `x` of the limit, the value `v`
is the limit along `κ` of the rows' normalized splitting coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` read
at row time `sᵢ`, along every row sequence converging within `C` to `x` at shifted time
`-1/2`. -/
def CentredLimitPointTieGen [NeZero (Module.finrank ℝ E)] {n : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    {h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D} {Y : ℝ}
    {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (v : Fin (n - 2) → ℝ) (x : R.flow.SpaceTime) : Prop :=
  ∀ xs : ∀ j, (X (φ (κ j))).data.M, CentredLimitPointsConverge C κ (fun _ => -1 / 2) xs x →
    ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ j))) (y (φ (κ j))) (s (φ (κ j)))
      (p (φ (κ j))) a (xs j)) atTop (𝓝 (v a))

/-- **The tied value is pinned at a reached point** (port of `CentredLimitPointTie.unique`). -/
theorem CentredLimitPointTieGen.unique [NeZero (Module.finrank ℝ E)] {n : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    {h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D} {Y : ℝ}
    {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    {κ : ℕ → ℕ} {v v' : Fin (n - 2) → ℝ} {x : R.flow.SpaceTime}
    (hv : CentredLimitPointTieGen C κ v x) (hv' : CentredLimitPointTieGen C κ v' x)
    {xs : ∀ j, (X (φ (κ j))).data.M}
    (hxs : CentredLimitPointsConverge C κ (fun _ => -1 / 2) xs x) :
    v = v' :=
  funext fun a => tendsto_nhds_unique (hv xs hxs a) (hv' xs hxs a)

/-! ## The children -/

/-- **Child (a1-P), 7a-1a in dimension `n`: the diagonal pointwise limit** (Bamler III lines
7127–7129, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II Theorem 9.31).
Port of `CentredLimitSplitPointwiseStatement` (`CentredLimitSplitTieProof.lean:132`, proved at
`n = 4` by `centredLimitSplitPointwise_of_children`, `CentredLimitSplitPointwiseProof.lean:177`,
over DenseReach and DenseExtend = GradBound + RowDistance; about 1050 lines). With all binders
of (a1), there is one further subsequence `κ'` of `κ` such that at every point `c(q', -1/2)`
of every regular chart slice (dimension `n`, `-1/2` an interior chart time) some value is tied
along `κ ∘ κ'` (`CentredLimitPointTieGen`).

*Why true.* As at `n = 4` with `n - 2` coordinates: the normalized maps `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))`
are strong splitting maps and heat solutions on the window around `sᵢ`
(`CentredSplitRowsGen`), locally uniformly bounded and Lipschitz at row time `sᵢ` near the
chart images (`Lem_splitting_map_HE_control_beyond`, the radius floor of
`limitRowSliceEngine`); two row sequences converging within `C` to one regular point have row
distance `→ 0` (Bamler II Theorem 9.31(c)); a diagonal subsequence over a countable dense set
of the separable `ℛ_{-1/2}` and equicontinuity extend the limit to every chart point.
*Paper check.* `n = 2`: `Fin 0`, `κ' = id` and the empty `v` work. `n = 3`: one coordinate,
the `n = 4` argument verbatim. -/
def CentredLimitSplitPointwiseStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧
      ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
        ∃ v : Fin (n - 2) → ℝ,
          CentredLimitPointTieGen C (κ ∘ κ') v (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-- **Child (a1-S), 7a-1b in dimension `n`: a pointwise tied function is smooth on the chart
slices** (Bamler III line 7129, `Lem_conv_P_star`; Bamler II Theorems 9.31 and 9.58). Port of
`CentredLimitSplitSmoothStatement` (`CentredLimitSplitTieProof.lean:180`, proved at `n = 4` by
`centredLimitSplitSmooth_of_spaceTimeSlice`, `CentredLimitFiberLiftChildren.lean:275`, over the
space-time slice child `CentredLimitTieSpaceTimeSliceStatement`,
`CentredLimitPastSplittingPrime.lean:380`). With all binders of (a1), for every further
subsequence `κ'` and every function `y∞` tied along `κ ∘ κ'` at every point of every regular
chart slice (dimension `n`, `-1/2` an interior chart time), each slice function
`y∞ ∘ c(·, -1/2)` is smooth.

*Why true.* As at `n = 4`: `limitRowSliceEngine` (any `E`) at `s = -1/2` gives slice
convergence of the rows at row time `sᵢ` with chart maps `Φᵢ`; the pulled-back normalized
coordinates have local `C^k` bounds for every `k` (interior parabolic estimates for the heat
equation on the splitting window), so every subsequence has a `C^∞_loc`-convergent further
subsequence with smooth limit `u`; `Φᵢ(q') → c(q', -1/2)` within `C` (Bamler II Theorem 9.31),
so the tie gives `u = y∞ ∘ c(·, -1/2)`.
*Paper check.* `n = 2`: `Fin 0`, the conclusion is vacuous. `n = 3`: one coordinate. -/
def CentredLimitSplitSmoothStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    (∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
      CentredLimitPointTieGen C (κ ∘ κ') (fun a => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))
        (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n →
      ∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))

/-! ## Assembly -/

/-- **Child (a1) over its two children** (port of `centredLimitSplitTie_of_children`,
`CentredLimitSplitTieProof.lean:214`). The global `y∞` is defined pointwise by choice of a tied
value (`Classical.epsilon`), chart-independent by construction; the tie clause is
`Classical.epsilon_spec` with the pointwise child, smoothness is the smoothness child. -/
theorem centredLimitSplitTieGen_of_children {n : ℕ}
    (hpt : CentredLimitSplitPointwiseStatementGen.{u} E n)
    (hsm : CentredLimitSplitSmoothStatementGen.{u} E n) :
    CentredLimitSplitTieStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨κ', hκ', hv⟩ :=
    hpt hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  let yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ := fun a x =>
    Classical.epsilon (fun v : Fin (n - 2) → ℝ => CentredLimitPointTieGen C (κ ∘ κ') v x) a
  have htie : ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
      CentredLimitPointTieGen C (κ ∘ κ')
        (fun a => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))
        (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) := fun c hc hint hd q' =>
    Classical.epsilon_spec (hv c hc hint hd q')
  refine ⟨κ', hκ', yfun, ?_⟩
  intro c hc hint hd
  refine ⟨?_, fun q' xs hxs a => htie c hc hint hd q' xs hxs a⟩
  exact hsm hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun htie c hc hint hd

end RicciFlow.Bamler.Structure
