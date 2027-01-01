/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren

/-! # Child 7a-1, the tied coordinate limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`). Units and pointing as in
`CentredLimitFiberSurvivalChildren.lean`: the centre `(pᵢ, zᵢ)` sits at shifted time `-1/2`.

`centredLimitSplitTie_of_children` proves the frozen `CentredLimitSplitTieStatement` (7a-1)
over two named children, at the binders of 7a-1:

* `CentredLimitSplitPointwiseStatement` (diagonal extraction and the point tie): along one
  further subsequence `κ'`, at every point `c(q', -1/2)` of every regular chart slice (dimension
  `4`, `-1/2` an interior chart time) the normalized coordinates converge to a common value
  along every row sequence converging within `C` to that point;
* `CentredLimitSplitSmoothStatement` (smoothness of a tied function): for every subsequence
  `κ'`, a function on the limit space-time tied pointwise at every such chart point is smooth
  on every such chart slice.

## The global `y∞`

The tie `CentredLimitPointTie C κ v x` is a property of a *space-time point* `x`, not of a
chart: it quantifies over row sequences converging within `C` to `x`. So the assembly defines
the global function pointwise, `y∞(x) := ε v. CentredLimitPointTie C (κ ∘ κ') v x` (Hilbert
choice; junk off the chart slices, never read). Overlapping charts are no issue: two chart
presentations `c(q', -1/2) = c'(q'', -1/2)` of one point read the same value `y∞(x)`, and the
tie clause of each chart holds by `Classical.epsilon_spec` from the pointwise child. The
countably-many-charts issue is the diagonal subsequence, and it sits inside the pointwise
child: one `κ'` works at every chart point (`ℛ_{-1/2}` is separable; see its route). The
proved `CentredLimitPointTie.unique` records that the value is pinned at every reached point.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, `CentredPastRadiusFloorStatement`,
`CentredPastWindowCurvatureBoundStatement`, `CentredPastEnlarged*` or
`CentredPastCurvatureDecayStatement`.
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

/-- **The point tie.** At the space-time point `x` of the limit, the value `v` is the limit
along `κ` of the rows' normalized splitting coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` read at row time
`zᵢ`, along every row sequence converging within `C` to `x` at shifted time `-1/2`. -/
def CentredLimitPointTie [NeZero (Module.finrank ℝ E)] {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    {h : CentredPastRows A X e y w T₀ L z p B δ D} {Y : ℝ} {hent : h.PoleEntropy Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (v : Fin 2 → ℝ) (x : R.flow.SpaceTime) : Prop :=
  ∀ xs : ∀ n, (X (φ (κ n))).data.M, CentredLimitPointsConverge C κ (fun _ => -1 / 2) xs x →
    ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ n))) (y (φ (κ n))) (z (φ (κ n))).time
      (p (φ (κ n))) a (xs n)) atTop (𝓝 (v a))

/-- **The tied value is pinned at a reached point.** Two values tied at a point which is a
within-`C` limit of row points agree (uniqueness of limits). -/
theorem CentredLimitPointTie.unique [NeZero (Module.finrank ℝ E)] {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    {h : CentredPastRows A X e y w T₀ L z p B δ D} {Y : ℝ} {hent : h.PoleEntropy Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    {κ : ℕ → ℕ} {v v' : Fin 2 → ℝ} {x : R.flow.SpaceTime}
    (hv : CentredLimitPointTie C κ v x) (hv' : CentredLimitPointTie C κ v' x)
    {xs : ∀ n, (X (φ (κ n))).data.M} (hxs : CentredLimitPointsConverge C κ (fun _ => -1 / 2) xs x) :
    v = v' :=
  funext fun a => tendsto_nhds_unique (hv xs hxs a) (hv' xs hxs a)

/-! ## The children -/

/-- **Child 7a-1a: the diagonal pointwise limit** (Bamler III lines 7127–7129,
`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II Theorem 9.31). With all
binders of 7a-1, there is one further subsequence `κ'` of `κ` such that at every point
`c(q', -1/2)` of every regular chart slice (dimension `4`, `-1/2` an interior chart time) some
value is tied along `κ ∘ κ'` (`CentredLimitPointTie`).

*Why true (route).* (1) `Lem_splitting_map_HE_control_beyond`: the normalized maps
`Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` (strong splitting maps at `(pᵢ, zᵢ)`, `CentredPastRows.split`, heat
solutions on `[zᵢ - δᵢ⁻¹, zᵢ + 1]`, `CentredPastRows.heat`) are bounded on `P*`-neighbourhoods
of the pole and, with the curvature-radius floor of `limitRowSliceEngine` at shifted time `-1/2`
(`SliceConvergence.radius_lower`) and interior parabolic estimates, locally uniformly
Lipschitz at row time `zᵢ` near the chart images. (2) Two row sequences converging within `C`
to one regular point have row distance `→ 0` (Bamler II Theorem 9.31(c), the proved capture
`limitRowSpacetimeMapsSliceCapture`), so by (1) the coordinates along them have the same
accumulation points. (3) `ℛ_{-1/2}` is separable (σ-compact chart slices; `C.Space` separable
by `IsLimitRowSlabLimit`); a diagonal subsequence `κ'` makes the coordinates converge at the
chart images of a countable dense set, and the local Lipschitz bound of (1) with (2) extends
convergence, with a sequence-independent limit, to every chart point. Size: 350–600 (the
local bound (1) is most of it). Next split: (i) the local bound and Lipschitz control on chart
images; (ii) the diagonal extraction and its extension through (2).

*Refute verdict (adversarial).* Not vacuous: for static flat `ℝ⁴` rows and linear `y` every
point is tied to the linear limit. Quantifier order: `κ'` before all charts and points, which
is exactly what the diagonal argument gives; the value may depend on the point but not on the
row sequence. At a chart point not reached by any row sequence the claim is trivially true;
this does not weaken the parent, since the smoothness child pins the values. Subsequence: the
tie is along `κ ∘ κ'` only. Junk: rows read at time `zᵢ` only, inside the splitting window. -/
def CentredLimitSplitPointwiseStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧
      ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
        ∃ v : Fin 2 → ℝ, CentredLimitPointTie C (κ ∘ κ') v (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-- **Child 7a-1b: a pointwise tied function is smooth on the chart slices** (Bamler III line
7129, `Lem_conv_P_star`; Bamler II Theorems 9.31 and 9.58). With all binders of 7a-1, for every
further subsequence `κ'` and every function `y∞` on the limit space-time tied along `κ ∘ κ'` at
every point of every regular chart slice (dimension `4`, `-1/2` an interior chart time), each
slice function `y∞ ∘ c(·, -1/2)` is smooth.

*Why true (route).* Fix such a chart `c`. `limitRowSliceEngine` at `s = -1/2` gives a
`SliceConvergence` of the rows at row time `zᵢ` to `(c.Carrier, c.metric (-1/2))`, with chart
maps `Φᵢ`. The normalized coordinates pulled back by `Φᵢ` have local `C^k` bounds for every `k`
(the bound and interior estimates of 7a-1a's step (1)), so by Arzelà–Ascoli every subsequence
of `κ ∘ κ'` has a further one along which they converge in `C^∞_loc` to a smooth `u`. For each
`q'` the points `Φᵢ(q')` converge within `C` to `c(q', -1/2)` (Bamler II Theorem 9.31), so the
tie gives `u(q') = y∞(c(q', -1/2))`. Hence `y∞ ∘ c(·, -1/2) = u` is smooth. Size: 250–400
(Arzelà–Ascoli in `C^k` on the exhaustion, the reach of `Φᵢ(q')`, and the identification).
Next split: (i) the reach `Φᵢ(q') → c(q', -1/2)` within `C`; (ii) the `C^∞_loc` subsequential
limit of the pulled-back coordinates.

*Refute verdict (adversarial).* The hypothesis pins `y∞` at every chart point only because every
chart point is reached (step (i)); without reach the child would be false, and reach is Bamler
II Theorem 9.31 for the regular part of the `𝔽`-limit, whose slices are in the support of the
limit flow pair. Not vacuous: on static flat rows with linear `y` the tied function is linear.
Universal in `κ'`: true for every `κ'`, since the `C^k` bounds hold along the whole sequence.
Junk: only slice `-1/2` values at chart points are read. -/
def CentredLimitSplitSmoothStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    (∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
      CentredLimitPointTie C (κ ∘ κ') (fun a => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))
        (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 →
      ∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))

/-! ## Assembly -/

/-- **Child 7a-1 over its two children.** The global `y∞` is defined pointwise by choice of a
tied value (`Classical.epsilon`), which is chart-independent by construction; the tie clause
is `Classical.epsilon_spec` with the pointwise child, and smoothness is the smoothness child. -/
theorem centredLimitSplitTie_of_children
    (hpt : CentredLimitSplitPointwiseStatement.{u} E)
    (hsm : CentredLimitSplitSmoothStatement.{u} E) :
    CentredLimitSplitTieStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨κ', hκ', hv⟩ :=
    hpt hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  let yfun : Fin 2 → R.flow.SpaceTime → ℝ := fun a x =>
    Classical.epsilon (fun v : Fin 2 → ℝ => CentredLimitPointTie C (κ ∘ κ') v x) a
  have htie : ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
      CentredLimitPointTie C (κ ∘ κ') (fun a => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))
        (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) := fun c hc hint hd q' =>
    Classical.epsilon_spec (hv c hc hint hd q')
  refine ⟨κ', hκ', yfun, ?_⟩
  intro c hc hint hd
  refine ⟨?_, fun q' xs hxs a => htie c hc hint hd q' xs hxs a⟩
  exact hsm hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun htie c hc hint hd

end RicciFlow.Bamler.Structure
