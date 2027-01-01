/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGramProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier
import RicciFlow.Bamler.Structure.CentredLimitTieIdentitiesProof
import RicciFlow.Bamler.Structure.CentredLimitSplitTieProof

/-! # The past splitting of the centred limit, with the coordinate-limit clause

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131 (`SYNChangeBaseConv`, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`).
Units and pointing as in `CentredPastFlatLimitAdapterChildren.lean`: the forward rows
`CentredPastRows.limitRow` are pointed at `(pᵢ, zᵢ + 1/2)`, so the centre `(pᵢ, zᵢ)` sits at
shifted time `-1/2`.

The frozen `CentredLimitPastSplittingStatement` returns, on each chart slice `s < -1/2`, *some*
`y∞ˢ` with the identities, and forgets the `CoordinateLimit` clause of
`limitFromStrongSplitting`. This file adds (add-only) the primed sibling
`CentredLimitPastSplittingStatement'`, which keeps that clause, in the form consumers need:
on every forward-row slice convergence `Lc` (as produced by `limitRowSliceEngine`), a coordinate
limit exists, and *every* coordinate limit along *every* subsequence has the identities.

* `centredLimitPastSplitting'_of_kernelFloor`: the primed statement over the kernel floor
  `CentredBaseKernelFloorStatement` alone (Lane B's only open child), proved.
* `centredLimitPastSplitting_of_prime`: the primed statement implies the frozen one.
* `centredLimitTieSpaceTime_of_prime`: the open child 7a-2(i)
  `CentredLimitTieSpaceTimeStatement` over the primed statement and one analytic child
  `CentredLimitTieSpaceTimeSliceStatement` (the space-time `C^∞_loc` limit with its slice
  coordinate limits and the reach at `-1/2`).

## Public helpers (chart-independent, for reuse)

* `centredPoleCoords B y t p`: the normalized splitting coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, tᵢ))`.
* `SliceConvergence.coordinateLimit_baseSlice_iff`: a coordinate limit for the forward rows at
  `s` is the same as one for the split rows at `s + 1/2` (`CentredPastRows.baseSlice`).
* `SliceConvergence.CoordinateLimit.tendsto_at`: a coordinate limit converges pointwise.
* `CentredLimitSplitTie.pointTie`: the chart tie gives the point tie at every chart point.
* `CentredLimitPointTie.eq_of_coordinateLimit`: a value tied at a point `x` equals the
  coordinate limit at `q'` of any forward-row slice convergence at `-1/2` whose chart images of
  `q'` converge within `C` to `x` (the reach); no chart of the limit is involved.
* `CentredLimitPointTieAt C κ s v x`: the point tie at any shifted slice time `s` (row time
  `zᵢ + 1/2 + s`); `CentredLimitPointTie.toAt` (it is the `s = -1/2` case) and
  `CentredLimitPointTieAt.eq_of_coordinateLimit` (the same pinning at every `s`).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, `CentredPastRadiusFloorStatement`,
`CentredPastWindowCurvatureBoundStatement`, `CentredPastEnlarged*` or
`CentredPastCurvatureDecayStatement` binder appears.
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
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary and helpers -/

/-- The normalized splitting coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, tᵢ))` of a row family, at every time.
At `t = (zᵢ).time` these are the coordinates read by `centredSplitCoord` and by the strong
splitting binder of `CentredPastRows`. -/
def centredPoleCoords {M : ℕ → Type*} (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (y : ∀ i, Fin 2 → ℝ → M i → ℝ) (t : ℕ → ℝ) (p : ∀ i, M i) :
    ∀ i, Fin 2 → ℝ → M i → ℝ :=
  fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (t i) (p i))

/-- **A coordinate limit converges pointwise.** -/
theorem SliceConvergence.CoordinateLimit.tendsto_at {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} {Lc : SliceConvergence X φ t g} {k : ℕ}
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ} {ψ : ℕ → ℕ} {yinf : Fin k → N → ℝ}
    (hL : Lc.CoordinateLimit y ψ yinf) (a : Fin k) (q : N) :
    Tendsto (fun i => y (φ (ψ i)) a ((X (φ (ψ i))).T + t) (Lc.chart (ψ i) q)) atTop
      (𝓝 (yinf a q)) := by
  have h1 := tendsto_of_cInf (hL.2 a (chartAt (EuclideanSpace ℝ (Fin d)) q)
    (chart_mem_atlas _ q)) (mem_chart_target _ q)
  rw [(chartAt (EuclideanSpace ℝ (Fin d)) q).left_inv (mem_chart_source _ q)] at h1
  exact h1

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

variable [NeZero (Module.finrank ℝ E)]

/-- **Base change preserves coordinate limits.** A coordinate limit of the forward rows on the
slice convergence `Lc` at shifted time `s` is the same as one of the split rows on
`h.baseSlice Lc hden` at time `s + 1/2` (same charts, same row times). -/
theorem coordinateLimit_baseSlice_iff (h : CentredPastRows A X e y w T₀ L z p B δ D)
    {Y : ℝ} {hent : h.PoleEntropy Y} {φ : ℕ → ℕ} {s : ℝ} {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (Lc : SliceConvergence (h.limitRow Y hent) φ s g)
    (hden : ∀ K : Set N, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        κ ≤ (h.poleSource (φ i)).kernel (p (φ i)) (z (φ i)).time (Lc.chart i x)
          ((z (φ i)).time + (s + 1 / 2) + σ))
    (ψ : ℕ → ℕ) (yinf : Fin 2 → N → ℝ) :
    (h.baseSlice Lc hden).CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p)
        ψ yinf ↔
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) ψ yinf := by
  have gen : ∀ T₁ T₂ : ℕ → ℝ, T₁ = T₂ →
      (((∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
        ∀ a, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
          (fun i x => centredPoleCoords B y (fun i => (z i).time) p (φ (ψ i)) a (T₁ i)
            (Lc.chart (ψ i) (c.symm x)))
          (fun x => yinf a (c.symm x))) ↔
      ((∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
        ∀ a, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
          (fun i x => centredPoleCoords B y (fun i => (z i).time) p (φ (ψ i)) a (T₂ i)
            (Lc.chart (ψ i) (c.symm x)))
          (fun x => yinf a (c.symm x)))) := by
    rintro _ _ rfl
    exact Iff.rfl
  exact gen (fun i => (z (φ (ψ i))).time + (s + 1 / 2))
    (fun i => (z (φ (ψ i))).time + 1 / 2 + s) (funext fun i => by ring)

end CentredPastRows

/-! ## The primed statement -/

/-- **`CentredLimitPastSplittingStatement` with the coordinate-limit clause** (Bamler III lines
7125–7131, `SYNChangeBaseConv`, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`).
Same binders as the frozen statement. On every regular chart of dimension `4` of an `𝔽`-limit of
the centred limit rows, at every chart time `s < -1/2`:

* the forward rows converge onto the chart slice (a `SliceConvergence` exists);
* on *every* such slice convergence `Lc`, the normalized splitting coordinates
  `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))`, read at the row time `zᵢ + 1/2 + s`, have a `C^∞_loc` coordinate limit
  along a further subsequence (`SliceConvergence.CoordinateLimit`); and
* *every* coordinate limit along *every* subsequence has orthonormal gradients and vanishing
  Hessians for `g'_s`.

*Why it is a faithful strengthening.* Paper lines 7125–7131: after the change of base point to
`(pᵢ, zᵢ)` the strong splitting maps `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` converge, on `ℛ_{(-∞,-1)}`, to a limit
`y∞` satisfying `eq_y_infty_identities`. The frozen statement keeps only "some smooth `y∞ˢ` with
the identities exists", which is tied neither to the rows nor to a global `y∞`; the primed
statement keeps that `y∞ˢ` is the limit of the rows' coordinates through the convergence charts,
and that the identities hold for any such limit, which is what Theorem 15.50 proves (its Gram
and Hessian steps are stated, and proved, for every coordinate limit). It implies the frozen
statement (`centredLimitPastSplitting_of_prime`).

*Refute verdict (adversarial).* Not vacuous: for static flat `ℝ⁴` rows with linear `y` the
coordinate limits are the linear limits. Quantifiers: the existence clause is for every `Lc`
(not a chosen one), which is true because Theorem 15.50 applies to every slice convergence of
the split rows, and every forward `Lc` becomes one by `CentredPastRows.baseSlice` with the
kernel floor (stated for every `Lc`). The identities are claimed for every coordinate limit
along every subsequence; this is the proved `strongSplittingSliceGram` /
`strongSplittingSliceHessian_of_two_le`, not a choice. Junk: times `s < -1/2`, i.e. row times
`< zᵢ`, inside the splitting window; nothing at `s = -1/2` (the pole time) is claimed. No claim
identifies limits along different subsequences or different `Lc`. -/
def CentredLimitPastSplittingStatement' (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (c : R.flow.RegularChart) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))]
      (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      Nonempty (SliceConvergence (h.limitRow Y hent) φ s (c.metric s)) ∧
      ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
        (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yinf : Fin 2 → c.Carrier → ℝ,
          Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) ψ yinf) ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yinf : Fin 2 → c.Carrier → ℝ,
          Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) ψ yinf →
          (∀ a b q, (c.metric s).inner q (gradientFun (c.metric s) (yinf a) q)
            (gradientFun (c.metric s) (yinf b) q) = if a = b then 1 else 0) ∧
          ∀ a q, hessTensorAt (c.metric s) (yinf a) q = 0

/-- **The primed past splitting over the kernel floor alone.** The engine
(`limitRowSliceEngine`) gives the forward slice convergence; `CentredPastRows.baseSlice` with
the kernel floor turns every `Lc` into a slice convergence of the split rows; then
`limitFromStrongSplitting` (existence) and `strongSplittingSliceGram`,
`strongSplittingSliceHessian_of_two_le` (every coordinate limit) apply to the split rows. -/
theorem centredLimitPastSplitting'_of_kernelFloor
    (hD : CentredBaseKernelFloorStatement.{u} E) :
    CentredLimitPastSplittingStatement'.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c _ s hs hs' hcd
  refine ⟨(limitRowSliceEngine Y (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ
    R C hlim c s hs (by linarith)).2, fun Lc => ?_⟩
  have hden := hD hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs' Lc
  refine ⟨?_, fun ψ hψ yinf hL => ?_⟩
  · obtain ⟨ψ, hψ, yinf, hcl, -⟩ := limitFromStrongSplitting (E := E) (k := 2)
      (by omega) A (h.splitRow Y hent) (centredPoleCoords B y (fun i => (z i).time) p)
      h.tendsto (h.splitRow_split Y hent) φ hlim.1 (s + 1 / 2) (by linarith) c.dim c.Carrier
      (c.metric s) (by omega) (h.baseSlice Lc hden)
    exact ⟨ψ, hψ, yinf, (h.coordinateLimit_baseSlice_iff Lc hden ψ yinf).1 hcl⟩
  · have hL1 := (h.coordinateLimit_baseSlice_iff Lc hden ψ yinf).2 hL
    exact ⟨strongSplittingSliceGram (E := E) 2 A (h.splitRow Y hent)
        (centredPoleCoords B y (fun i => (z i).time) p) h.tendsto (h.splitRow_split Y hent) φ
        hlim.1 (s + 1 / 2) (by linarith) c.dim c.Carrier (c.metric s) (by omega)
        (h.baseSlice Lc hden) ψ hψ yinf hL1,
      strongSplittingSliceHessian_of_two_le (E := E) (k := 2) (by omega) A (h.splitRow Y hent)
        (centredPoleCoords B y (fun i => (z i).time) p) h.tendsto (h.splitRow_split Y hent) φ
        hlim.1 (s + 1 / 2) (by linarith) c.dim c.Carrier (c.metric s) (by omega)
        (h.baseSlice Lc hden) ψ hψ yinf hL1⟩

/-- **The primed statement implies the frozen one** (forget the coordinate-limit clause). -/
theorem centredLimitPastSplitting_of_prime (hP : CentredLimitPastSplittingStatement'.{u} E) :
    CentredLimitPastSplittingStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c _ s hs hs' hcd
  obtain ⟨⟨Lc⟩, hall⟩ := hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs' hcd
  obtain ⟨⟨ψ, hψ, yinf, hcl⟩, hid⟩ := hall Lc
  obtain ⟨hgr, hhe⟩ := hid ψ hψ yinf hcl
  exact ⟨yinf, hcl.1, hgr, hhe⟩

/-- **The frozen past splitting over the kernel floor, through the primed statement.** -/
theorem centredLimitPastSplitting_of_kernelFloor_prime
    (hD : CentredBaseKernelFloorStatement.{u} E) :
    CentredLimitPastSplittingStatement.{u} E :=
  centredLimitPastSplitting_of_prime (centredLimitPastSplitting'_of_kernelFloor hD)

/-! ## Point ties from coordinate limits -/

section Tie

variable [NeZero (Module.finrank ℝ E)] {A : ℝ}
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

/-- **The chart tie gives the point tie** at every point of every admissible chart slice. -/
theorem CentredLimitSplitTie.pointTie {κ : ℕ → ℕ} {yfun : Fin 2 → R.flow.SpaceTime → ℝ}
    (htie : CentredLimitSplitTie C κ yfun) (c : R.flow.RegularChart)
    (hc : (-1 / 2 : ℝ) ∈ c.times) (hci : (-1 / 2 : ℝ) ∈ interior c.times) (hcd : c.dim = 4)
    (q' : c.Carrier) :
    CentredLimitPointTie C κ (fun a => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))
      (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) :=
  fun xs hxs a => (htie c hc hci hcd).2 q' xs hxs a

/-- **A tied value is the coordinate limit at a reached point** (chart-independent). Let `v`
be tied along `κ` at a space-time point `x` of the limit (`CentredLimitPointTie`). Let `Lc` be
any slice convergence of the forward rows at shifted time `-1/2` (row time `zᵢ`), onto any
`(N, g)`, whose chart images of `q` converge within `C` to `x` along `κ` (the reach), and let
`Ψ₀` be a coordinate limit of the normalized coordinates on `Lc` along a further subsequence
`κ ∘ κ''`. Then `v = Ψ₀(q)`. -/
theorem CentredLimitPointTie.eq_of_coordinateLimit {κ κ'' : ℕ → ℕ} (hκ'' : StrictMono κ'')
    {v : Fin 2 → ℝ} {x : R.flow.SpaceTime} (hv : CentredLimitPointTie C κ v x)
    {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N}
    (Lc : SliceConvergence (h.limitRow Y hent) φ (-1 / 2) g) (q : N)
    (hreach : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => Lc.chart (κ n) q) x)
    {Ψ₀ : Fin 2 → N → ℝ}
    (hL : Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ'') Ψ₀) :
    v = fun a => Ψ₀ a q := by
  funext a
  have ht : ∀ j, (z j).time + 1 / 2 + -1 / 2 = (z j).time := fun j => by ring
  have h1 := (hv (fun n => Lc.chart (κ n) q) hreach a).comp hκ''.tendsto_atTop
  have h2 := hL.tendsto_at a q
  refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
  change centredSplitCoord _ _ _ _ a _ =
    centredPoleCoords B y (fun i => (z i).time) p (φ (κ (κ'' n))) a
      ((z (φ (κ (κ'' n)))).time + 1 / 2 + -1 / 2) (Lc.chart (κ (κ'' n)) q)
  rw [ht]
  rfl

/-- **The point tie at a shifted slice time `s`.** At the space-time point `x` of the limit,
the value `v` is the limit along `κ` of the normalized coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` read at
row time `zᵢ + 1/2 + s`, along every row sequence converging within `C` to `x` at shifted time
`s`. At `s = -1/2` this is `CentredLimitPointTie` (`CentredLimitPointTie.toAt`). -/
def CentredLimitPointTieAt (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (s : ℝ) (v : Fin 2 → ℝ) (x : R.flow.SpaceTime) : Prop :=
  ∀ xs : ∀ n, (X (φ (κ n))).data.M, CentredLimitPointsConverge C κ (fun _ => s) xs x →
    ∀ a, Tendsto (fun n => centredPoleCoords B y (fun i => (z i).time) p (φ (κ n)) a
      ((z (φ (κ n))).time + 1 / 2 + s) (xs n)) atTop (𝓝 (v a))

/-- **The point tie is the slice-time tie at `-1/2`.** -/
theorem CentredLimitPointTie.toAt {κ : ℕ → ℕ} {v : Fin 2 → ℝ} {x : R.flow.SpaceTime}
    (hv : CentredLimitPointTie C κ v x) : CentredLimitPointTieAt C κ (-1 / 2) v x := by
  intro xs hxs a
  have ht : ∀ j, (z j).time + 1 / 2 + -1 / 2 = (z j).time := fun j => by ring
  refine (hv xs hxs a).congr fun n => ?_
  change centredSplitCoord _ _ _ _ a _ =
    centredPoleCoords B y (fun i => (z i).time) p (φ (κ n)) a
      ((z (φ (κ n))).time + 1 / 2 + -1 / 2) (xs n)
  rw [ht]
  rfl

/-- **A value tied at slice time `s` is the coordinate limit at a reached point**
(chart-independent, every shifted slice time `s`). Let `v` be tied along `κ` at `x` at slice
time `s` (`CentredLimitPointTieAt`), `Lc` any forward slice convergence at `s` whose chart
images of `q` converge within `C` to `x` along `κ`, and `Ψ₀` a coordinate limit on `Lc` along
`κ ∘ κ''`. Then `v = Ψ₀(q)`. -/
theorem CentredLimitPointTieAt.eq_of_coordinateLimit {κ κ'' : ℕ → ℕ} (hκ'' : StrictMono κ'')
    {s : ℝ} {v : Fin 2 → ℝ} {x : R.flow.SpaceTime} (hv : CentredLimitPointTieAt C κ s v x)
    {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N}
    (Lc : SliceConvergence (h.limitRow Y hent) φ s g) (q : N)
    (hreach : CentredLimitPointsConverge C κ (fun _ => s) (fun n => Lc.chart (κ n) q) x)
    {Ψ₀ : Fin 2 → N → ℝ}
    (hL : Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ'') Ψ₀) :
    v = fun a => Ψ₀ a q := by
  funext a
  exact tendsto_nhds_unique
    ((hv (fun n => Lc.chart (κ n) q) hreach a).comp hκ''.tendsto_atTop) (hL.tendsto_at a q)

end Tie

/-! ## The re-split of child 7a-2(i) -/

/-- **Child 7a-2(i)′: the space-time limit with its slice coordinate limits and the reach**
(Bamler III lines 7127–7131, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`;
Bamler II Theorem 9.31). With all binders of `CentredLimitTieSpaceTimeStatement`, there are
`ε > 0` with `[-1/2 - ε, -1/2 + ε] ⊆ c.times` and `Ψ : Fin 2 → c.Carrier → ℝ → ℝ`, jointly smooth
on `c.Carrier × (-1/2 - ε, -1/2 + ε)`, such that

* (slice `-1/2`) some forward slice convergence `Lc₀` onto `(c.Carrier, g'_{-1/2})` has its chart
  images of every `q'` converging within `C`, along `κ ∘ κ'`, to `c(q', -1/2)` (the reach), and
  `Ψ(·, -1/2)` is a coordinate limit on `Lc₀` along a further subsequence `κ ∘ κ' ∘ κ''`;
* (slices `s ∈ (-1/2 - ε, -1/2)`) `Ψ(·, s)` is a coordinate limit on some forward slice
  convergence onto `(c.Carrier, g'_s)`, along some subsequence.

The tie and `yfun` are not read: they enter only in the assembly.

*Why true (route).* Bamler II Theorem 9.31 gives time-preserving convergence diffeomorphisms
`Φᵢ` of a neighbourhood of `c.Carrier × [-1/2 - ε, -1/2 + ε]` in `ℛ` into the rows (exhausting,
`C^∞_loc` convergence of the metrics), with the kernel and curvature-radius floors of
`limitRowSliceEngine`; their time slices are the slice convergences `Lc_s`, and at `s = -1/2`
`Φᵢ(q', -1/2)` converges within `C` to `c(q', -1/2)` along the whole sequence (the reach;
compare `limitRowSpacetimeMapsSliceCapture`). The normalized coordinates are heat solutions on
the regular window (`CentredPastRows.heat`, `smooth`) bounded near the pole
(`Lem_splitting_map_HE_control_beyond`); interior parabolic estimates on the pulled-back
space-time charts and Arzelà–Ascoli give a further subsequence `κ''` and a jointly smooth
`C^∞_loc` limit `Ψ`, whose slices are coordinate limits on `Lc_s` along `κ ∘ κ' ∘ κ''`. Size:
beyond 400. Next split: (a) the space-time chart family with its slices and the reach;
(b) the joint `C^∞_loc` limit along `κ''` and its slice restrictions.

*Refute verdict (adversarial).* Not vacuous: static flat `ℝ⁴` rows with linear `y`, `Φᵢ` the
identity, `Ψ` the time-constant linear limit. The reach is asserted for one `Lc₀`, chosen
together with `Ψ`, not for every slice convergence (for an arbitrary `Lc₀` it is false: its
charts may be twisted by an isometry of `g'_{-1/2}`). Subsequences: at `-1/2` the coordinate
limit is along a further subsequence of `κ ∘ κ'`, and the reach along `κ ∘ κ'` itself, which is
what lets the tie (along `κ ∘ κ'`) be restricted. Junk: rows read at times `zᵢ + 1/2 + s`,
`s ≤ -1/2`, inside the splitting window; chart times inside `c.times`. -/
def CentredLimitTieSpaceTimeSliceStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 →
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
      ∃ Ψ : Fin 2 → c.Carrier → ℝ → ℝ, ∃ ε : ℝ, 0 < ε ∧
        Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times ∧
        (∀ a, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ a))
          (univ ×ˢ Ioo (-1 / 2 - ε) (-1 / 2 + ε))) ∧
        (∃ Lc₀ : SliceConvergence (h.limitRow Y hent) φ (-1 / 2) (c.metric (-1 / 2)),
          (∀ q' : c.Carrier, CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
            (fun n => Lc₀.chart ((κ ∘ κ') n) q') (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) ∧
          ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧
            Lc₀.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p)
              ((κ ∘ κ') ∘ κ'') (fun a q' => Ψ a q' (-1 / 2))) ∧
        ∀ s ∈ Ioo (-1 / 2 - ε) (-1 / 2),
          ∃ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s), ∃ ψ : ℕ → ℕ,
            StrictMono ψ ∧
            Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) ψ
              (fun a q' => Ψ a q' s)

/-- **Child 7a-2(i) over the primed past splitting and the space-time slice child.** The value
at `-1/2` is pinned by the point tie (`CentredLimitSplitTie.pointTie`) and the reach
(`CentredLimitPointTie.eq_of_coordinateLimit`); the identities on earlier slices are the
"every coordinate limit" clause of `CentredLimitPastSplittingStatement'`. -/
theorem centredLimitTieSpaceTime_of_prime (hP : CentredLimitPastSplittingStatement'.{u} E)
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E) :
    CentredLimitTieSpaceTimeStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv
    κ' hκ' yfun htie c hc hci hcd _
  obtain ⟨Ψ, ε, hε, hsub, hsm, ⟨Lc₀, hreach, κ'', hκ'', hL₀⟩, hsl⟩ :=
    hS hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv κ' hκ'
      c hc hci hcd
  refine ⟨Ψ, ε, hε, hsub, hsm, fun a q' => ?_, fun s hs => ?_⟩
  · have hv := (htie.pointTie c hc hci hcd q').eq_of_coordinateLimit hκ'' Lc₀ q'
      (hreach q') hL₀
    exact (congrFun hv a).symm
  · obtain ⟨Lc, ψ, hψ, hL⟩ := hsl s hs
    have hsc : s ∈ c.times := hsub ⟨hs.1.le, by linarith [hs.2]⟩
    exact ((hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hsc hs.2 hcd).2 Lc).2
      ψ hψ _ hL

/-- **Child 7a-2(i) over the kernel floor and the space-time slice child.** -/
theorem centredLimitTieSpaceTime_of_kernelFloor (hD : CentredBaseKernelFloorStatement.{u} E)
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E) :
    CentredLimitTieSpaceTimeStatement.{u} E :=
  centredLimitTieSpaceTime_of_prime (centredLimitPastSplitting'_of_kernelFloor hD) hS

end RicciFlow.Bamler.Structure
