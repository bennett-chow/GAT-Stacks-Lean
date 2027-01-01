/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitTieGenProof
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceGenSplit
import RicciFlow.Bamler.Structure.SpaceTimeCoordJointLimitProof

/-! # The space-time slice child in dimension `n`, over the chart family

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7125–7140 (`Lem_conv_P_star`, `Lem_splitting_map_HE_control_beyond`); Bamler II Theorem 9.31.
Target: `CentredLimitTieSpaceTimeSliceStatementGen E n`, the port of
`CentredLimitTieSpaceTimeSliceStatement` (`CentredLimitPastSplittingPrime.lean:380`). Units and
pointing as in `CentredLimitSplitTieGenProof.lean`: the rows `CentredSplitRowsGen.pastLimitRow`
are pointed at `(pᵢ, sᵢ + 1/2)`, shifted time `t` is row time `sᵢ + 1/2 + t`, and the centre
`(pᵢ, sᵢ)` sits at `t = -1/2`.

## Classification of the `n = 4` tree

At `n = 4` the target is `centredLimitTieSpaceTimeSlice` (`Prop171FourFrontierV12.lean:31`),
i.e. `centredLimitTieSpaceTimeSlice_of_children` (`CentredLimitTieSpaceTimeSliceChildren.lean:381`,
the 20-line assembly) over

* (a) `CentredLimitSpaceTimeChartFamilyStatement`
  (`CentredLimitTieSpaceTimeSliceChildren.lean:345`), stated over `CentredPastRows`
  (`h.limitRow`, `zᵢ`, `Fin 2`, `c.dim = 4`): **port**. Its
  `n = 4` proof is `centredLimitSpaceTimeChartFamily_of_jetBound`
  (`CentredLimitSpaceTimeChartFamilyChildren.lean:425`) over the jet bound
  (`CentredChartFamilyJetBoundChildren.lean:244`), the coordinate sup bound, the coordinate PDE
  (`CentredChartFamilyCoordPDEProof.lean:292`, over HeatDrift, CoeffSmooth, CoeffBound,
  Elliptic) and `driftParabolicJetFromSup`: about 2400 lines, all on `CentredPastRows`
  except `driftParabolicJetFromSup` (any `d`).
* (b) `SpaceTimeCoordLimitStatement` (`CentredLimitTieSpaceTimeSliceChildren.lean:236`), stated
  over a bare `LimitRow` family with any `k` coordinates and any `E`: **reused unchanged**, and
  proved (`spaceTimeCoordLimit_of_joint` over `spaceTimeCoordJointLimit`,
  `SpaceTimeCoordJointLimitProof.lean:151`).

So the target is closed here over the single Gen child (a)
(`CentredLimitSpaceTimeChartFamilyStatementGen`), and the consumer (a1-S)
`CentredLimitSplitSmoothStatementGen` (`CentredLimitSplitTieGenProof.lean:156`) is derived from the
target (port of `centredLimitSplitSmooth_of_spaceTimeSlice`,
`CentredLimitFiberLiftChildren.lean:275`) through the Gen pinning lemma
`CentredLimitPointTieGen.eq_of_coordinateLimit`.

Port dictionary: `h.limitRow Y hent ↦ h.pastLimitRow Y hent`, `Fin 2 ↦ Fin (n - 2)`,
`c.dim = 4 ↦ c.dim = n`, `centredPoleCoords B y (fun i => (z i).time) p ↦
centredPoleCoordsGen B y s p`; the slice-time binder `s` of the `n = 4` statement is renamed `t`
(the centre times are `s`).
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

/-! ## The statements -/

/-- **The space-time slice child in dimension `n`** (port of
`CentredLimitTieSpaceTimeSliceStatement`, `CentredLimitPastSplittingPrime.lean:380`; Bamler III
lines 7127–7131, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II
Theorem 9.31). With the binders of `CentredLimitSplitSmoothStatementGen` up to `κ'`, for every
regular chart `c` of dimension `n` with `-1/2` an interior chart time, there are `ε > 0` with
`[-1/2 - ε, -1/2 + ε] ⊆ c.times` and `Ψ : Fin (n - 2) → c.Carrier → ℝ → ℝ`, jointly smooth on
`c.Carrier × (-1/2 - ε, -1/2 + ε)`, such that

* (slice `-1/2`) some slice convergence `Lc₀` onto `(c.Carrier, g'_{-1/2})` has its chart images
  of every `q'` converging within `C`, along `κ ∘ κ'`, to `c(q', -1/2)` (the reach), and
  `Ψ(·, -1/2)` is a coordinate limit of `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` on `Lc₀` along a further
  subsequence `κ ∘ κ' ∘ κ''`;
* (slices `t ∈ (-1/2 - ε, -1/2)`) `Ψ(·, t)` is a coordinate limit on some slice convergence
  onto `(c.Carrier, g'_t)`, along some subsequence.

*Why true.* As at `n = 4`, with `n - 2` coordinates: Bamler II Theorem 9.31 gives
time-preserving convergence maps of a neighbourhood of `c.Carrier × [-1/2 - ε, -1/2 + ε]` into
the rows, whose slices are slice convergences and which reach `c(·, -1/2)`; the normalized
coordinates are heat solutions on the splitting window, bounded near the pole, so interior
parabolic estimates and Arzelà–Ascoli give a jointly smooth `C^∞_loc` limit along a further
subsequence.
*Paper check.* `n = 2`: `Fin 0`, `Ψ` is the empty family; the content is the existence of the
slice convergences with the reach (Theorem 9.31). `n = 3`: one coordinate. Not vacuous: static
flat `ℝⁿ` rows with linear `y`, identity maps, `Ψ` the time-constant linear limit. -/
def CentredLimitTieSpaceTimeSliceStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n →
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
      ∃ Ψ : Fin (n - 2) → c.Carrier → ℝ → ℝ, ∃ ε : ℝ, 0 < ε ∧
        Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times ∧
        (∀ a, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ a))
          (univ ×ˢ Ioo (-1 / 2 - ε) (-1 / 2 + ε))) ∧
        (∃ Lc₀ : SliceConvergence (h.pastLimitRow Y hent) φ (-1 / 2) (c.metric (-1 / 2)),
          (∀ q' : c.Carrier, CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
            (fun j => Lc₀.chart ((κ ∘ κ') j) q') (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) ∧
          ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧
            Lc₀.CoordinateLimit (centredPoleCoordsGen B y s p)
              ((κ ∘ κ') ∘ κ'') (fun a q' => Ψ a q' (-1 / 2))) ∧
        ∀ t ∈ Ioo (-1 / 2 - ε) (-1 / 2),
          ∃ Lc : SliceConvergence (h.pastLimitRow Y hent) φ t (c.metric t), ∃ ψ : ℕ → ℕ,
            StrictMono ψ ∧
            Lc.CoordinateLimit (centredPoleCoordsGen B y s p) ψ (fun a q' => Ψ a q' t)

/-- **Child (a) in dimension `n`: the space-time chart family of the centred limit, with the
reach** (port of `CentredLimitSpaceTimeChartFamilyStatement`,
`CentredLimitTieSpaceTimeSliceChildren.lean:345`, proved at `n = 4` by
`centredLimitSpaceTimeChartFamily` (`Prop171FourFrontierV12.lean:27`) through
`centredLimitSpaceTimeChartFamily_of_jetBound`
(`CentredLimitSpaceTimeChartFamilyChildren.lean:425`), about 2400 lines over `CentredPastRows`;
Bamler III lines 7125–7140, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II
Theorem 9.31). With the binders of the target, there are `ε > 0` with
`[-1/2 - ε, -1/2 + ε] ⊆ c.times` and one space-time coordinate family `F` over
`(c.Carrier, g')` on `(-1/2 - ε, -1/2 + ε)` for the rows `pastLimitRow` and the normalized
coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))`, whose maps at time `-1/2` reach the chart: for every `q'`,
`F.map (κ ∘ κ' j) (q', -1/2)` converges within `C`, along `κ ∘ κ'`, to `c(q', -1/2)`.

*Why true.* As at `n = 4`: `-1/2` is an interior chart time, so some `ε ∈ (0, 1/2)` works;
Bamler II Theorem 9.31 on the limit `C` gives the maps, slice convergences (with the floors of
`limitRowSliceEngine`, any `E`) and the reach; row times `sᵢ + 1/2 + t`, `|t + 1/2| < ε < 1/2`,
lie in the splitting window `[sᵢ - δᵢ⁻¹, sᵢ + 1/2)` where `yᵢ` is a smooth heat solution
(`CentredSplitRowsGen`), bounded near the pole, so interior parabolic estimates bound all jets.
*Paper check.* `n = 2`: `Fin 0`, the coordinate clauses of `F` are empty and the content is
Theorem 9.31 with the reach. `n = 3`: one coordinate. Not vacuous: static flat `ℝⁿ` rows. -/
def CentredLimitSpaceTimeChartFamilyStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n →
      ∃ ε : ℝ, 0 < ε ∧ Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times ∧
        ∃ F : SpaceTimeCoordFamily (h.pastLimitRow Y hent) φ c.metric
            (centredPoleCoordsGen B y s p) (-1 / 2 - ε) (-1 / 2 + ε),
          ∀ q' : c.Carrier, CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
            (fun j => F.map ((κ ∘ κ') j) (q', -1 / 2)) (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-! ## The assembly -/

/-- **The space-time slice child in dimension `n` over the chart family** (port of
`centredLimitTieSpaceTimeSlice_of_children`, `CentredLimitTieSpaceTimeSliceChildren.lean:381`).
The producer gives `ε`, one family `F` and its reach at `-1/2`; the proved generic consumer
(`spaceTimeCoordLimit_of_joint spaceTimeCoordJointLimit`), applied to `F` along `κ ∘ κ'`, gives
`κ''` and `Ψ`; the slice convergence at `-1/2` is `F.slice (-1/2)`, whose charts are
`F.map j (·, -1/2)`. -/
theorem centredLimitTieSpaceTimeSliceGen_of_chartFamily {n : ℕ}
    (hA : CentredLimitSpaceTimeChartFamilyStatementGen.{u} E n) :
    CentredLimitTieSpaceTimeSliceStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv
    κ' hκ' c hc hci hcd _
  obtain ⟨ε, hε, hsub, F, hreach⟩ := hA hdim hn A X y s p B δ D h Y hent φ R C hlim
    κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv κ' hκ' c hc hci hcd
  obtain ⟨κ'', hκ'', Ψ, hsm, hcl⟩ :=
    spaceTimeCoordLimit_of_joint spaceTimeCoordJointLimit Y (h.pastLimitRow Y hent) φ c.dim
      c.Carrier c.metric (n - 2) _ _ _ F (κ ∘ κ') (hκ.comp hκ')
  have hm : (-1 / 2 : ℝ) ∈ Ioo (-1 / 2 - ε) (-1 / 2 + ε) := ⟨by linarith, by linarith⟩
  refine ⟨Ψ, ε, hε, hsub, hsm, ⟨F.slice _ hm, fun q' => ?_, κ'', hκ'', hcl _ hm⟩,
    fun t ht => ⟨F.slice t ⟨ht.1, by linarith [ht.2]⟩, (κ ∘ κ') ∘ κ'',
      (hκ.comp hκ').comp hκ'', hcl _ _⟩⟩
  have hfun : (fun j => (F.slice _ hm).chart ((κ ∘ κ') j) q') =
      fun j => F.map ((κ ∘ κ') j) (q', -1 / 2) :=
    funext fun j => F.slice_chart _ hm _ q'
  rw [hfun]
  exact hreach q'

/-! ## The consumer (a1-S) -/

/-- **A tied value is the coordinate limit at a reached point, in dimension `n`** (port of
`CentredLimitPointTie.eq_of_coordinateLimit`, `CentredLimitPastSplittingPrime.lean:281`). Let `v`
be tied along `κ` at `x`, `Lc` a slice convergence of the rows at shifted time `-1/2` (row time
`sᵢ`) whose chart images of `q` converge within `C` to `x` along `κ`, and `Ψ₀` a coordinate
limit on `Lc` along `κ ∘ κ''`. Then `v = Ψ₀(q)`. -/
theorem CentredLimitPointTieGen.eq_of_coordinateLimit [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    {h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D} {Y : ℝ}
    {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    {κ κ'' : ℕ → ℕ} (hκ'' : StrictMono κ'') {v : Fin (n - 2) → ℝ} {x : R.flow.SpaceTime}
    (hv : CentredLimitPointTieGen C κ v x)
    {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N}
    (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-1 / 2) g) (q : N)
    (hreach : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => Lc.chart (κ j) q) x)
    {Ψ₀ : Fin (n - 2) → N → ℝ}
    (hL : Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ'') Ψ₀) :
    v = fun a => Ψ₀ a q := by
  funext a
  have ht : ∀ j, s j + 1 / 2 + -1 / 2 = s j := fun j => by ring
  have h1 := (hv (fun j => Lc.chart (κ j) q) hreach a).comp hκ''.tendsto_atTop
  have h2 := hL.tendsto_at a q
  refine tendsto_nhds_unique (h1.congr fun j => ?_) h2
  change centredSplitCoordGen _ _ _ _ a _ =
    centredPoleCoordsGen B y s p (φ (κ (κ'' j))) a
      (s (φ (κ (κ'' j))) + 1 / 2 + -1 / 2) (Lc.chart (κ (κ'' j)) q)
  rw [ht]
  rfl

/-- **Child (a1-S) from the space-time slice child, in dimension `n`** (port of
`centredLimitSplitSmooth_of_spaceTimeSlice`, `CentredLimitFiberLiftChildren.lean:275`). The slice
child gives `Lc₀` with the reach and a coordinate limit `Ψ(·, -1/2)` along `κ ∘ κ' ∘ κ''`; the
tie pins `y∞ ∘ c(·, -1/2) = Ψ(·, -1/2)`, which is smooth. -/
theorem centredLimitSplitSmoothGen_of_spaceTimeSlice {n : ℕ}
    (hS : CentredLimitTieSpaceTimeSliceStatementGen.{u} E n) :
    CentredLimitSplitSmoothStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun htie c hc hint hcd a
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hcd]; omega⟩
  obtain ⟨Ψ, -, -, -, -, ⟨Lc₀, hreach, κ'', hκ'', hL₀⟩, -⟩ :=
    hS hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ'
      c hc hint hcd
  have hfun : (fun q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) =
      fun q' => Ψ a q' (-1 / 2) := funext fun q' =>
    congrFun ((htie c hc hint hcd q').eq_of_coordinateLimit hκ'' Lc₀ q' (hreach q') hL₀) a
  rw [hfun]
  exact hL₀.1 a

/-- **Child (a1-S) over the chart family in dimension `n`.** -/
theorem centredLimitSplitSmoothGen_of_chartFamily {n : ℕ}
    (hA : CentredLimitSpaceTimeChartFamilyStatementGen.{u} E n) :
    CentredLimitSplitSmoothStatementGen.{u} E n :=
  centredLimitSplitSmoothGen_of_spaceTimeSlice (centredLimitTieSpaceTimeSliceGen_of_chartFamily hA)

end RicciFlow.Bamler.Structure
