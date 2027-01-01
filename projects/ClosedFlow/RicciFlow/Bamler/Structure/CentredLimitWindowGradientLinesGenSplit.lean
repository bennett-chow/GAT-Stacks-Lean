/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingSplitChildrenPrime

/-! # (α2a′-Gen) from the spacetime splitting `ℛ_{<-1/2} ≅ ℛ' × ℝ^{n-2}`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(equation `eq_RR_RR_star_R_n_2`: "the map `y∞` restricted to `ℛ_{(-∞,-1)}` induces a splitting
of the form `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}`"); Theorem 15.50 `Thm_limit_from_strong_splitting`,
TeX 5331–5345, spacetime clause line 5343 ("If `Δ ≥ 2`, then the vector fields `∇y∞_l` are
complete, i.e. `ℛ` isometrically splits off an `ℝ^k`-factor"), proof lines 5390–5434;
Proposition 16.1 `Prop_eps_reg_codim_2` (line 5862) for `Δ = 2`.
Target: (α2a′-Gen) `CentredLimitWindowGradientLinesStatementGen'`
(`CentredLimitFlatTranslationSliceGenSplit.lean`, job J82). Units as there: shifted time is
paper time divided by two, the rows are `CentredSplitRowsGen.pastLimitRow` pointed at
`(pᵢ, sᵢ + 1/2)`.

## The `n = 4` model

`centredLimitWindowGradientLines'_of_spacetimeSplitting`
(`CentredLimitWindowLinesFromSplitting.lean:180`) closes (α2a′) over the splitting node
`CentredLimitSpacetimeSplittingStatement` (G1, S1 leaves 1–12) and (γ2)
`CalibratedLineIntegralCurveStatement`, which is PROVED for every dimension
(`calibratedLineIntegralCurve`, `CalibratedLineIntegralCurveProof.lean:115`). So no (γ2-Gen)
child is needed: (γ2) is used unchanged at dimension `n`.

## This file

* The splitting vocabulary with `k` coordinates (`pastSliceActionPointGen`,
  `PastChartIdentitiesGen`, `IsPastSpacetimeSplittingGen`, the tie
  `CentredLimitPointTieAtGen` for the Gen rows); `pastRegularPart` is dimension-free and reused.
* (G1-Gen) `CentredLimitSpacetimeSplittingStatementGen E n`, the only child.
* Dimension-`n` ports of the `n = 4` helper lemmas (the slice-manifold lift of a regular
  `1`-Lipschitz curve, window points preserved by the action).
* `centredLimitWindowGradientLinesGen'_of_spacetimeSplitting`: (α2a′-Gen) over (G1-Gen).
* `centredLimitSpacetimeSplittingGen_of_children`: (G1-Gen) over three children, the
  dimension-`n` forms of the `n = 4` closer `centredLimitSpacetimeSplitting_of_children'`
  (`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean:225`): (S1′-Gen) the tied past limit
  (`n = 4` PROVED), (S2′-Gen) the complete slice lines (`n = 4` OPEN, S1 leaves), (S3′-Gen) the
  slice action (`n = 4` OPEN, generic). The full tie comes from the eventual tie by
  `CentredLimitPointTieAtGen.of_tail`.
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

/-! ## The splitting vocabulary with `k` coordinates -/

section Vocabulary

variable {I : Set ℝ}

/-- The point `(𝔱(x), Ψ_{𝔱(x)}(v, x))` of a slice action by `ℝᵏ` (port of
`pastSliceActionPoint`). -/
def pastSliceActionPointGen {F : MetricFlow.{u} I} {k : ℕ}
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t)
    (v : EuclideanSpace ℝ (Fin k)) (x : F.SpaceTime) : F.SpaceTime :=
  ⟨x.time, Ψ x.time v x.point⟩

/-- **The identities `eq_y_infty_identities` at times `< -1/2` with `k` coordinates** (Theorem
15.50, TeX 5336–5338; port of `PastChartIdentities`). -/
def PastChartIdentitiesGen (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ) :
    Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s < -1 / 2 →
    (∀ (j l : Fin k) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin k) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s < -1 / 2 →
    ∀ (p : c.Carrier) (l : Fin k), deriv (fun σ => c.chartValue (yinf l) σ p) s = 0)

/-- **The spacetime splitting of `ℛ_{<-1/2}` by `k` coordinates `y∞`** (Bamler III line 7131;
Theorem 15.50, line 5343; port of `IsPastSpacetimeSplitting` with `Fin 2 ↦ Fin k`). The fields
are read as in `CentredLimitSpacetimeSplittingChildren.lean`. -/
structure IsPastSpacetimeSplittingGen (F : MetricFlow.{u} I) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t) : Prop where
  /-- `ℛ_{<-1/2}` is invariant under the action. -/
  regular : ∀ x ∈ pastRegularPart F, ∀ v, pastSliceActionPointGen Ψ v x ∈ F.regularPart
  /-- The action law at `0`. -/
  zero : ∀ x ∈ pastRegularPart F, Ψ x.time 0 x.point = x.point
  /-- The action law. -/
  add : ∀ x ∈ pastRegularPart F, ∀ v w,
    Ψ x.time (v + w) x.point = Ψ x.time v (Ψ x.time w x.point)
  /-- Joint continuity on `ℝᵏ × ℛ_{<-1/2}` (natural topology). -/
  continuousOn : ContinuousOn (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
    pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F)
  /-- Unit speed: `d_t(Ψ_v x, Ψ_w x) ≤ |v - w|`. -/
  lipschitz : ∀ x ∈ pastRegularPart F, LipschitzWith 1 fun v => Ψ x.time v x.point
  /-- `Ψ_v` maps a regular chart, over its open times `< -1/2`, onto a regular chart through a
  map of the carriers that is an isometry of every chart slice (`Ψ_v` commutes with `∂_𝔱`). -/
  chart : ∀ (c : F.RegularChart) (v : EuclideanSpace ℝ (Fin k)),
    ∃ (c' : F.RegularChart) (f : c.Carrier → c'.Carrier),
      c.openTimes ∩ Iio (-1 / 2) ⊆ c'.times ∧
      (∀ (b : c.Carrier) (τ : c.times), (τ : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 →
        ∃ h : (τ : ℝ) ∈ c'.times,
          c'.toSpaceTime (f b, ⟨τ, h⟩) = pastSliceActionPointGen Ψ v (c.toSpaceTime (b, τ))) ∧
      ∀ τ ∈ c.openTimes, τ < -1 / 2 → ∀ a b : c.Carrier,
        riemannianEDistOf (c'.metric τ) (f a) (f b) = riemannianEDistOf (c.metric τ) a b
  /-- `y∞ ∘ Ψ_v = y∞ + v`. -/
  shift : ∀ x ∈ pastRegularPart F, ∀ v (a : Fin k),
    yinf a (pastSliceActionPointGen Ψ v x) = yinf a x + v a
  /-- `y∞` is constant along chart worldlines at open times `< -1/2`. -/
  timeConst : ∀ (c : F.RegularChart) (b : c.Carrier) (τ τ' : c.times),
    (τ : ℝ) ∈ c.openTimes → (τ' : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 → (τ' : ℝ) < -1 / 2 →
    ∀ a, yinf a (c.toSpaceTime (b, τ)) = yinf a (c.toSpaceTime (b, τ'))
  /-- `y∞` is continuous on `ℛ_{<-1/2}`. -/
  continuousOn_coord : ∀ a, ContinuousOn (yinf a) (pastRegularPart F)
  /-- The identities `eq_y_infty_identities` at times `< -1/2`. -/
  identities : PastChartIdentitiesGen F yinf

end Vocabulary

section Tie

variable [NeZero (Module.finrank ℝ E)] {n : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
  {h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D} {Y : ℝ}
  {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- **The point tie at a shifted slice time `t` for the Gen rows** (port of
`CentredLimitPointTieAt`). At the space-time point `x` of the limit, the value `v` is the limit
along `κ` of the normalized coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` read at row time `sᵢ + 1/2 + t`,
along every row sequence converging within `C` to `x` at shifted time `t`. -/
def CentredLimitPointTieAtGen (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (t : ℝ) (v : Fin (n - 2) → ℝ) (x : R.flow.SpaceTime) : Prop :=
  ∀ xs : ∀ m, (h.pastLimitRow Y hent (φ (κ m))).M,
    CentredLimitPointsConverge C κ (fun _ => t) xs x →
    ∀ a, Tendsto (fun m => centredPoleCoordsGen B y s p (φ (κ m)) a
      (s (φ (κ m)) + 1 / 2 + t) (xs m)) atTop (𝓝 (v a))

end Tie

/-! ## The child (G1-Gen) -/

/-- **Child (G1-Gen): the spacetime splitting `ℛ_{<-1/2} ≅ ℛ' × ℝ^{n-2}` of the centred limit
in dimension `n`** (Bamler III, `Lem_improve_rrm_10`, line 7131, `eq_RR_RR_star_R_n_2`; Theorem
15.50 `Thm_limit_from_strong_splitting`, TeX 5331–5345, spacetime clause line 5343, proof
5390–5434; Proposition 16.1 `Prop_eps_reg_codim_2`, line 5862, corollary `Δ = 2` line 5873).
In the setting of the Gen rows (`CentredSplitRowsGen`, the binders of (α2a′-Gen) up to the slab
limit), with the Proposition 16.1 binder: for every subsequence `κ₁` there are `ξ`, a
spacetime `y∞ : Fin (n-2) → R → ℝ` tied along `κ₁ ∘ ξ` at every regular point at time `< -1/2`
(`CentredLimitPointTieAtGen`), and a slice action `Ψ` of `ℝ^{n-2}` with
`IsPastSpacetimeSplittingGen R.flow y∞ Ψ`.

*Why true.* Line 7131: the `n - 2` strong splitting maps converge locally smoothly on `ℛ`
(`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`) to `y∞` with the identities
`eq_y_infty_identities` (Theorem 15.50); Proposition 16.1 gives Assumption `Aspt_working_ass` for
`Δ = 2`, so the spacetime clause of Theorem 15.50 makes `∇y∞_l` complete, and `ℛ_{(-∞,-1)}`
splits isometrically as `ℛ' × ℝ^{n-2}` (the commuting flows of the parallel fields `∇y∞_l`,
which commute with `∂_𝔱` since `∂_𝔱 y∞ = 0` and `Ric(∇y∞_l) = 0`). Nothing in the argument uses
`n = 4`: `k = n - 2` enters only as the number of coordinates.
*Paper check.* `n = 2` (`k = 0`): `ℝ⁰` acts trivially (`Ψ_t v x = x`, every chart to itself by
the identity), the tie and the shift are over `Fin 0`; true outright. `n = 3` (`k = 1`): one
splitting direction, `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ` with `ℛ'` of `2`-dimensional slices (line 7131 with
`n - 2 = 1`); `Ψ` is the flow of the single parallel unit field `∇y∞`.
*`n = 4` counterpart.* `CentredLimitSpacetimeSplittingStatement`
(`CentredLimitSpacetimeSplittingChildren.lean:182`), OPEN: closed by
`centredLimitSpacetimeSplitting_of_children'` (`CentredLimitSpacetimeSplittingSplitChildrenPrime
.lean:225`) over hComp `Thm1550CompletenessStatement E 4 2 2`, the proved hKer, S1′ (proved),
S2′ and S3′ (S1 leaves 1–12, `the project notes`). The `n = 4` rows are
`CentredPastRows` (pole `zᵢ + 1/2`), here `CentredSplitRowsGen` (pole `sᵢ + 1/2`). -/
def CentredLimitSpacetimeSplittingStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ (yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ)
        (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
        (∀ x ∈ pastRegularPart R.flow,
          CentredLimitPointTieAtGen C (κ₁ ∘ ξ) (x.time : ℝ) (fun a => yinf a x) x) ∧
        IsPastSpacetimeSplittingGen R.flow yinf Ψ

/-! ## Dimension-`n` helpers (ports of the `n = 4` helpers) -/

namespace CentredLimitWindowGradientLinesGenSplit

open WindowLineComponentLeavesProof

/-- A point of the `n`-dimensional slice manifold at `-5/8` is a regular point at a time
`< -1/2`. -/
theorem mem_pastRegularPartGen {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {n : ℕ}
    (q : SliceManifold R.flow (-5 / 8) n) :
    ((q : R.flow.regularPart) : R.flow.SpaceTime) ∈ pastRegularPart R.flow := by
  simp only [pastRegularPart, mem_ofPred_eq]
  refine ⟨(q : R.flow.regularPart).2, ?_⟩
  rw [SliceManifold.time_val]
  norm_num

/-- The coordinate line `σ ↦ σ e_a` of `ℝᵏ` is `1`-Lipschitz. -/
theorem lipschitzWith_singleGen {k : ℕ} (a : Fin k) :
    LipschitzWith 1 fun σ : ℝ => EuclideanSpace.single a σ :=
  LipschitzWith.of_dist_le_mul fun σ σ' => by
    have h : dist (EuclideanSpace.single a σ) (EuclideanSpace.single a σ') = dist σ σ' := by
      simp
    exact h.le.trans_eq (by rw [NNReal.coe_one, one_mul])

/-- **The lift of a regular `1`-Lipschitz curve of the slice `-5/8` through a point of the
`n`-dimensional slice manifold** (port of `exists_sliceManifold_lift`, `4 ↦ n`). -/
theorem exists_sliceManifold_liftGen (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {n : ℕ}
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (ht : (-5 / 8 : ℝ) ∈ R.times) (x : SliceManifold R.flow (-5 / 8) n)
    (γ : ℝ → R.flow.Slice ⟨-5 / 8, ht⟩) (hγ0 : γ 0 = SliceManifold.toSlice ht x)
    (hreg : ∀ σ, (⟨⟨-5 / 8, ht⟩, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
    (hlipγ : LipschitzWith 1 γ) :
    ∃ Γ : ℝ → SliceManifold R.flow (-5 / 8) n, (∀ σ, SliceManifold.toSlice ht (Γ σ) = γ σ) ∧
      Continuous Γ ∧
      ∀ σ σ', riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) n) (Γ σ) (Γ σ') ≤
        ENNReal.ofReal |σ - σ'| := by
  let tt : R.times := ⟨-5 / 8, ht⟩
  have hγc : Continuous γ := hlipγ.continuous
  have hacc : ∀ m : ℕ, SliceManifold R.flow (-5 / 8) m → IsLeftAccumulationTime R.times (-5 / 8) :=
    fun _ _ => SliceManifold.isLeftAccumulationTime_of_ne_zero (by
      simpa using NeZero.ne (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) x
  have en := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := n) ht (hacc n)
  have hcover : ∀ y : R.flow.Slice tt, (⟨tt, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∃ m, ∃ w : SliceManifold R.flow (-5 / 8) m, SliceManifold.toSlice ht w = y := by
    intro y hy
    obtain ⟨φ, hφ, ⟨b, s, hs⟩, hp⟩ := hy
    have hpt : s = -5 / 8 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hp
    subst hpt
    have hopen : (-5 / 8 : ℝ) ∈ φ.openTimes := ⟨hs, hφ⟩
    obtain ⟨w, hw⟩ := (SliceManifold.mem_range_coe_iff (F := R.flow) (t := -5 / 8)
      (n := φ.dim)).2 ⟨φ, ⟨hopen, rfl⟩, b, hp⟩
    exact ⟨φ.dim, w, (SliceManifold.toSlice_eq_iff ht w y).2 hw⟩
  let G : Set ℝ := γ ⁻¹' range (SliceManifold.toSlice (F := R.flow) (n := n) ht)
  have hGo : IsOpen G := en.isOpen_range.preimage hγc
  have hGc : IsOpen Gᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro σ hσ
    obtain ⟨m, w, hw⟩ := hcover (γ σ) (hreg σ)
    have em := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := m) ht (hacc m)
    refine Filter.mem_of_superset
      (hγc.continuousAt.preimage_mem_nhds (em.isOpen_range.mem_nhds ⟨w, hw⟩)) ?_
    rintro τ ⟨w', hw'⟩ ⟨z, hz⟩
    have hm : m = n := dim_eq_of_coe_eq w' z
      ((SliceManifold.mk_toSlice ht w').symm.trans (by
        rw [hw', ← hz]
        exact SliceManifold.mk_toSlice ht z))
    subst hm
    exact hσ ⟨w, hw⟩
  have hGuniv : G = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.1 hGc, hGo⟩ ⟨0, ⟨x, hγ0.symm⟩⟩
  have hG : ∀ σ, ∃ w : SliceManifold R.flow (-5 / 8) n, SliceManifold.toSlice ht w = γ σ :=
    fun σ => show σ ∈ G by rw [hGuniv]; exact mem_univ σ
  choose Γ hΓ using hG
  have hcomp : SliceManifold.toSlice ht ∘ Γ = γ := funext hΓ
  have hΓc : Continuous Γ := en.isEmbedding.continuous_iff.2 (by rw [hcomp]; exact hγc)
  refine ⟨Γ, hΓ, hΓc, fun σ σ' => ?_⟩
  refine le_ofReal_abs_of_locally_le (γ := Γ)
    (fun z w => riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) n) z w)
    (fun z w => edist (SliceManifold.toSlice ht z) (SliceManifold.toSlice ht w))
    (fun z w v => riemannianEDistOf_triangle _ z w v) (fun p => ?_) hΓc (fun σ σ' => ?_) σ σ'
  · obtain ⟨V, hV, hVeq⟩ := SliceManifold.exists_mem_nhds_edist_toSlice_eq ht p
    exact ⟨V, hV, fun z hz w hw => (hVeq z hz w hw).ge⟩
  · simp only [hΓ]
    refine (hlipγ.edist_le_mul σ σ').trans_eq ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]

/-- **The action preserves window points** in dimension `n` (port of
`mem_windowSlicePoints_of_action`): if `x` lies on a regular chart whose times contain the
window `(-3/4, -1/2)`, then so does `Ψ_v(x)`. -/
theorem mem_windowSlicePointsGen_of_action {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {n k : ℕ}
    {yinf : Fin k → R.flow.SpaceTime → ℝ}
    {Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t}
    (hΨ : IsPastSpacetimeSplittingGen R.flow yinf Ψ) (ht : (-5 / 8 : ℝ) ∈ R.times)
    {x w : SliceManifold R.flow (-5 / 8) n} (hx : x ∈ windowSlicePointsGen R.flow n)
    (v : EuclideanSpace ℝ (Fin k))
    (hw : SliceManifold.toSlice ht w = Ψ ⟨-5 / 8, ht⟩ v (SliceManifold.toSlice ht x)) :
    w ∈ windowSlicePointsGen R.flow n := by
  obtain ⟨c', b, h₁, hJ, hb⟩ := hx
  obtain ⟨c'', f, hsub, hmap, -⟩ := hΨ.chart c' v
  obtain ⟨h₂, he⟩ := hmap b ⟨-5 / 8, h₁⟩ (mem_openTimes_of_window c' hJ) (by norm_num)
  refine ⟨c'', f b, h₂, fun s hs => hsub ⟨⟨hJ hs, mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hJ)⟩, hs.2⟩, ?_⟩
  rw [he, hb, ← SliceManifold.mk_toSlice ht x, ← SliceManifold.mk_toSlice ht w, hw]
  all_goals rfl

end CentredLimitWindowGradientLinesGenSplit

open CentredLimitWindowGradientLinesGenSplit CentredLimitWindowLinesFromSplitting

/-! ## The closer -/

/-- **(α2a′-Gen) from the spacetime splitting (G1-Gen)** (Bamler III line 7131; port of
`centredLimitWindowGradientLines'_of_spacetimeSplitting`). The splitting along `κ₁ ∘ ψ` gives
`ξ`, the tied `y∞` and `Ψ`; the reach gives `yS = y∞` on `S`; the line `σ ↦ Ψ_{σ e_a}(x)` stays
in `S` (window points are preserved by the chart clause), is `1`-Lipschitz for `d_S` and
calibrated, and (γ2) (`calibratedLineIntegralCurve`, proved in every dimension) makes it an
integral curve of `∇yS_a`. -/
theorem centredLimitWindowGradientLinesGen'_of_spacetimeSplitting {n : ℕ}
    (hS : CentredLimitSpacetimeSplittingStatementGen.{u} E n) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n := by
  intro _ hP hdim hn _ A X y s p B δ D h Y hent φ R C hlim x₀ Lc κ₁ hκ₁ hreach ψ hψ yS hcl
    hgr _ a x
  obtain ⟨ξ, hξ, yinf, Ψ, htie, hΨ⟩ := hS hP hdim hn A X y s p B δ D h Y hent φ R C hlim
    (κ₁ ∘ ψ) (hκ₁.comp hψ)
  have hid : ∀ (x' : windowSliceComponentGen R.flow x₀) (b : Fin (n - 2)), yS b x' =
      yinf b (((x' : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) :
        R.flow.SpaceTime) := by
    intro x' b
    have hr := pointsConvergeComp (hreach x') (hψ.comp hξ)
    have ht' := htie _ (mem_pastRegularPartGen (x' : SliceManifold R.flow (-5 / 8) n))
    rw [SliceManifold.time_val] at ht'
    have h1 := ht' _ hr b
    have h2 := (hcl.tendsto_at b x').comp hξ.tendsto_atTop
    exact tendsto_nhds_unique h2 h1
  set xs : SliceManifold R.flow (-5 / 8) n := (x : SliceManifold R.flow (-5 / 8) n)
  have ht : (-5 / 8 : ℝ) ∈ R.times := by
    rw [← xs.time_val]
    exact Subtype.property _
  have hq : (⟨⟨-5 / 8, ht⟩, SliceManifold.toSlice ht xs⟩ : R.flow.SpaceTime) ∈
      pastRegularPart R.flow := by
    rw [SliceManifold.mk_toSlice ht xs]
    exact mem_pastRegularPartGen xs
  have h0 : Ψ ⟨-5 / 8, ht⟩ (EuclideanSpace.single a (0 : ℝ)) (SliceManifold.toSlice ht xs) =
      SliceManifold.toSlice ht xs := by
    rw [show EuclideanSpace.single a (0 : ℝ) = 0 by simp]
    exact hΨ.zero _ hq
  have hlip : LipschitzWith 1 fun σ : ℝ =>
      Ψ ⟨-5 / 8, ht⟩ (EuclideanSpace.single a σ) (SliceManifold.toSlice ht xs) := by
    have := (hΨ.lipschitz _ hq).comp (lipschitzWith_singleGen a)
    rwa [mul_one] at this
  obtain ⟨Γ, hΓ, hΓc, hΓlip⟩ := exists_sliceManifold_liftGen R ht xs
    (fun σ => Ψ ⟨-5 / 8, ht⟩ (EuclideanSpace.single a σ) (SliceManifold.toSlice ht xs)) h0
    (fun σ => hΨ.regular _ hq (EuclideanSpace.single a σ)) hlip
  have hΓ0 : Γ 0 = xs := SliceManifold.injective_toSlice ht ((hΓ 0).trans h0)
  have hxw : xs ∈ windowSlicePointsGen R.flow n := windowSliceComponentGen_subset R.flow x₀ x.2
  have hwin : ∀ σ, Γ σ ∈ windowSlicePointsGen R.flow n := fun σ =>
    mem_windowSlicePointsGen_of_action hΨ ht hxw _ (hΓ σ)
  have hsub : range Γ ⊆ connectedComponentIn (windowSlicePointsGen R.flow n) x₀ := by
    have h' := (isPreconnected_range hΓc).subset_connectedComponentIn
      (x := xs) ⟨0, hΓ0⟩ (range_subset_iff.2 hwin)
    rwa [← connectedComponentIn_eq x.2] at h'
  have hcal : ∀ σ, yinf a ((Γ σ : R.flow.regularPart) : R.flow.SpaceTime) =
      yinf a ((Γ 0 : R.flow.regularPart) : R.flow.SpaceTime) + σ := by
    intro σ
    rw [hΓ0, ← SliceManifold.mk_toSlice ht (Γ σ), hΓ σ, ← SliceManifold.mk_toSlice ht xs]
    have h2 : (EuclideanSpace.single a σ : EuclideanSpace ℝ (Fin (n - 2))) a = σ := by
      simp
    exact (hΨ.shift _ hq (EuclideanSpace.single a σ) a).trans (by rw [h2])
  let γ : ℝ → windowSliceComponentGen R.flow x₀ := fun σ => ⟨Γ σ, hsub ⟨σ, rfl⟩⟩
  have hγc : Continuous γ := hΓc.subtype_mk _
  have hγL := openSubsetLipschitzLift n (SliceManifold R.flow (-5 / 8) n)
    (SliceManifold.metric R.flow (-5 / 8) n) (windowSliceComponentGen R.flow x₀) γ hγc hΓlip
  refine ⟨γ, Subtype.ext hΓ0, calibratedLineIntegralCurve n _ (windowSliceMetricGen R.flow x₀)
    (yS a) (hcl.1 a) (fun x' => by simpa using hgr a a x') γ hγc hγL fun σ => ?_⟩
  rw [hid, hid]
  exact hcal σ

/-! ## (G1-Gen) over three children -/

section SplitVocabulary

variable {I : Set ℝ}

/-- **`PastChartIdentitiesGen` with a genuine time derivative and slice smoothness** (port of
`PastChartIdentities'`, `Fin 2 ↦ Fin k`; the junk-derivative repair of
`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean`). -/
def PastChartIdentitiesGen' (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ) :
    Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s < -1 / 2 →
    (∀ (j l : Fin k) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin k) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s < -1 / 2 →
    ∀ (p : c.Carrier) (l : Fin k), HasDerivAt (fun σ => c.chartValue (yinf l) σ p) 0 s) ∧
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s < -1 / 2 → ∀ l : Fin k,
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))))

/-- **Complete calibrated slice lines at times `< -1/2` with `k` coordinates** (port of
`PastSliceLines`). -/
def PastSliceLinesGen (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  ∀ t : I, (t : ℝ) < -1 / 2 → ∀ x : F.Slice t,
    (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart → ∀ l : Fin k,
      ∃ γ : ℝ → F.Slice t, γ 0 = x ∧ (∀ σ, (⟨t, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) ∧
        LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, x⟩ + σ

end SplitVocabulary

section TailTie

variable [NeZero (Module.finrank ℝ E)] {n : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
  {h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D} {Y : ℝ}
  {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u}
    (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}

/-- **A tail tie is a full tie** (port of `CentredLimitPointTieAt.of_tail`). -/
theorem CentredLimitPointTieAtGen.of_tail {κ : ℕ → ℕ} {M : ℕ} {t : ℝ} {v : Fin (n - 2) → ℝ}
    {x : R.flow.SpaceTime} (hv : CentredLimitPointTieAtGen C (κ ∘ (· + M)) t v x) :
    CentredLimitPointTieAtGen C κ t v x := by
  intro xs hxs a
  have hM : StrictMono (· + M : ℕ → ℕ) := fun _ _ hmn => Nat.add_lt_add_right hmn M
  have hxs' : CentredLimitPointsConverge C (κ ∘ (· + M)) (fun _ => t)
      (fun k => xs (k + M)) x := by
    obtain ⟨xs₀, hxs₀, hc⟩ := hxs
    exact ⟨fun k => xs₀ (k + M), fun k => hxs₀ (k + M),
      MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hM hc⟩
  exact (tendsto_add_atTop_iff_nat M).1 (hv (fun k => xs (k + M)) hxs' a)

end TailTie

/-- **Child (S1′-Gen): the tied spacetime limit on `ℛ_{<-1/2}` in dimension `n`** (Bamler III
lines 7127–7131: `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`, Theorem 15.50
(i)–(iii), TeX 5331–5338). For the Gen rows and every subsequence `κ₁` there are `ξ` and
`y∞ : Fin (n-2) → R → ℝ`, tied eventually (along a tail of `κ₁ ∘ ξ` whose rows live at the
time of the point) at every regular point at time `< -1/2`, with the identities
`PastChartIdentitiesGen'` and continuous on `ℛ_{<-1/2}`.

*Why true.* The `n - 2` strong splitting maps are locally uniformly `C^∞`-bounded on `ℛ`
(`Lem_splitting_map_HE_control_beyond`), so a subsequence converges locally smoothly
(`Lem_conv_P_star`) to `y∞`, which satisfies `eq_y_infty_identities` (Theorem 15.50); the tie is
the local smooth convergence read at points. `n` enters only as the number `n - 2` of maps.
*Paper check.* `n = 2`: `Fin 0`, only `ξ` (any) is asserted. `n = 3`: one coordinate.
*`n = 4` counterpart.* `CentredPastTiedLimitStatement'` (rows `CentredPastRows`), PROVED:
`centredPastTiedLimit'` (`LaneAClosuresNov30.lean:111`). *Size.* Port of that chain. -/
def CentredPastTiedLimitStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ,
        (∀ x ∈ pastRegularPart R.flow, ∃ M : ℕ,
          (∀ m, (h.pastLimitRow Y hent (φ ((κ₁ ∘ ξ) (m + M)))).shiftStart ≤ (x.time : ℝ)) ∧
          CentredLimitPointTieAtGen C ((κ₁ ∘ ξ) ∘ (· + M)) (x.time : ℝ)
            (fun a => yinf a x) x) ∧
        PastChartIdentitiesGen' R.flow yinf ∧
        ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)

/-- **Child (S2′-Gen): a tied past limit has complete slice lines, in dimension `n`** (Bamler
III Theorem 15.50 (v), the completeness of `∇y∞_l` for `Δ ≥ 2`, TeX 5343 and proof 5390–5434;
Proposition 16.1, line 5862, for `Δ = 2`; line 7131). With the Proposition 16.1 binder, for an
eventually tied `y∞` with the identities, through every regular point at a time `< -1/2` and in
every direction `l` there is a regular `1`-Lipschitz slice line calibrated by `y∞_l`.

*Why true.* The ties identify `y∞` with the Theorem 15.50 limit of the splitting maps; by
Proposition 16.1 Assumption `Aspt_working_ass` holds for `Δ = 2`, so `∇y∞_l` is complete, and its
integral curve through `x` is the line (unit speed, `y∞_l` increases at unit rate). Nothing uses
`n = 4`. *Paper check.* `n = 2`: `l : Fin 0`, vacuous. `n = 3`: the single field `∇y∞` is complete
on `ℛ_{(-∞,-1)}`. *`n = 4` counterpart.* `CentredPastTiedLinesStatement'`
(`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean:186`), OPEN (S1 leaves: S2′ (a′), b-bd,
b-lines). At `n = 4` the Theorem 15.50 premises hComp `Thm1550CompletenessStatement E 4 2 2` and
hKer (proved) are binders; here they are part of the content (hComp is stated for general `n` as
`Thm1550CompletenessStatement E n 2 (n - 2)` and binds `CanonicalSplittingRegularity n 2`). -/
def CentredPastTiedLinesStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∀ yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ,
      (∀ x ∈ pastRegularPart R.flow, ∃ M : ℕ,
        (∀ m, (h.pastLimitRow Y hent (φ (κ₁ (m + M)))).shiftStart ≤ (x.time : ℝ)) ∧
        CentredLimitPointTieAtGen C (κ₁ ∘ (· + M)) (x.time : ℝ) (fun a => yinf a x) x) →
      PastChartIdentitiesGen' R.flow yinf →
      (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
      PastSliceLinesGen R.flow yinf

/-- **Child (S3′-Gen, generic in `k`): complete parallel gradients generate the past slice
action** (Bamler III Theorem 15.50, line 5343: `ℛ` isometrically splits off `ℝᵏ` as a Ricci flow
spacetime). On an `H`-concentrated metric flow pair over `(-∞, 0]`, `k` coordinates with the
identities `PastChartIdentitiesGen'`, continuous on `ℛ_{<-1/2}` and with complete calibrated
slice lines give a slice action `Ψ` of `ℝᵏ` with `IsPastSpacetimeSplittingGen`.

*Why true.* The parallel fields `∇y∞_l` commute (torsion free, `∇²y∞ = 0`) and commute with
`∂_𝔱` (`∂_𝔱 y∞ = 0`, `Ric(∇y∞_l) = 0`); complete commuting flows give the action (Lee Thm 9.42),
by isometries of each slice, shifting `y∞` by `v`. *Paper check.* `k = 0`: the trivial action.
`k = 1`: the flow of one parallel unit field. *`n = 4` counterpart.* `PastSplittingActionStatement'`
(`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean:214`, `k = 2`), OPEN (Lane C split in
`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean`). -/
def PastSplittingActionStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf →
    (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∃ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      IsPastSpacetimeSplittingGen R.flow yinf Ψ

/-- **(G1-Gen) over (S1′-Gen), (S2′-Gen), (S3′-Gen)** (port of
`centredLimitSpacetimeSplitting_of_children'`). The full tie comes from the eventual tie of
(S1′-Gen) by `CentredLimitPointTieAtGen.of_tail`. -/
theorem centredLimitSpacetimeSplittingGen_of_children {n : ℕ}
    (h1 : CentredPastTiedLimitStatementGen'.{u} E n)
    (h2 : CentredPastTiedLinesStatementGen'.{u} E n)
    (h3 : PastSplittingActionStatementGen'.{u}) :
    CentredLimitSpacetimeSplittingStatementGen.{u} E n := by
  intro _ hP hdim hn A X y s p B δ D h Y hent φ R C hlim κ₁ hκ₁
  obtain ⟨ξ, hξ, yinf, htie, hids, hcont⟩ :=
    h1 hdim hn A X y s p B δ D h Y hent φ R C hlim κ₁ hκ₁
  have hl := h2 hP hdim hn A X y s p B δ D h Y hent φ R C hlim (κ₁ ∘ ξ) (hκ₁.comp hξ) yinf
    htie hids hcont
  obtain ⟨Ψ, hΨ⟩ :=
    h3 (n - 2) R (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hlim.2.1 yinf hids hcont hl
  refine ⟨ξ, hξ, yinf, Ψ, fun x hx => ?_, hΨ⟩
  obtain ⟨M, -, hM⟩ := htie x hx
  exact hM.of_tail

/-- **(α2a′-Gen) over the three children of (G1-Gen).** -/
theorem centredLimitWindowGradientLinesGen'_of_splittingChildren {n : ℕ}
    (h1 : CentredPastTiedLimitStatementGen'.{u} E n)
    (h2 : CentredPastTiedLinesStatementGen'.{u} E n)
    (h3 : PastSplittingActionStatementGen'.{u}) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_spacetimeSplitting
    (centredLimitSpacetimeSplittingGen_of_children h1 h2 h3)

end RicciFlow.Bamler.Structure
