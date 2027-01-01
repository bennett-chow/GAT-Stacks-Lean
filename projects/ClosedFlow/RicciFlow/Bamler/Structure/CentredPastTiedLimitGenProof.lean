/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentificationGenProof
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationLeavesGenProof
import RicciFlow.Bamler.Structure.CentredLimitWindowGradientLinesGenSplit
import RicciFlow.Bamler.Structure.CentredPastReachProof
import RicciFlow.Order.StrictMonoDiagonal

/-! # (b-α) over its three open children, and (S1′-Gen) over the window child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7146; Theorem 15.50 (TeX 5331–5338, (i)–(iii), `eq_y_infty_identities`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31(c).

* `centredLimitFlatTranslationSliceGen_of_remaining`: (b-α)
  `CentredLimitFlatTranslationSliceStatementGen` over (α2a′-Gen), (α3a′-Gen), (α3b′-Gen) only,
  with (α1′-Gen) `centredLimitWindowCoordinateGen'` (J158), (α2b-Gen)
  `parallelGradientTranslationGen` and (αL-Gen) `orthonormalGradientLipschitzGen` (J177).
* (S1′-Gen) `CentredPastTiedLimitStatementGen'` (`CentredLimitWindowGradientLinesGenSplit.lean`)
  over one child, (W-Gen) `CentredPastWindowTiedLimitStatementGen`: the port of the `n = 4`
  assembly `centredPastTiedLimit'_of_window` (`CentredPastReachProof.lean:79`) =
  `centredPastTiedLimit'_of_children` (`CentredPastTiedLimitChildren.lean:197`) with the proved
  reach child `centredPastReach` (`CentredPastReachProof.lean:39`).

*Classification of the `n = 4` sub-lemmas.* Reused unchanged (bare `LimitRow`, any `k`, or
order theory): `exists_strictMono_diagonal`, `mem_window_natCeil`,
`IsLimitRowSlabLimit.exists_setting_restrict`, `limitRowWindow_nontrivial`,
`limitRowSpacetimeGlueAlongTendsto_of_core`, `limitRowGlueMapsCoreTendsto'`,
`limitRowGlueFloorsWorldline`, `LimitRow.shiftStart_tendsto_atBot`,
`pointConvergesWithin_reindex_comp`-style tail reindexing. Ported (`CentredPastRows`, `Fin 2`,
`h.limitRow`): the reach `centredPastReachGen` (`h.limitRow ↦ h.pastLimitRow Y hent`,
`limitRow_shiftStart ↦ pastLimitRow_shiftStart`, `inv_ge ↦ pastInvGe`) and the window assembly
`centredPastTiedLimitGen'_of_window` (`Fin 2 ↦ Fin (n - 2)`, `h.tendsto, h.pos ↦
h.tol_tendsto, h.tol_pos`).

The window child (W-Gen) is the dimension-`n` form of `CentredPastWindowTiedLimitStatement`
(`CentredPastTiedLimitChildren.lean:130`), PROVED at `n = 4` as `centredPastWindowTiedLimit'`
(`LaneAClosuresNov30.lean:107`) by `centredPastWindowTiedLimit_of_children'`
(`CentredPastWindowTiedLimitChildrenPrime.lean:201`, 140 lines) over (G′)
`limitRowWindowTiedCompactness' 2` (bare `LimitRow`, any `k`: reused at `k = n - 2`), (B′)
`centredPastWindowCoordBound'` (`CentredPastWindowCoordBoundProof.lean:544`, `finrank = 4`
constants, ~700-line file), (L) `centredPastWindowLocalLimit` (`CentredPastWindowLocalLimitProof
.lean:55`, ~180 lines) and (H) `centredPastWindowLimitHeat` (`LimitRowChartCoeffTendstoProof
.lean:207`), the last two over the coordinate sup `centredWindowChartCoordSup`
(`CentredWindowRowPoleKernelBoundProof.lean:212`).

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ`, all-`Δ` or
`ℛ = ℛ*` input.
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

/-! ## (b-α) over (α2a′-Gen), (α3a′-Gen), (α3b′-Gen) -/

/-- **(b-α) over its three open children**: (α1′-Gen), (α2b-Gen) and (αL-Gen) are proved. -/
theorem centredLimitFlatTranslationSliceGen_of_remaining {n : ℕ}
    (h2a : CentredLimitWindowGradientLinesStatementGen'.{u} E n)
    (h3a : CentredLimitWindowFiberOriginStatementGen'.{u} E n)
    (h3b : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CentredLimitFlatTranslationSliceStatementGen.{u} E n :=
  centredLimitFlatTranslationSliceGen_of_children centredLimitWindowCoordinateGen' h2a
    parallelGradientTranslationGen orthonormalGradientLipschitzGen h3a h3b

/-! ## The window vocabulary with `k` coordinates -/

section Vocabulary

variable {I : Set ℝ}

/-- **`PastChartIdentitiesGen'` on the window `(a, -1/2)`** (port of
`PastWindowChartIdentities'`, `Fin 2 ↦ Fin k`). -/
def PastWindowChartIdentitiesGen' (F : MetricFlow.{u} I) (a : ℝ) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) : Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo a (-1 / 2) →
    (∀ (j l : Fin k) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin k) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s ∈ Ioo a (-1 / 2) →
    ∀ (p : c.Carrier) (l : Fin k), HasDerivAt (fun σ => c.chartValue (yinf l) σ p) 0 s) ∧
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo a (-1 / 2) → ∀ l : Fin k,
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))))

end Vocabulary

section Tie

variable [NeZero (Module.finrank ℝ E)] {n : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
  {h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D} {Y : ℝ}
  {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u}
    (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}

/-- The Gen tie depends on the index map only through its values (port of
`CentredLimitPointTieAt.congr_index`). -/
theorem CentredLimitPointTieAtGen.congr_index {κ κ' : ℕ → ℕ} (hk : κ = κ') {t : ℝ}
    {v : Fin (n - 2) → ℝ} {x : R.flow.SpaceTime} (hv : CentredLimitPointTieAtGen C κ t v x) :
    CentredLimitPointTieAtGen C κ' t v x := by
  subst hk
  exact hv

end Tie

/-! ## The window child -/

/-- **Child (W-Gen): the tied limit on one past window, in dimension `n`** (Bamler III lines
7127–7131, Theorem 15.50 (i)–(iii) on the window `(a, -1/2)`, `eq_y_infty_identities`; port of
`CentredPastWindowTiedLimitStatement`, `CentredPastTiedLimitChildren.lean:130`). For the Gen rows
and every subsequence `κ` there are `ξ` and `y∞ : Fin (n-2) → R → ℝ`, tied along `κ ∘ ξ ∘ θ`
for every further subsequence `θ` at every regular point with time in `(a, -1/2)`, with the
window identities `PastWindowChartIdentitiesGen'` and continuous on the regular window part.

*Why true.* The `n - 2` normalized splitting maps are smooth heat solutions on the row window
`[sᵢ + 1/2 + a, sᵢ]` eventually (`CentredSplitRowsGen.smooth`, `.heat`, `δᵢ⁻¹ → ∞`), bounded on
space-time neighbourhoods of regular window points (`Lem_splitting_map_HE_control_beyond`), so
(G′) `limitRowWindowTiedCompactness'` at `k = n - 2` gives the tied limit; it is locally a smooth
coordinate limit on chart slices (Theorem 9.31), hence parallel with orthonormal gradients
(the past splitting, `centredLimitPastSplittingGen_of_kernelFloor`) and time-constant (heat
equation with `Δ y∞ = tr ∇²y∞ = 0`). `n` enters only as the number of maps.
*Paper check.* `n = 2` (`k = 0`): `ξ = id`, `y∞` over `Fin 0`; every clause is vacuous.
`n = 3` (`k = 1`): one parallel unit-gradient coordinate on the window.
*`n = 4` counterpart.* PROVED, `centredPastWindowTiedLimit'` (`LaneAClosuresNov30.lean:107`)
over (G′) (generic, reused) and the `CentredPastRows` children (B′), (L), (H) (ports). -/
def CentredPastWindowTiedLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ,
        (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
          (x.time : ℝ) ∈ Ioo a (-1 / 2) →
          CentredLimitPointTieAtGen C (fun m => κ (ξ (θ m))) (x.time : ℝ)
            (fun l => yinf l x) x) ∧
        PastWindowChartIdentitiesGen' R.flow a yinf ∧
        ∀ l, ContinuousOn (yinf l) {x | x ∈ R.flow.regularPart ∧ (x.time : ℝ) ∈ Ioo a (-1 / 2)}

/-! ## The reach, proved -/

/-- **The reach (R-Gen), proved** (port of `centredPastReach`, `CentredPastReachProof.lean:39`).
Along a further subsequence of any subsequence `σ`, every regular point at time `< -1/2` is the
limit within `C` of row points at its own shifted time. -/
theorem centredPastReachGen [NeZero (Module.finrank ℝ E)] {n : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
    {δ D : ℕ → ℝ} (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (x : R.flow.SpaceTime) (hx : x ∈ pastRegularPart R.flow) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ xs : ∀ m, (X (φ (σ (θ m)))).data.M,
      CentredLimitPointsConverge C (fun m => σ (θ m)) (fun _ => (x.time : ℝ)) xs x := by
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hs0 : (x.time : ℝ) < 0 := by linarith [hx.2]
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim ((x.time : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hIw := hS.ordConnected_times
  have hInw := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcw := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim
    ((x.time : ℝ) - 1) N hlt hS hIw hInw hcw σ hσ
  -- the slab starts along `σ ∘ ns` tend to `-∞` and are negative
  let st : ℕ → ℝ := fun k => (h.pastLimitRow Y hent (φ (σ (ns k)))).shiftStart
  have hst : Tendsto st atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot _ htol).comp (hlim.1.comp (hσ.comp hns)).tendsto_atTop
  have hneg : ∀ k, st k < 0 := fun k => by
    change (h.pastLimitRow Y hent (φ (σ (ns k)))).shiftStart < 0
    rw [h.pastLimitRow_shiftStart]
    have := h.pastInvGe (φ (σ (ns k)))
    linarith
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hst.eventually (eventually_le_atBot (x.time : ℝ)))
  let sk : ℕ → ℝ := fun k => max (x.time : ℝ) (st k)
  have hsk : ∀ k, N' ≤ k → sk k = x.time := fun k hk => max_eq_left (hN' k hk)
  have hskt : Tendsto sk atTop (𝓝 (x.time : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N', fun k hk => (hsk k hk).symm⟩)
  have h1 := hpt x hx.1 ⟨by linarith, hs0⟩ sk hskt fun k =>
    ⟨le_max_right _ _, max_lt hs0 (hneg k)⟩
  have h1' : CentredLimitPointsConverge C (σ ∘ ns) sk (fun k => D'.map k x) x := h1
  have hθ : StrictMono fun m : ℕ => m + N' := fun _ _ hab => Nat.add_lt_add_right hab N'
  have h2 := h1'.comp hθ
  have h3 : sk ∘ (fun m : ℕ => m + N') = fun _ => (x.time : ℝ) :=
    funext fun m => hsk _ (Nat.le_add_left _ _)
  rw [h3] at h2
  exact ⟨fun m => ns (m + N'), hns.comp hθ, _, h2⟩

/-! ## The assembly -/

/-- **(S1′-Gen) over (W-Gen)** (port of `centredPastTiedLimit'_of_children` with the proved
reach). A diagonal over the windows `(-k - 1, -1/2)`; the window limits agree on overlaps by
the reach and the ties; the row condition from `shiftStart = -(1/2 + δᵢ⁻¹) → -∞`. -/
theorem centredPastTiedLimitGen'_of_window {n : ℕ}
    (hW : CentredPastWindowTiedLimitStatementGen.{u} E n) :
    CentredPastTiedLimitStatementGen'.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ₁ hκ₁
  let aw : ℕ → ℝ := fun k => -(k : ℝ) - 1
  let P : ℕ → (ℕ → ℕ) → Prop := fun k f => ∃ yk : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
      (x.time : ℝ) ∈ Ioo (aw k) (-1 / 2) →
      CentredLimitPointTieAtGen C (fun m => κ₁ (f (θ m))) (x.time : ℝ) (fun l => yk l x) x) ∧
    PastWindowChartIdentitiesGen' R.flow (aw k) yk ∧
    ∀ l, ContinuousOn (yk l) {x | x ∈ R.flow.regularPart ∧ (x.time : ℝ) ∈ Ioo (aw k) (-1 / 2)}
  have hstep : ∀ k (g : ℕ → ℕ), StrictMono g → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (g ∘ ψ) := by
    intro k g hg
    obtain ⟨ξ, hξ, yk, ht, hi, hc⟩ :=
      hW hdim hn A X y s p B δ D h Y hent φ R C hlim (aw k) (κ₁ ∘ g) (hκ₁.comp hg)
    exact ⟨ξ, hξ, yk, ht, hi, hc⟩
  have hsub : ∀ k (f : ℕ → ℕ), StrictMono f → P k f →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → P k (f ∘ ψ) := by
    rintro k f - ⟨yk, ht, hi, hc⟩ ψ hψ
    exact ⟨yk, fun θ hθ => ht (ψ ∘ θ) (hψ.comp hθ), hi, hc⟩
  obtain ⟨d, hd, hP⟩ := _root_.exists_strictMono_diagonal (P := P) hstep hsub
  choose yk hyt hyi hyc using hP
  let kk : ℝ → ℕ := fun t => ⌈-t⌉₊
  have hkk : ∀ t : ℝ, t < -1 / 2 → t ∈ Ioo (aw (kk t)) (-1 / 2) := fun t ht =>
    mem_window_natCeil ht
  let yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ := fun l x => yk (kk (x.time : ℝ)) l x
  -- the rows eventually contain every past time
  have hlive : ∀ t : ℝ, ∃ N : ℕ, ∀ m, N ≤ m →
      (h.pastLimitRow Y hent (φ (κ₁ (d m)))).shiftStart ≤ t := by
    intro t
    have hδ : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h.tol_tendsto, Eventually.of_forall h.tol_pos⟩
    have hinv := (tendsto_inv_nhdsGT_zero.comp hδ).comp
      ((hlim.1.comp (hκ₁.comp hd)).tendsto_atTop)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hinv.eventually_ge_atTop (-(1 / 2) - t))
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    simp only [Function.comp_apply] at h1
    rw [h.pastLimitRow_shiftStart Y hent]
    linarith
  -- the window limits agree on overlaps
  have hcons : ∀ (j k : ℕ) (x : R.flow.SpaceTime), x ∈ R.flow.regularPart →
      (x.time : ℝ) ∈ Ioo (aw j) (-1 / 2) → (x.time : ℝ) ∈ Ioo (aw k) (-1 / 2) →
      ∀ l, yk j l x = yk k l x := by
    intro j k x hx hj hk l
    have hσ : StrictMono fun m => κ₁ (d (m + (j + k))) :=
      hκ₁.comp (hd.comp fun _ _ hab => Nat.add_lt_add_right hab _)
    obtain ⟨θ, hθ, xs, hxs⟩ := centredPastReachGen h Y hent φ R C hlim _ hσ x ⟨hx, hj.2⟩
    have hθk : StrictMono fun m => θ m + k := fun _ _ hab => Nat.add_lt_add_right (hθ hab) k
    have hθj : StrictMono fun m => θ m + j := fun _ _ hab => Nat.add_lt_add_right (hθ hab) j
    have tj := (hyt j _ hθk x hx hj).congr_index (κ' := fun m => κ₁ (d (θ m + (j + k))))
      (funext fun m => by simp only [Nat.add_assoc, Nat.add_comm k j])
    have tk := (hyt k _ hθj x hx hk).congr_index (κ' := fun m => κ₁ (d (θ m + (j + k))))
      (funext fun m => by simp only [Nat.add_assoc])
    exact tendsto_nhds_unique (tj xs hxs l) (tk xs hxs l)
  refine ⟨d, hd, yinf, fun x hx => ?_, ⟨?_, ?_, ?_⟩, fun l => ?_⟩
  · -- the eventual tie
    obtain ⟨N, hN⟩ := hlive (x.time : ℝ)
    refine ⟨N + kk (x.time : ℝ), fun m => hN _ (by omega), ?_⟩
    have hθ : StrictMono fun m => m + N := fun _ _ hab => Nat.add_lt_add_right hab _
    exact (hyt (kk (x.time : ℝ)) _ hθ x hx.1 (hkk _ hx.2)).congr_index
      (funext fun m => by simp only [Function.comp_apply, Nat.add_assoc])
  · intro c t ht ht'
    exact (hyi (kk t)).1 c t ht (hkk t ht')
  · intro c t hti ht' q l
    have hw := (hyi (kk t)).2.1 c t hti (hkk t ht') q l
    refine hw.congr_of_eventuallyEq ?_
    have hU : Ioo (aw (kk t)) (-1 / 2) ∩ interior c.times ∈ 𝓝 t :=
      inter_mem (isOpen_Ioo.mem_nhds (hkk t ht')) (isOpen_interior.mem_nhds hti)
    filter_upwards [hU] with σ hσ
    have hσc : σ ∈ c.times := interior_subset hσ.2
    rw [c.chartValue_of_mem _ hσc, c.chartValue_of_mem _ hσc]
    have hreg : c.toSpaceTime (q, ⟨σ, hσc⟩) ∈ R.flow.regularPart :=
      ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hσ.2), ⟨(q, ⟨σ, hσc⟩), rfl⟩⟩
    exact hcons (kk σ) (kk t) _ hreg (hkk σ hσ.1.2) hσ.1 l
  · intro c t ht ht' l
    exact (hyi (kk t)).2.2 c t ht (hkk t ht') l
  · intro x hx
    set k := kk (x.time : ℝ)
    have hU : {z : R.flow.SpaceTime | (z.time : ℝ) ∈ Ioo (aw k) (-1 / 2)} ∈ 𝓝 x :=
      (isOpen_Ioo.preimage R.flow.continuous_time).mem_nhds (hkk _ hx.2)
    refine (continuousWithinAt_inter hU).1 ?_
    have h1 : ContinuousWithinAt (yk k l) (pastRegularPart R.flow ∩
        {z : R.flow.SpaceTime | (z.time : ℝ) ∈ Ioo (aw k) (-1 / 2)}) x :=
      (hyc k l x ⟨hx.1, hkk _ hx.2⟩).mono fun z hz => ⟨hz.1.1, hz.2⟩
    refine h1.congr (fun z hz => ?_) rfl
    exact hcons _ k z hz.1.1 (hkk _ hz.1.2) hz.2 l

/-- **(α2a′-Gen) over (W-Gen), (S2′-Gen) and (S3′-Gen).** -/
theorem centredLimitWindowGradientLinesGen'_of_windowChildren {n : ℕ}
    (hW : CentredPastWindowTiedLimitStatementGen.{u} E n)
    (h2 : CentredPastTiedLinesStatementGen'.{u} E n)
    (h3 : PastSplittingActionStatementGen'.{u}) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_splittingChildren
    (centredPastTiedLimitGen'_of_window hW) h2 h3

end RicciFlow.Bamler.Structure
