/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkKernelFloorChildren
import RicciFlow.Bamler.Structure.RepointedKernelDensityPointLimitChildren

/-! # (κ1b-2-i-b) over its child: the kernel floor along the link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 (positivity of the
base-changed kernel on `ℛ`, line 7131); Bamler II, arXiv:2008.09298v2, Theorem 9.31 (smooth
convergence on `ℛ`, with the kernels). This file closes the frozen
`CentredLimitWindowLinkKernelFloorStatement` (`CentredLimitWindowLinkRateDecayFloorChildren.lean`)
over the one child `CentredLimitWindowLinkCylinderSubconvergeStatement`
(`CentredLimitWindowLinkKernelFloorChildren.lean`).

* `lkf_kernel_tendsto` (proved): Theorem 9.31 kernel convergence at converging row points with
  **both** times moving, `Kₖ(aₖ; bₖ) → K(z; x)` for `aₖ → z`, `bₖ → x` within `C`, `x ∈ ℛ`,
  `𝔱x < 𝔱z < 0`. The proof is that of `repointedMovingKernelTendsto`, with the evaluation times
  only eventually in the window `(𝔱x - 1, (𝔱x + 𝔱z)/2)`.
* `lkf_limitKernel_pos` (proved): `K(z; x) > 0` for `x ∈ ℛ`, `𝔱x < 𝔱z` (full support,
  `limitPairKernelFullSupport`).
* `lkf_centred_floor` (proved): for the centred rows, row points converging within `C` to a
  regular point before the centre have a positive eventual kernel floor at the centre.
* `centredLimitWindowLinkKernelFloor_of_cylinderSubconverge`: by contradiction, a subsequence of
  cylinder points with kernel `< 1/(k+1)`; the child gives a further subsequence converging to a
  regular point before the centre; `lkf_centred_floor` contradicts the decay.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Kernel convergence with both times moving -/

/-- **Theorem 9.31(c), (e) at converging row points, both times moving.** For an `𝔽`-limit of
limit rows, row points `aₖ → z` and `bₖ → x` within `C`, with `x ∈ ℛ` and `𝔱x < 𝔱z < 0`, the
row kernels `K(aₖ, T + 𝔱aₖ; bₖ, T + 𝔱bₖ)` converge to `K(z; x)`. -/
theorem lkf_kernel_tendsto [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {z x : R.flow.SpaceTime}
    (hx : x ∈ R.flow.regularPart) (hxz : (x.time : ℝ) < z.time) (hz0 : (z.time : ℝ) < 0)
    (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (ha : LimitRowPointConverges C z a)
    (hb : LimitRowPointConverges C x b) :
    Tendsto (fun k => (Z (φ k)).K (a k).point.val ((Z (φ k)).T + (a k).time)
        (b k).point.val ((Z (φ k)).T + (b k).time))
      atTop (𝓝 (R.flow.regularPartHeatKernel z x)) := by
  have hR : R.times = Iic 0 := hZ.2.1
  set w : ℝ := (x.time : ℝ) - 1 with hwdef
  set m : ℝ := ((x.time : ℝ) + z.time) / 2 with hmdef
  have hw0 : w < 0 := by linarith
  have hat : ∀ᶠ k in atTop, ((a k).time : ℝ) ∈ Ioo m 0 :=
    ha.tendsto_time.eventually (Ioo_mem_nhds (by linarith) hz0)
  have hbt : ∀ᶠ k in atTop, ((b k).time : ℝ) ∈ Ioo w m :=
    hb.tendsto_time.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim w
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hat
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hbt
  set M := max N (max N₁ N₂) with hMdef
  obtain ⟨hlt, hS⟩ := hN M (le_max_left _ _)
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial hw0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XA := limitRowFamilyPoint z a with hXA
  set XB := limitRowFamilyPoint x b with hXB
  have htA : ∀ o : Option ℕ, ((XA (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (z.time : ℝ) ∈ Ioo w 0
      exact ⟨by linarith, hz0⟩
    | some k =>
      change ((a (k + M)).time : ℝ) ∈ Ioo w 0
      have h := hN₁ (k + M) (by omega)
      exact ⟨by linarith [h.1], h.2⟩
  have htB : ∀ o : Option ℕ, ((XB (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (x.time : ℝ) ∈ Ioo w 0
      exact ⟨by linarith, by linarith⟩
    | some k =>
      change ((b (k + M)).time : ℝ) ∈ Ioo w 0
      have h := hN₂ (k + M) (by omega)
      exact ⟨h.1, by linarith [h.2]⟩
  have hwA := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).time) htA
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).point) ∅ (ha.comp_strictMono hκ)
  have hwB := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).time) htB
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).point) ∅ (hb.comp_strictMono hκ)
  -- the window points
  let WA : ∀ o, (limitRowWindow Z φ R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XA (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z φ R M o).subset (XA (o.map (fun k => k + M))).time.2, htA o⟩,
        (XA (o.map (fun k => k + M))).time.2⟩⟩, (XA (o.map (fun k => k + M))).point⟩
  let WB : ∀ o, (limitRowWindow Z φ R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XB (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z φ R M o).subset (XB (o.map (fun k => k + M))).time.2, htB o⟩,
        (XB (o.map (fun k => k + M))).time.2⟩⟩, (XB (o.map (fun k => k + M))).point⟩
  have hWA : (limitRowWindowCorrespondence Z φ R C M w).PointConvergesWithin
      (fun o => (extend (WA none) (fun n => WA (some n)) o).time)
      (fun o => (extend (WA none) (fun n => WA (some n)) o).point) (∅ ∩ Ioo w 0) := by
    have he : WA = extend (WA none) (fun n => WA (some n)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr he _).mp hwA
  have hWB : (limitRowWindowCorrespondence Z φ R C M w).PointConvergesWithin
      (fun o => (extend (WB none) (fun n => WB (some n)) o).time)
      (fun o => (extend (WB none) (fun n => WB (some n)) o).point) (∅ ∩ Ioo w 0) := by
    have he : WB = extend (WB none) (fun n => WB (some n)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr he _).mp hwB
  -- `x ∈ ℛ ⊆ ℛ*` of the window
  have hy : WB none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M w) (∅ ∩ Ioo w 0)
      hI hIn hcompat :=
    limitRowRegularStar E Y Z hlim φ R C hZ w M hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart Z φ R hR M w x.time.2 (htB none) x.point hx)
  have hT := kernel_tendsto_of_pointConvergesWithin hS hI hIn hcompat hy
    (show ((WB none).time : ℝ) < (WA none).time from hxz) (fun n => WA (some n))
    (fun n => WB (some n)) hWA hWB
  -- the limit kernel
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  set Jw : Set ℝ := (Iic (0 : ℝ) ∩ Ioo w 0) ∩ R.times with hJwdef
  have hJc : Jw.OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hJ : ∀ t : Jw, IsLeftAccumulationTime Jw t := by
    intro t
    have h1 : w < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(w + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (w + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (w + t) / 2 < (t : ℝ) by linarith
  have hRI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht =>
    ⟨t - 1, hmem _ (by rw [hR] at ht; simp only [mem_Iic] at ht; linarith), by linarith⟩
  have hopen : IsOpen (Subtype.val ⁻¹' Jw : Set R.times) := by
    have he : (Subtype.val ⁻¹' Jw : Set R.times) = Subtype.val ⁻¹' Ioo w 0 := by
      ext t
      exact ⟨fun h => h.1.2, fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h⟩, t.2⟩⟩
    rw [he]
    exact isOpen_Ioo.preimage continuous_subtype_val
  have hlimeq : (limitRowWindow Z φ R M w none).flow.regularPartHeatKernel (WA none) (WB none) =
      R.flow.regularPartHeatKernel z x :=
    regularPartHeatKernel_restrict_eq (F := R.flow) (inter_subset_right : Jw ⊆ R.times)
      hRI hRl hJc hopen hJ (WA none) (WB none)
  -- the stage kernels are the row kernels
  have hseq : ∀ k, (limitRowWindow Z φ R M w (some k)).flow.regularPartHeatKernel (WA (some k))
      (WB (some k)) = (Z (φ (k + M))).K (a (k + M)).point.val
        ((Z (φ (k + M))).T + (a (k + M)).time) (b (k + M)).point.val
        ((Z (φ (k + M))).T + (b (k + M)).time) := by
    intro k
    have hak := hN₁ (k + M) (by omega)
    have hbk := hN₂ (k + M) (by omega)
    have hts : ((b (k + M)).time : ℝ) < (a (k + M)).time := by linarith [hbk.2, hak.1]
    exact limitRowStageKernel Y Z φ R M w k (hlt k) _ _ (WA (some k)).time.2 (WB (some k)).time.2
      (WA (some k)).point (WB (some k)).point hts
  have hT2 : Tendsto (fun k => (Z (φ (k + M))).K (a (k + M)).point.val
      ((Z (φ (k + M))).T + (a (k + M)).time) (b (k + M)).point.val
      ((Z (φ (k + M))).T + (b (k + M)).time)) atTop (𝓝 (R.flow.regularPartHeatKernel z x)) := by
    rw [← hlimeq]
    exact hT.congr hseq
  exact (tendsto_add_atTop_iff_nat M).1 hT2

/-- **The limit kernel is positive on `ℛ` before its base point** (full support of the
conjugate kernel measures of a metric flow pair, `limitPairKernelFullSupport`). -/
theorem lkf_limitKernel_pos {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hR : R.times = Iic 0)
    {z x : R.flow.SpaceTime} (hx : x ∈ R.flow.regularPart) (hxz : (x.time : ℝ) < z.time) :
    0 < R.flow.regularPartHeatKernel z x := by
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ τ ∈ R.times, ∃ s ∈ R.times, s < τ := by
    intro τ hτ
    refine ⟨τ - 1, ?_, by linarith⟩
    rw [hR] at hτ ⊢
    exact (show τ - 1 ≤ 0 by linarith [show τ ≤ 0 from hτ])
  rw [_root_.Bamler.MetricFlow.regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hx hxz,
    _root_.Bamler.MetricFlow.sliceSupport_eq_kernel_support R.flow _ z.time hxz z.point,
    limitPairKernelFullSupport R z _ hxz]
  exact mem_univ _

/-! ## The centred floor at converging points -/

/-- **A kernel floor at the centre for row points converging to `ℛ` before it.** Along a
subsequence `κ` with `(pₘ, zₘ) → x₀` within `C` (shifted time `-1/2`), row points `xₙ` at
shifted times `tₙ` converging within `C` to a regular point `x∞` with `𝔱(x∞) < -1/2` have
`K(pₘ, zₘ; xₙ, zₘ + 1/2 + tₙ) ≥ c > 0` eventually. -/
theorem lkf_centred_floor [NeZero (Module.finrank ℝ E)] {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {x₀ xinf : R.flow.SpaceTime}
    (hx₀ : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) x₀)
    (hx : xinf ∈ R.flow.regularPart) (hxt : (xinf.time : ℝ) < -1 / 2) {ts : ℕ → ℝ}
    {xs : ∀ n, (X (φ (κ n))).data.M} (hc : CentredLimitPointsConverge C κ ts xs xinf) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ (h.poleSource (φ (κ n))).kernel (p (φ (κ n))) (z (φ (κ n))).time (xs n)
        ((z (φ (κ n))).time + 1 / 2 + ts n) := by
  obtain ⟨as, has, hac⟩ := centredLimitPointsConverge_toSubseq hx₀
  obtain ⟨bs, hbs, hbc⟩ := centredLimitPointsConverge_toSubseq hc
  have hZ' := isLimitRowSlabLimit_subseq hlim hκ
  have hx0t : (x₀.time : ℝ) = -1 / 2 :=
    tendsto_nhds_unique hac.tendsto_time
      (tendsto_const_nhds.congr fun k => ((has k).1).symm)
  have key := lkf_kernel_tendsto (h.limitRow_tolerance_tendsto Y hent) hZ' hx
    (by rw [hx0t]; exact hxt) (by rw [hx0t]; norm_num) as bs hac hbc
  have hpos := lkf_limitKernel_pos hlim.2.1 hx (show (xinf.time : ℝ) < x₀.time by
    rw [hx0t]; exact hxt)
  refine ⟨R.flow.regularPartHeatKernel x₀ xinf / 2, half_pos hpos,
    (key.eventually (lt_mem_nhds (half_lt_self hpos))).mono fun n hn => le_of_lt ?_⟩
  rw [(has n).1, (has n).2, (hbs n).1, (hbs n).2] at hn
  have he : (z (φ (κ n))).time + 1 / 2 + -1 / 2 = (z (φ (κ n))).time := by ring
  refine hn.trans_eq ?_
  change (h.poleSource (φ (κ n))).kernel (p (φ (κ n))) ((z (φ (κ n))).time + 1 / 2 + -1 / 2)
    (xs n) ((z (φ (κ n))).time + 1 / 2 + ts n) = _
  rw [he]

/-! ## The parent -/

/-- **(κ1b-2-i-b) over the cylinder subconvergence child** (see the module docstring). -/
theorem centredLimitWindowLinkKernelFloor_of_cylinderSubconverge
    (h1 : CentredLimitWindowLinkCylinderSubconvergeStatement.{u} E) :
    CentredLimitWindowLinkKernelFloorStatement.{u} E := by
  intro _ hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 r hr0 hr1 hrev
  by_contra hne
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ¬ ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
      ∀ s' ∈ Icc ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s - (r / 2) ^ 2)
        ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s),
      ∀ w' ∈ riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
          ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s))
          (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) (r / 2),
        1 / ((k : ℝ) + 1) ≤ (h.poleSource (φ ((κ ∘ κ' ∘ ψ) n))).kernel
          (p (φ ((κ ∘ κ' ∘ ψ) n))) (z (φ ((κ ∘ κ' ∘ ψ) n))).time w' s' := fun k =>
    Filter.not_eventually.mp fun hk => hne ⟨_, by positivity, hk⟩
  obtain ⟨μ, hμ, hμP⟩ := Filter.extraction_forall_of_frequently hfreq
  push Not at hμP
  choose sq hsq s'q hs'q wq hwq hlt using hμP
  obtain ⟨μ', hμ', xinf, hxreg, hxt, hxc⟩ := h1 hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R
    C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv
    hcpt hext Lc hreach ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 r
    hr0 hr1 hrev μ hμ sq s'q wq hsq hs'q hwq
  have hκ₂ : StrictMono ((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ') :=
    (hκ.comp (hκ'.comp hψ)).comp (hμ.comp hμ')
  have hp' : CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ') (fun _ => -1 / 2)
      (fun n => p (φ (((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ') n))) (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) :=
    centredLimitPointsConverge_comp hp (hκ'.comp (hψ.comp (hμ.comp hμ')))
  obtain ⟨c₁, hc₁, hev⟩ := lkf_centred_floor h Y hent hlim hκ₂ hp' hxreg hxt hxc
  have hsmall : ∀ᶠ n in atTop, 1 / ((μ' n : ℝ) + 1) < c₁ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hμ'.tendsto_atTop).eventually
      (gt_mem_nhds hc₁)
  obtain ⟨n, hn1, hn2⟩ := (hev.and hsmall).exists
  have hb := hlt (μ' n)
  have he : (z (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).time + 1 / 2 +
      (s'q (μ' n) - (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).T) = s'q (μ' n) := by
    change (z (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).time + 1 / 2 +
      (s'q (μ' n) - ((z (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).time + 1 / 2)) = s'q (μ' n)
    ring
  change c₁ ≤ (h.poleSource (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).kernel
    (p (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))) (z (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).time (wq (μ' n))
    ((z (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).time + 1 / 2 +
      (s'q (μ' n) - (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ (μ' n))))).T)) at hn1
  rw [he] at hn1
  linarith

end RicciFlow.Bamler.Structure
