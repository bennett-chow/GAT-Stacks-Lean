/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRepointedKernelPointLimit
import RicciFlow.Bamler.Structure.CentredLimitBaseKernelPositive
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof
import RicciFlow.Bamler.Structure.Thm1560NashBallKidsProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-! # The repointed kernel density at one chart point, split and filled

Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`: Theorem 9.31 (`Thm_smooth_convergence`,
l.5430), parts (c) (l.5442) and (e) (`Thm_smooth_convergence_e`, l.5446); Definition 6.10;
Theorem 9.12(f). Bamler III, arXiv:2009.03243v2, `Cor_RRstar_RR` (l.5264, `ℛ ⊆ ℛ*` on limit
rows, `limitRowRegularStar`).

The open child `RepointedKernelDensityPointLimitStatement` (`CentredRepointedKernelPointLimit`)
is closed here by `repointedKernelDensityPointLimit_of_children` over two named children, both
proved in this file, and two transfer lemmas.

* (D1, D4) **Regularity and identification at the chart point**
  (`RepointedChartKernelIdentificationStatement`, proved by `repointedChartKernelIdentification`):
  for `t < 𝔱(x∞) < 0`, the chart point `c'(y', t)` is a regular point of `R`
  (`limitRowChartTimesNhd`: chart times below `0` are relatively open), and
  `K(x∞; c'(y', t)) = v(y')`: `eq_regularPartHeatKernel_of_comap_eq_withDensity` applied to
  `max v 0`, and `K(x∞; ·) > 0` on `ℛ` (`regularPartHeatKernel_pos_iff_mem_sliceSupport` with the
  full support `limitPairKernelFullSupport`), so `max (v y') 0 = v y'`.
* (D2) **Transfer of row convergence to the subsequence** (`centredLimitPointsConverge_comp`,
  `centredLimitPointsConverge_toSubseq`, proved): convergence along `κ` passes to `κ ∘ κ'`
  (`pointConvergesWithin_reindex_comp`), and convergence along `ψ` within `C` is convergence of
  row points of `φ ∘ ψ` within `thm1528SubseqCorrespondence Z φ R C ψ`
  (`pointConvergesWithin_heq_transport`); `isLimitRowSlabLimit_subseq` keeps the slab limit.
* (D3) **Theorem 9.31(c), (e) for moving base points** (`RepointedMovingKernelTendstoStatement`,
  proved by `repointedMovingKernelTendsto`): for `aₖ → z`, `bₖ → x` within `C`, `x ∈ ℛ`,
  `𝔱x < 𝔱z < 0`, `𝔱bₖ = 𝔱x` eventually (the times `𝔱aₖ` move), the row kernels
  `K(aₖ; bₖ) → K(z; x)`. This is `kernel_tendsto_of_limitRowPointConverges`
  (`Thm1560RegularKernelApproxProof.lean`) with the base times only eventually in `(𝔱x, 0)`: on
  the window `(𝔱x - 1, 0)` of a far tail, `x ∈ ℛ*` by `limitRowRegularStar` (the only use of
  `ℛ ⊆ ℛ*`), and `kernel_tendsto_of_pointConvergesWithin` (atlas of Theorem 9.21, field (c)
  capture and the chartwise (e) `ConvergenceChart.heatKernel_tendsto`) gives the convergence; the
  window stage kernel is the row kernel (`limitRowStageKernel`) and the window limit kernel is
  that of `R` (`regularPartHeatKernel_restrict_eq`).

## Refute verdicts

(D1, D4) True as frozen. Not vacuous (static flat rows; Gaussian kernel). `t < 𝔱(x∞) < 0` keeps
`t` off the singleton top slice, as `limitRowChartTimesNhd` requires. A junk density is excluded:
continuous densities of `ν_{x∞;t}` are unique on the chart, and negative values are excluded by
`K > 0` (full support for every base point, `Prop_supp_XX`).
(D3) True as frozen. Restricted to limit-row slab limits (no generic pairs: the collapsing
`T² × S¹_ε` example is excluded, since `x ∈ ℛ` is moved into `ℛ*` only by `limitRowRegularStar`).
Times: `𝔱aₖ → 𝔱z ∈ (𝔱x, 0)`, so `𝔱bₖ = 𝔱x < 𝔱aₖ` eventually and the row kernel is evaluated
forward in time; only eventual behaviour is asserted. `z` is arbitrary (not required in `ℛ`),
as in Theorem 9.31(e) through Definition 6.10.
`ℛ* ⊆ ℛ` and `ℛ = ℛ*` are not used.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (D1, D4) Regularity and identification at the chart point -/

variable (E) in
/-- **Child (D1, D4): the chart point is regular and the limit kernel there is `v`.** For an
`𝔽`-limit of limit rows, a point `x∞` with `𝔱(x∞) < 0`, a regular chart `c'`, a chart time
`t < 𝔱(x∞)` and a continuous chart density `v` of `ν_{x∞;t}`, the chart point `c'(y', t)` lies
in `ℛ` and `K(x∞; c'(y', t)) = v(y')`. -/
def RepointedChartKernelIdentificationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (xinf : R.flow.SpaceTime), (xinf.time : ℝ) < 0 →
      ∀ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times) (hle : t ≤ (xinf.time : ℝ)),
        t < xinf.time →
      ∀ v : c'.Carrier → ℝ, IsBaseKernelChartDensity R.flow xinf c' t ht hle v →
      ∀ y' : c'.Carrier,
        c'.toSpaceTime (y', ⟨t, ht⟩) ∈ R.flow.regularPart ∧
          R.flow.regularPartHeatKernel xinf (c'.toSpaceTime (y', ⟨t, ht⟩)) = v y'

/-- **(D1, D4), proved.** -/
theorem repointedChartKernelIdentification :
    RepointedChartKernelIdentificationStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ xinf hx0 c' t ht hle htx v hv y'
  have hR : R.times = Iic 0 := hZ.2.1
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ τ ∈ R.times, ∃ s ∈ R.times, s < τ := by
    intro τ hτ
    refine ⟨τ - 1, ?_, by linarith⟩
    rw [hR] at hτ ⊢
    exact (show τ - 1 ≤ 0 by linarith [show τ ≤ 0 from hτ])
  have hnhd : c'.times ∈ 𝓝[R.times] t :=
    limitRowChartTimesNhd (E := E) Y Z hlim φ R C hZ c' t ht (by linarith) ⟨y'⟩
  have hs : t ∈ c'.openTimes := ⟨ht, hnhd⟩
  have hy : c'.toSpaceTime (y', ⟨t, hs.1⟩) ∈ R.flow.regularPart :=
    c'.isRegularPoint (y', ⟨t, hs.1⟩) hs.2
  refine ⟨hy, ?_⟩
  have hpos : 0 < R.flow.regularPartHeatKernel xinf (c'.toSpaceTime (y', ⟨t, hs.1⟩)) := by
    rw [_root_.Bamler.MetricFlow.regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hy htx,
      _root_.Bamler.MetricFlow.sliceSupport_eq_kernel_support R.flow _ xinf.time htx xinf.point,
      limitPairKernelFullSupport R xinf _ htx]
    exact mem_univ _
  obtain ⟨hvc, hvμ⟩ := hv
  have hwμ : Measure.comap (c'.slice ⟨t, hs.1⟩)
        (R.flow.kernel ⟨t, c'.times_subset hs.1⟩ xinf.time htx.le xinf.point) =
      (riemannianVolumeMeasure (𝓡 c'.dim) c'.Carrier (c'.metric t)).withDensity
        fun q => ENNReal.ofReal (max (v q) 0) := by
    have hfun : (fun q => ENNReal.ofReal (max (v q) 0)) = fun q => ENNReal.ofReal (v q) :=
      funext fun q => by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    rw [hfun]
    exact hvμ
  have heq := _root_.Bamler.MetricFlow.eq_regularPartHeatKernel_of_comap_eq_withDensity hI hIl
    c' xinf hs htx (hvc.max continuous_const) (fun q => le_max_right _ _) hwμ y'
  rw [← heq] at hpos ⊢
  rcases lt_or_ge 0 (v y') with h0 | h0
  · exact max_eq_left h0.le
  · rw [max_eq_right h0] at hpos
    exact absurd hpos (lt_irrefl 0)

/-! ## (D2) Transfer to the subsequence -/

/-- **Convergence along `κ` passes to `κ ∘ κ'`.** -/
theorem centredLimitPointsConverge_comp [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {s : ℕ → ℝ} {q : ∀ n, (Z (φ (κ n))).M}
    {p : R.flow.SpaceTime} (h : CentredLimitPointsConverge C κ s q p) {κ' : ℕ → ℕ}
    (hκ' : StrictMono κ') :
    CentredLimitPointsConverge C (κ ∘ κ') (fun n => s (κ' n)) (fun n => q (κ' n)) p := by
  obtain ⟨xs, hxs, hc⟩ := h
  exact ⟨fun n => xs (κ' n), fun n => hxs (κ' n),
    pointConvergesWithin_reindex_comp (P := limitRowFamily Z φ R) (C := C) hκ' hc⟩

/-- **Convergence along `ψ` within `C` is convergence of row points of `φ ∘ ψ`** within
`thm1528SubseqCorrespondence Z φ R C ψ`. -/
theorem centredLimitPointsConverge_toSubseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {ψ : ℕ → ℕ} {s : ℕ → ℝ} {q : ∀ n, (Z (φ (ψ n))).M}
    {p : R.flow.SpaceTime} (h : CentredLimitPointsConverge C ψ s q p) :
    ∃ xs : ∀ n, (Z ((φ ∘ ψ) n)).slabPair.flow.SpaceTime,
      (∀ n, ((xs n).time : ℝ) = s n ∧ Subtype.val (xs n).point = q n) ∧
      LimitRowPointConverges (thm1528SubseqCorrespondence Z φ R C ψ) p xs := by
  obtain ⟨xs, hxs, hc⟩ := h
  refine ⟨xs, hxs, ?_⟩
  refine pointConvergesWithin_heq_transport (thm1528_subseq_domains_eq Z φ ψ)
    (thm1528_subseq_family_heq Z φ ψ R) (thm1528SubseqCorrespondence_heq Z φ R C ψ)
    (X₂ := extend (P := fun o => limitRowFamily Z φ R (o.map ψ)) p xs) ?_ hc
  refine Function.hfunext rfl fun o o' ho => ?_
  obtain rfl := eq_of_heq ho
  cases o <;> rfl

/-! ## (D3) Theorem 9.31(c), (e) for moving base points -/

variable (E) in
/-- **Child (D3): Theorem 9.31(c), (e) at converging row points, moving base times.** For an
`𝔽`-limit of limit rows, row points `aₖ → z` and `bₖ → x` within `C`, with `x ∈ ℛ`,
`𝔱x < 𝔱z < 0` and `𝔱bₖ = 𝔱x` eventually, the row kernels `K(aₖ, T + 𝔱aₖ; bₖ, T + 𝔱bₖ)`
converge to `K(z; x)`. -/
def RepointedMovingKernelTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z x : R.flow.SpaceTime), x ∈ R.flow.regularPart → (x.time : ℝ) < z.time →
        (z.time : ℝ) < 0 →
      ∀ (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime), LimitRowPointConverges C z a →
        LimitRowPointConverges C x b → (∀ᶠ k in atTop, ((b k).time : ℝ) = x.time) →
        Tendsto (fun k => (Z (φ k)).K (a k).point.val ((Z (φ k)).T + (a k).time)
            (b k).point.val ((Z (φ k)).T + (b k).time))
          atTop (𝓝 (R.flow.regularPartHeatKernel z x))

/-- **(D3), proved** (the proof of `kernel_tendsto_of_limitRowPointConverges`, with the base
times only eventually in `(𝔱x, 0)`). -/
theorem repointedMovingKernelTendsto : RepointedMovingKernelTendstoStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z x hx hxz hz0 a b ha hb hbt
  have hR : R.times = Iic 0 := hZ.2.1
  have hat : ∀ᶠ k in atTop, ((a k).time : ℝ) ∈ Ioo (x.time : ℝ) 0 :=
    ha.tendsto_time.eventually (Ioo_mem_nhds hxz hz0)
  set w : ℝ := (x.time : ℝ) - 1 with hwdef
  have hw0 : w < 0 := by linarith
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
      rw [hN₂ (k + M) (by omega)]
      exact ⟨by linarith, by linarith⟩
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
  -- `x ∈ ℛ ⊆ ℛ*` of the window (the only use of `ℛ ⊆ ℛ*`)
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
    have hbk : ((b (k + M)).time : ℝ) = x.time := hN₂ _ (by omega)
    have hts : ((b (k + M)).time : ℝ) < (a (k + M)).time := by rw [hbk]; exact hak.1
    exact limitRowStageKernel Y Z φ R M w k (hlt k) _ _ (WA (some k)).time.2 (WB (some k)).time.2
      (WA (some k)).point (WB (some k)).point hts
  have hT2 : Tendsto (fun k => (Z (φ (k + M))).K (a (k + M)).point.val
      ((Z (φ (k + M))).T + (a (k + M)).time) (b (k + M)).point.val
      ((Z (φ (k + M))).T + (b (k + M)).time)) atTop (𝓝 (R.flow.regularPartHeatKernel z x)) := by
    rw [← hlimeq]
    exact hT.congr hseq
  exact (tendsto_add_atTop_iff_nat M).1 hT2

/-! ## Closure -/

/-- **`RepointedKernelDensityPointLimitStatement` over (D3) and (D1, D4).** Both sequences are
moved to the subsequence `ψ = κ ∘ κ'` (D2), where (D3) applies to the slab limit
`isLimitRowSlabLimit_subseq`; the limit is `K(x∞; c'(y', t)) = v(y')` by (D1, D4). -/
theorem repointedKernelDensityPointLimit_of_children
    (hD3 : RepointedMovingKernelTendstoStatement.{u} E)
    (hD4 : RepointedChartKernelIdentificationStatement.{u} E) :
    RepointedKernelDensityPointLimitStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s q xinf hq hx0 c' t ht hle htx v hv κ' hκ' x y' hx
  have hψ : StrictMono (κ ∘ κ') := hκ.comp hκ'
  obtain ⟨hreg, hid⟩ := hD4 Y Z hlim φ R C hZ xinf hx0 c' t ht hle htx v hv y'
  obtain ⟨as, has, hac⟩ := centredLimitPointsConverge_toSubseq
    (centredLimitPointsConverge_comp hq hκ')
  obtain ⟨bs, hbs, hbc⟩ := centredLimitPointsConverge_toSubseq hx
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  have key := hD3 Y Z hlim (φ ∘ (κ ∘ κ')) R _ hZ' xinf (c'.toSpaceTime (y', ⟨t, ht⟩)) hreg
    htx hx0 as bs hac hbc (Eventually.of_forall fun n => (hbs n).1)
  rw [hid] at key
  refine key.congr fun n => ?_
  rw [(has n).1, (has n).2, (hbs n).1, (hbs n).2]
  rfl

/-- **`RepointedKernelDensityPointLimitStatement`, proved.** -/
theorem repointedKernelDensityPointLimit : RepointedKernelDensityPointLimitStatement.{u} E :=
  repointedKernelDensityPointLimit_of_children repointedMovingKernelTendsto
    repointedChartKernelIdentification

end RicciFlow.Bamler.Structure
