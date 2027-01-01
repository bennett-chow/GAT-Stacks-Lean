/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowApproximationProof
import RicciFlow.Bamler.Structure.Thm1560RowSlabGaussianProof
import RicciFlow.Bamler.Structure.Thm1560RegularBeforePoleProof
import RicciFlow.Bamler.Structure.LimitRowGlueKernelLocalUniform
import RicciFlow.Bamler.Structure.BadRowSlabSettingTransfer
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart

/-! # Row approximation of the limit kernel on `ℛ` (`Thm1560RegularKernelApproxStatement`)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(b), (c), (e)) on `ℛ`, as used in Bamler III, arXiv:2009.03243v2, proof of
`Lem_limit_HK_bound` (l.4650–4660).

* `kernel_tendsto_of_pointConvergesWithin`: in the setting of Section 9.4, for `xₙ → x` and
  `yₙ → y` within the correspondence with `y ∈ ℛ*` and `t(y) < t(x)`,
  `Kₙ(xₙ; yₙ) → K^∞(x; y)` along the whole sequence. By contradiction a subsequence `σ` stays
  outside a neighbourhood of the limit; the atlas of Theorem 9.21 along `σ ∘ ns`
  (`thm921_atlas_of_setting`) has a member through `y`; there `yₙ = ψₙ(qₙ)` with `qₙ → q`
  (field (c), `convergesIff_self`) and `Kₙ(xₙ; ψₙ(·))` converges locally uniformly to the
  continuous `K^∞(x; ·)` (field (f), `ConvergenceChart.heatKernel_tendsto`).
* `exists_limitRowPointConverges`: row points `aₖ → z` within the slab correspondence, eventually
  at the time of `z` (`exists_pointConvergesWithin_of_full_times`).
* `kernel_tendsto_of_limitRowPointConverges`: the slab form, on the window `(𝔱x - 1, 0)` of a far
  tail (`IsLimitRowSlabLimit.exists_setting_restrict`); the limit kernel is unchanged by the
  window restriction (`regularPartHeatKernel_restrict_eq`), the window stage kernel is the row
  kernel (`LimitRowStageKernelStatement`), and so is the slab kernel
  (`LimitRow.slab_regularPartHeatKernel_eq`); `x` lies in `ℛ*` of the window by `ℛ ⊆ ℛ*`
  (child `LimitRowRegularStarStatement`).
* `thm1560RegularKernelApprox_of_children`: the frozen statement over these two existing nodes.
  `ℛ` has no point at the pole time (`thm1560RegularBeforePole`), so `𝔱x < 𝔱z < 0`.
* `LimitRow.window_regularPartHeatKernel_eq`, `limitRowStageKernel`: the stage kernel child is
  proved, as `LimitRow.slab_regularPartHeatKernel_eq` on the window `(shiftStart, 0) ∩ (a, 0)`.
* `thm1560RegularKernelApprox_of_regularStar`: the frozen statement over `ℛ ⊆ ℛ*` alone
  (`LimitRowRegularStarStatement`), and `thm1560RegularKernelApprox_of_nashTransfer` over its
  remaining child `LimitRowWindowNashTransferStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Kernel convergence at converging sequences, `y ∈ ℛ*`** (Bamler II, Theorem 9.21(b),(e)).
In the setting of Section 9.4, if `xₙ → x` and `yₙ → y` within the correspondence, with
`y ∈ ℛ*` and `t(y) < t(x)`, then `Kₙ(xₙ; yₙ) → K^∞(x; y)` along the whole sequence. -/
theorem kernel_tendsto_of_pointConvergesWithin {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {x y : (P none).flow.SpaceTime}
    (hy : y ∈ smoothSet C J hI hIn hcompat) (hyx : (y.time : ℝ) < x.time)
    (xs ys : ∀ n, (P (some n)).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (extend x xs o).time)
      (fun o => (extend x xs o).point) J)
    (hys : C.PointConvergesWithin (fun o => (extend y ys o).time)
      (fun o => (extend y ys o).point) J) :
    Tendsto (fun n => (P (some n)).flow.regularPartHeatKernel (xs n) (ys n)) atTop
      (𝓝 ((P none).flow.regularPartHeatKernel x y)) := by
  by_contra hcon
  obtain ⟨U, hU, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.1 hcon
  obtain ⟨σ, hσ, hσU⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ns, hns, ι, _, K, hcov, -⟩ := thm921_atlas_of_setting hS hI hIn hcompat σ hσ
  have hymem : y ∈ ⋃ α, range (K α).lim.toSpaceTime := by
    rw [hcov]
    exact ⟨hy, x.time, (P none).subset x.time.2, hyx⟩
  obtain ⟨β, q, hq⟩ := mem_iUnion.1 hymem
  have hκ : StrictMono (σ ∘ ns) := hσ.comp hns
  have hSκ := hS.comp_strictMono hκ
  have hxκ : (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x (fun j => xs ((σ ∘ ns) j)) o).time)
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x (fun j => xs ((σ ∘ ns) j)) o).point)
      J := by
    have h := hx.comp_strictMono hκ
    have hX : (fun o : Option ℕ => extend x xs (o.map (σ ∘ ns))) =
        extend (P := fun o => P (o.map (σ ∘ ns))) x (fun j => xs ((σ ∘ ns) j)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr hX J).mp h
  have hyκ : (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) y (fun j => ys ((σ ∘ ns) j)) o).time)
      (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) y (fun j => ys ((σ ∘ ns) j)) o).point)
      J := by
    have h := hys.comp_strictMono hκ
    have hY : (fun o : Option ℕ => extend y ys (o.map (σ ∘ ns))) =
        extend (P := fun o => P (o.map (σ ∘ ns))) y (fun j => ys ((σ ∘ ns) j)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr hY J).mp h
  rw [← hq] at hyκ hyx
  obtain ⟨qs, hqs, hqt⟩ := ((K β).convergesIff_self q.1 q.2 (fun j => ys ((σ ∘ ns) j))).mp hyκ
  have hK := ((K β).heatKernel_tendsto hSκ x (fun j => xs ((σ ∘ ns) j)) J hxκ).1
  set S : Set (ℝ × (K β).lim.Carrier) :=
    {z | z.1 ∈ interior (K β).lim.times ∧ z.1 < (x.time : ℝ)} with hSdef
  have hSo : IsOpen S :=
    (isOpen_interior.preimage continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hq0 : ((q.2 : ℝ), q.1) ∈ S :=
    ⟨(K β).mem_interior_times hSκ q.1 q.2.2 x.time.2 hyx, hyx⟩
  have hIl : ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t := by
    rw [(P none).subset.antisymm (hS.fullyDefined none)]
    exact hS.leftOpen none
  have hcont : ContinuousOn
      (SmoothConvergence.pullFun (K β).lim id ((P none).flow.regularPartHeatKernel x)) S := by
    have h := (contMDiffOn_regularPartHeatKernel (hS.ordConnected_times none) hIl (K β).lim
      x).continuousOn
    refine h.mono fun z hz => ⟨⟨(K β).lim.mem_openTimes_of_mem_nhds
      (mem_interior_iff_mem_nhds.1 hz.1), hz.2⟩, trivial⟩
  have hqc : Tendsto (fun j => ((qs j).2, (qs j).1)) atTop (𝓝 ((q.2 : ℝ), q.1)) :=
    ((continuous_snd.prodMk continuous_fst).tendsto _).comp hqt
  have hg : Tendsto (fun j => ((qs j).2, (qs j).1)) atTop (𝓝[S] ((q.2 : ℝ), q.1)) :=
    tendsto_nhdsWithin_iff.2 ⟨hqc, hqc.eventually (hSo.mem_nhds hq0)⟩
  have hT := hK.tendsto_comp (hcont.continuousWithinAt hq0) hq0 hg
  have hT' : Tendsto (fun j => (P (some ((σ ∘ ns) j))).flow.regularPartHeatKernel (xs ((σ ∘ ns) j))
      (ys ((σ ∘ ns) j))) atTop (𝓝 ((P none).flow.regularPartHeatKernel x
        ((K β).lim.toSpaceTime q))) := by
    refine (hT.mono_right (le_of_eq (congrArg 𝓝 ?_))).congr' ?_
    · exact dite_eq_left q.2.2
    · filter_upwards [hqs] with j hj
      obtain ⟨hj1, -, hj3⟩ := hj
      simp only [SmoothConvergence.pullFun, dite_eq_left hj1]
      exact congrArg (fun w => (P (some ((σ ∘ ns) j))).flow.regularPartHeatKernel
        (xs ((σ ∘ ns) j)) w) hj3
  rw [← hq] at hU
  obtain ⟨j, hj⟩ := (hT'.eventually hU).exists
  exact hσU (ns j) hj

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Converging row points exist** (Bamler II, existence of converging sequences): for every
point `z` of the limit there are row points `aₖ → z` within the correspondence, eventually at
the time of `z`. -/
theorem exists_limitRowPointConverges [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (z : R.flow.SpaceTime) :
    ∃ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
      LimitRowPointConverges C z a ∧ ∀ᶠ k in atTop, ((a k).time : ℝ) = z.time := by
  have hH : ∀ o, (limitRowFamily Z φ R o).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    intro o
    cases o with
    | none => exact (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
    | some k =>
      exact ((Z (φ k)).slabPair_compactnessBounds (b := fun _ => 1) subset_rfl zero_le_one
        (fun _ _ => le_rfl)).concentrated
  obtain ⟨X, hX0, hconv, hT⟩ := hZ.2.2.2.2.2.2.2.exists_pointConvergesWithin_of_full_times
    ordConnected_Iic (fun n => (Z (φ n)).slabPair_isFullyDefinedOn)
    (fun n => ⟨0, (Z (φ n)).slabPair_isFullyDefinedOn ⟨(Z (φ n)).shiftStart_lt.le, le_rfl⟩⟩)
    hH z
  refine ⟨fun k => X (some k), ?_, hT⟩
  have hXe : X = limitRowFamilyPoint z (fun k => X (some k)) := by
    funext o
    cases o with
    | none => exact hX0
    | some k => rfl
  exact (pointConvergesWithin_congr hXe ∅).mp hconv

/-- **Kernel convergence at converging row points.** Over `ℛ ⊆ ℛ*` and the stage kernel
identity: for `aₖ → z` and `bₖ → x` within the correspondence, eventually at the times of `z`
and `x`, with `x ∈ ℛ` and `𝔱x < 𝔱z < 0`, `Kₖ(aₖ; bₖ) → K(z; x)`. The tail `k + M` lives on
the window `(𝔱x - 1, 0)`, where `kernel_tendsto_of_pointConvergesWithin` applies. -/
theorem kernel_tendsto_of_limitRowPointConverges [NeZero (Module.finrank ℝ E)]
    (hstar : LimitRowRegularStarStatement.{u} E) (hstage : LimitRowStageKernelStatement.{u} E)
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {z x : R.flow.SpaceTime}
    (hx : x ∈ R.flow.regularPart) (hxz : (x.time : ℝ) < z.time) (hz0 : (z.time : ℝ) < 0)
    (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (ha : LimitRowPointConverges C z a)
    (hb : LimitRowPointConverges C x b) (hat : ∀ᶠ k in atTop, ((a k).time : ℝ) = z.time)
    (hbt : ∀ᶠ k in atTop, ((b k).time : ℝ) = x.time) :
    Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
      (𝓝 (R.flow.regularPartHeatKernel z x)) := by
  have hR : R.times = Iic 0 := hZ.2.1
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
      rw [hN₁ (k + M) (by omega)]
      exact ⟨by linarith, hz0⟩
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
  have hy : WB none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M w) (∅ ∩ Ioo w 0)
      hI hIn hcompat :=
    hstar Y Z hlim φ R C hZ w M hS hI hIn hcompat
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
  -- the stage kernels
  have hseq : ∀ k, (limitRowWindow Z φ R M w (some k)).flow.regularPartHeatKernel (WA (some k))
      (WB (some k)) = (Z (φ (k + M))).slabPair.flow.regularPartHeatKernel (a (k + M))
        (b (k + M)) := by
    intro k
    have hak : ((a (k + M)).time : ℝ) = z.time := hN₁ _ (by omega)
    have hbk : ((b (k + M)).time : ℝ) = x.time := hN₂ _ (by omega)
    have hts : ((b (k + M)).time : ℝ) < (a (k + M)).time := by rw [hak, hbk]; exact hxz
    have hss : (Z (φ (k + M))).shiftStart < (b (k + M)).time := by
      have := hlt k
      rw [hbk]
      linarith
    exact (hstage Y Z φ R M w k (hlt k) _ _ (WA (some k)).time.2 (WB (some k)).time.2
      (WA (some k)).point (WB (some k)).point hts).trans
      (LimitRow.slab_regularPartHeatKernel_eq (Z (φ (k + M))) (a (k + M)) (b (k + M))
        hss hts).symm
  have hT2 : Tendsto (fun k => (Z (φ (k + M))).slabPair.flow.regularPartHeatKernel (a (k + M))
      (b (k + M))) atTop (𝓝 (R.flow.regularPartHeatKernel z x)) := by
    rw [← hlimeq]
    exact hT.congr hseq
  exact (tendsto_add_atTop_iff_nat M).1 hT2

/-- **`Thm1560RegularKernelApproxStatement`** (Bamler II, Theorem 9.31 on `ℛ`, with the kernel
convergence of Theorem 9.12(f)), over `ℛ ⊆ ℛ*` (`LimitRowRegularStarStatement`) and the stage
kernel identity on the windows (`LimitRowStageKernelStatement`). The row points `aₖ → z` are
chosen once; for `x`, converging row points `b'ₖ → x` are replaced by `aₖ` at the finitely many
`k` with `𝔱b'ₖ > 𝔱aₖ`. -/
theorem thm1560RegularKernelApprox_of_children (hstar : LimitRowRegularStarStatement.{u} E)
    (hstage : LimitRowStageKernelStatement.{u} E) :
    Thm1560RegularKernelApproxStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z
  obtain ⟨a, ha, hat⟩ := exists_limitRowPointConverges hZ (z : R.flow.SpaceTime)
  refine ⟨a, ha, fun x hxz => ?_⟩
  obtain ⟨b', hb', hbt⟩ := exists_limitRowPointConverges hZ (x : R.flow.SpaceTime)
  have hz0 := thm1560RegularBeforePole hstar Y Z hlim φ R C hZ z
  have hK := kernel_tendsto_of_limitRowPointConverges hstar hstage hlim hZ x.2 hxz hz0 a b'
    ha hb' hat hbt
  have hev : ∀ᶠ k in atTop, (b' k).time ≤ (a k).time := by
    filter_upwards [hat, hbt] with k hk1 hk2
    change ((b' k).time : ℝ) ≤ (a k).time
    rw [hk1, hk2]
    exact hxz.le
  classical
  let b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime := fun k =>
    if (b' k).time ≤ (a k).time then b' k else a k
  have hbe : ∀ᶠ k in atTop, b k = b' k := hev.mono fun k hk => ite_eq_left hk
  refine ⟨b, fun k => ?_, ?_, ?_⟩
  · by_cases h : (b' k).time ≤ (a k).time
    · simp only [b, ite_eq_left h]
      exact h
    · simp only [b, ite_eq_right h]
      exact le_rfl
  · exact Correspondence.PointConvergesWithin.congr_eventually
      (x := limitRowFamilyPoint (x : R.flow.SpaceTime) b')
      (y := limitRowFamilyPoint (x : R.flow.SpaceTime) b) hb' rfl
      (hbe.mono fun k hk => hk.symm)
  · exact hK.congr' (hbe.mono fun k hk => by simp only [hk])

/-! ## The stage kernel on a window is the row kernel -/

section StageKernel

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.SmoothKernel DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace LimitRow

variable {Y : ℝ}

private local instance (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf in
/-- **The heat kernel on the regular part of a window of the slab pair is the row kernel.** On
`J' = (shiftStart, 0) ∩ (a, 0)` the identity chart of the row (read in `ℝ^{dim E}`) is carried
to the window through the full-support identification and lifted from the open time
restriction; there `ν_{p;𝔱q}` has the row kernel as positive continuous density, so by
uniqueness of densities it is `K(p; ·)` (as `slab_regularPartHeatKernel_eq`). -/
theorem window_regularPartHeatKernel_eq [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    {a : ℝ} (ha : X.shiftStart < a)
    (p q : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime)
    (hlt : (q.time : ℝ) < p.time) :
    (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPartHeatKernel p q =
      X.K p.point.val (X.T + p.time) q.point.val (X.T + q.time) := by
  set s : ℝ := (q.time : ℝ) with hsdef
  have hqw : s ∈ Ioo a 0 := q.time.2.1.2
  let J' : Set ℝ := Ioo X.shiftStart 0 ∩ Ioo a 0
  have hsJ : s ∈ J' := ⟨⟨ha.trans hqw.1, hqw.2⟩, hqw⟩
  have hJ'o : IsOpen J' := isOpen_Ioo.inter isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo.inter ordConnected_Ioo
  have hJ's : J' ⊆ Icc X.shiftStart 0 := fun r hr => Ioo_subset_Icc_self hr.1
  have hJ'W : J' ⊆ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0 :=
    fun r hr => ⟨⟨hJ's hr, hr.2⟩, hJ's hr⟩
  have hJ'l : ∀ r ∈ J', ∃ s ∈ J', s < r := by
    intro r hr
    have h1 : max X.shiftStart a < r := max_lt hr.1.1 hr.2.1
    have h2 := le_max_left X.shiftStart a
    have h3 := le_max_right X.shiftStart a
    refine ⟨(max X.shiftStart a + r) / 2, ⟨⟨by linarith, by linarith [hr.1.2]⟩,
      ⟨by linarith, by linarith [hr.1.2]⟩⟩, by linarith⟩
  have hflowE := X.shift_isRicciFlowOn.mono hJ's
  have hKE := X.shift_isEvolvingHeatKernelOn.mono hJ's
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun t => modelChangedMetric (X.shiftMetric t)) J' :=
    (isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn).mono hJ's
  have hKR : IsEvolvingHeatKernelOn (fun t => modelChangedMetric (X.shiftMetric t))
      J' (X.shiftKernel : KernelFunction (ModelChanged E X.M)) :=
    (isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
      X.shift_isRicciFlowOn.metric_local_extension).mono hJ's
  have hfull : ∀ r : J', (X.slabConjugate.probability ⟨r, hJ's r.2⟩ :
      Measure (X.slabFlow.Slice ⟨r, hJ's r.2⟩)).support = univ := fun r =>
    X.thm1528Pole_slabConjugate_support_eq_univ ⟨r, r.2.1⟩
  let c : (X.slabFlow.restrict hJ's).RegularChart :=
    (regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry
      (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR)
  let iso := ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate hJ's hfull
  let c' : (X.slabPair.flow.restrict hJ's).RegularChart := c.mapFlowIsometry iso.symm
  let W := (X.slabPair.restrict
    (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
  let iso3 : FlowIsometry (X.slabPair.flow.restrict hJ's) (W.restrict hJ'W) :=
    FlowIsometry.refl _
  have hopen : IsOpen (Subtype.val ⁻¹' J' :
      Set ↥((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply _root_.Bamler.MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : W.RegularChart :=
    (c'.mapFlowIsometry iso3).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hsc : s ∈ c.times := hsJ
  have hWc : ((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0).OrdConnected :=
    (ordConnected_Icc.inter ordConnected_Ioo).inter ordConnected_Icc
  have hcn : ψ.times ∈ 𝓝[(Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0] s :=
    mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds hsJ)
  have hsψ : s ∈ ψ.openTimes := ⟨hsc, hcn⟩
  have hacc : IsLeftAccumulationTime ((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0) s := by
    obtain ⟨r, hr, hrs⟩ := hJ'l s hsJ
    exact _root_.Bamler.MetricFlow.isLeftAccumulationTime_of_ordConnected hWc q.time
      ⟨⟨r, hJ'W hr⟩, hrs⟩
  have hKxy := X.shift_isEvolvingHeatKernelOn _ _ hlt
    (ordConnected_Icc.out q.time.2.1.1 p.time.2.1.1)
  have hcont : Continuous fun y : X.M => X.shiftKernel p.point.val p.time y s :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hlt le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ y : X.M, 0 < X.shiftKernel p.point.val p.time y s := fun y =>
    hKxy.positive _ _ le_rfl hlt le_rfl p.point.val y
  have hvol := sliceVolume_modelChanged X.shiftMetric s
  let pt : Icc X.shiftStart 0 := ⟨p.time, p.time.2.1.1⟩
  have hdens : Measure.comap (c.slice ⟨s, hsc⟩)
      (X.slabFlow.kernel ⟨s, hJ's hsJ⟩ pt hlt.le p.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
        fun y => ENNReal.ofReal (X.shiftKernel p.point.val p.time y s) := by
    refine (Measure.comap_id _).trans ?_
    refine (metricFlowOfRicciFlowOn_kernel ordConnected_Icc X.shift_isRicciFlowOn
      X.shift_isEvolvingHeatKernelOn
      (show (⟨s, hJ's hsJ⟩ : Icc X.shiftStart 0) ≤ pt from hlt.le) p.point.val).trans ?_
    refine (ite_eq_right_iff.2 fun h => absurd h hlt.ne).trans ?_
    exact congrArg (fun m => m.withDensity
      fun y => ENNReal.ofReal (X.shiftKernel p.point.val p.time y s)) hvol.symm
  have hwμ : Measure.comap (ψ.slice ⟨s, hsψ.1⟩)
      (W.kernel ⟨s, ψ.times_subset hsψ.1⟩ p.time hlt.le p.point) =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric s)).withDensity
        fun y => ENNReal.ofReal (X.shiftKernel p.point.val p.time y s) := by
    let e := (iso.symm.slice ⟨s, hsc⟩).toHomeomorph.toMeasurableEquiv
    have hmapk := X.slabConjugate.restrictSupport_map_kernel ⟨s, hJ's hsJ⟩ pt hlt.le
      p.point
    have hcomp := Measure.comap_comap
      (fun A hA => (c.measurableEmbedding_slice_of_sigmaCompact hsc).measurableSet_image.mpr hA)
      e.injective (fun A hA => e.measurableSet_image.mpr hA)
      (X.slabPair.flow.kernel ⟨s, hJ's hsJ⟩ pt hlt.le p.point)
    refine hcomp.symm.trans ?_
    refine (congrArg (Measure.comap (c.slice ⟨s, hsc⟩))
      (MeasurableEquiv.map_symm e).symm).trans ?_
    exact (congrArg (Measure.comap (c.slice ⟨s, hsc⟩)) hmapk).trans hdens
  have key := eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation
    hWc ψ p hsψ hlt hacc hcont (fun y => (hpos y).le) hwμ q.point.val
  calc W.regularPartHeatKernel p q
      = X.shiftKernel p.point.val p.time q.point.val s := key.symm
    _ = _ := X.shiftKernel_apply _ _ _ _

end LimitRow

/-- **`LimitRowStageKernelStatement E`**: the stage kernel on a window of a far tail is the row
kernel (`LimitRow.window_regularPartHeatKernel_eq`). -/
theorem limitRowStageKernel : LimitRowStageKernelStatement.{u} E := by
  intro _ Y Z φ R M a k ha s t hs ht x y hts
  exact (Z (φ (k + M))).window_regularPartHeatKernel_eq ha ⟨⟨s, hs⟩, x⟩ ⟨⟨t, ht⟩, y⟩ hts

end StageKernel

/-- **`Thm1560RegularKernelApproxStatement` over `ℛ ⊆ ℛ*` alone**: the stage kernel child is
proved (`limitRowStageKernel`). -/
theorem thm1560RegularKernelApprox_of_regularStar (hstar : LimitRowRegularStarStatement.{u} E) :
    Thm1560RegularKernelApproxStatement.{u} E :=
  thm1560RegularKernelApprox_of_children hstar limitRowStageKernel

/-- **`Thm1560RegularKernelApproxStatement` over the Nash-entropy transfer** on the windows
(`Thm_NN_in_limit` (a), (c)), the remaining child of `ℛ ⊆ ℛ*`
(`limitRowRegularStar_of_children` with the proved row chart `limitRowWindowRowChart`). -/
theorem thm1560RegularKernelApprox_of_nashTransfer
    (hnash : LimitRowWindowNashTransferStatement.{u} E) :
    Thm1560RegularKernelApproxStatement.{u} E :=
  thm1560RegularKernelApprox_of_regularStar
    (limitRowRegularStar_of_children hnash limitRowWindowRowChart)

end RicciFlow.Bamler.Structure
