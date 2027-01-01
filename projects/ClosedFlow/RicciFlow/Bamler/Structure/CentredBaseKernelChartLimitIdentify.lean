/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.MetricFlow.PointConvergesWithinHistory
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
import RicciFlow.Bamler.MetricFlow.ParabolicBall
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient

/-! # Identification of limits within `C` of row points at one time

Bamler II, arXiv:2008.09298v2, Definition 6.10 (convergence of points within a correspondence)
and Theorem 9.31(c) (`Thm_smooth_convergence`); Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines 7123–7125.

Generic statements for any `𝔽`-limit `(φ, R, C)` of limit rows (`IsLimitRowSlabLimit`), in the
`CentredLimitPointsConverge` form (row points `x n` at the constant relative time `s`):

* `limitKernelWasserstein_le_of_pointConvergesWithin` (any correspondence with complete separable
  ambient slices): if `x_n → w` and `x'_n → w'` within `C`, at the same times, and the row
  kernels of `x_n, x'_n` are eventually `W₁`-within `d` at all earlier times, then the limit
  kernels of `w, w'` are `W₁`-within `d` at all earlier times.
* `centredLimitPointsConverge_kernel_le`: if `x_n → p`, `x'_n → p'` and eventually
  `d_{g(T + s)}(x_n, x'_n) ≤ d`, then `t(p') = t(p)` and `d_{W₁}(ν_{p;τ}, ν_{p';τ}) ≤ d` for all
  `τ < t(p)` (the row kernels contract distances, `wassersteinOnePrimal_kernel_le_edist`).
* `centredLimitPointsConverge_chart_unique`: **uniqueness**, a limit within `C` at a point of a
  regular chart is the only limit (same past history, and a chart point is inseparable only
  from itself).
* `centredLimitPointsConverge_chart_capture`: **continuity into a chart**, there is `r > 0` such
  that row points eventually `r`-close to row points converging to `c(y, s)` converge (if at
  all) to a point `c(y', s)` of the same chart (parabolic balls are a neighbourhood basis).
* `centredLimitPointsConverge_of_forall_subseq`: the subsequence principle in the
  `CentredLimitPointsConverge` form.

The `W₁` route needs no glued maps, no `ℛ*`, no `hBoot`, Box210 nullity, `Thm214Nash`,
`NoncollapsedRFLimit*` consumer, all-`φ` or all-`Δ` input, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

/-! ## A `W₁` bound between two within-limits -/

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **Limit kernels inherit a `W₁` bound of the row kernels.** If `xs n → ⟨tw, pw⟩` and
`xs' n → ⟨tw, pw'⟩` within `C` (complete separable ambient slices, order-connected limit
times) and eventually the row kernels of `xs n` and `xs' n` are `W₁`-within `d` at every
earlier time, then so are the limit kernels of `pw` and `pw'`. -/
theorem limitKernelWasserstein_le_of_pointConvergesWithin
    (hcomp : ∀ t, CompleteSpace (C.Space t))
    (hsep : ∀ t, TopologicalSpace.SeparableSpace (C.Space t))
    (hord : (P none).times.OrdConnected) (hA : (P none).times ⊆ A) {J : Set ℝ}
    (tw : (P none).times) (pw pw' : (P none).flow.Slice tw)
    {xs xs' : ∀ n, (P (some n)).flow.SpaceTime}
    (h : C.PointConvergesWithin (fun o => (extend ⟨tw, pw⟩ xs o).time)
      (fun o => (extend ⟨tw, pw⟩ xs o).point) J)
    (h' : C.PointConvergesWithin (fun o => (extend ⟨tw, pw'⟩ xs' o).time)
      (fun o => (extend ⟨tw, pw'⟩ xs' o).point) J) {d : ℝ≥0∞}
    (hd : ∀ᶠ n in atTop, ∀ (r : (P (some n)).times) (h₁ : r ≤ (xs n).time)
      (h₂ : r ≤ (xs' n).time),
      wassersteinOnePrimal ((P (some n)).flow.kernelProbability r (xs n).time h₁ (xs n).point)
        ((P (some n)).flow.kernelProbability r (xs' n).time h₂ (xs' n).point) ≤ d)
    (s : (P none).times) (hs : s < tw) :
    wassersteinOnePrimal ((P none).flow.kernelProbability s tw hs.le pw)
      ((P none).flow.kernelProbability s tw hs.le pw') ≤ d := by
  rw [Correspondence.pointConvergesWithin_iff] at h h'
  have hst : (s : ℝ) < tw := hs
  set b : ℝ := ((s : ℝ) + tw) / 2 with hb
  have hsb : (s : ℝ) < b := by rw [hb]; linarith
  have hbt : b < tw := by rw [hb]; linarith
  have hIcc : Icc (s : ℝ) b ⊆ (P none).times ∩ Iio (tw : ℝ) := fun r hr =>
    ⟨hord.out s.2 tw.2 ⟨hr.1, hr.2.trans hbt.le⟩, hr.2.trans_lt hbt⟩
  obtain ⟨-, -, E, -, hev, hEv, hbd⟩ := h.2 s b hIcc
  obtain ⟨-, -, E', -, hev', hEv', hbd'⟩ := h'.2 s b hIcc
  have hD : Tendsto (fun n => volume (E n ∪ E' n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => volume (E n) + volume (E' n)) atTop (𝓝 0) := by
      simpa using hEv.add hEv'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) fun n => measure_union_le _ _
  have hvol : volume (Icc (s : ℝ) b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hsb)).ne'
  obtain ⟨r, hr, hfr⟩ := exists_mem_frequently_notMem_of_tendsto_volume hD hvol
  have hrS : r ∈ (P none).times ∩ Iio (tw : ℝ) := hIcc hr
  have hrA : r ∈ (P none).times ∩ Iio (tw : ℝ) ∩ (A ∩ Icc (s : ℝ) b) :=
    ⟨hrS, hA hrS.1, hr⟩
  have hrlt : r < (tw : ℝ) := hrS.2
  -- the bound at `r`
  have hkr : wassersteinOnePrimal ((P none).flow.kernelProbability ⟨r, hrS.1⟩ tw hrlt.le pw)
      ((P none).flow.kernelProbability ⟨r, hrS.1⟩ tw hrlt.le pw') ≤ d := by
    obtain ⟨n₀, ⟨hrE₀, -⟩, ⟨-, -, hS₀⟩, -⟩ :=
      ((hfr.mono fun n hn => not_or.1 hn).and_eventually (hev.and hev')).exists
    have hc₀ := hS₀ ⟨hrA, hrE₀⟩
    set C' := C.restrictTime (inter_subset_left : A ∩ Icc (s : ℝ) b ⊆ A)
    have hrC : r ∈ C'.times none := hc₀.2
    have : CompleteSpace (C'.Space ⟨r, C'.subset_ambient none hrC⟩) := hcomp _
    have : TopologicalSpace.SeparableSpace (C'.Space ⟨r, C'.subset_ambient none hrC⟩) :=
      hsep _
    have hiso := C'.isometry_embedding none ⟨r, hrC⟩
    rw [← wassersteinOnePrimal_map_eq_of_complete_source _ _ hiso]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne')
    obtain ⟨n, ⟨hrE, hrE'⟩, ⟨-, hS1, hS2⟩, ⟨-, hS1', -⟩, hb1, hb2, hdn⟩ :=
      ((hfr.mono fun n hn => not_or.1 hn).and_eventually
        (hev.and (hev'.and ((hbd _ hε2).and ((hbd' _ hε2).and hd))))).exists
    have hc := hS2 ⟨hrA, hrE⟩
    have hrn : r ∈ (P (some n)).times ∩ Iio ((xs n).time : ℝ) :=
      (hS1.symm.subset ⟨hrA, hrE⟩).1.1
    have hrn' : r ∈ (P (some n)).times ∩ Iio ((xs' n).time : ℝ) :=
      (hS1'.symm.subset ⟨hrA, hrE'⟩).1.1
    have e1 := hb1 r hrn hrS hc hrE
    have e2 := hb2 r hrn' hrS hc hrE'
    rw [wassersteinOnePrimal_comm] at e1
    have hison := C'.isometry_embedding (some n) ⟨r, hc.1⟩
    have emid : wassersteinOnePrimal
        (((P (some n)).flow.kernelProbability ⟨r, hrn.1⟩ (xs n).time hrn.2.le
          (xs n).point).map (C'.embedding (some n) ⟨r, hc.1⟩))
        (((P (some n)).flow.kernelProbability ⟨r, hrn.1⟩ (xs' n).time hrn'.2.le
          (xs' n).point).map (C'.embedding (some n) ⟨r, hc.1⟩)) ≤ d := by
      refine (wassersteinOnePrimal_map_le _ _ hison.lipschitzWith).trans ?_
      rw [ENNReal.coe_one, one_mul]
      exact hdn ⟨r, hrn.1⟩ hrn.2.le hrn'.2.le
    refine (wassersteinOnePrimal_triangle _ (((P (some n)).flow.kernelProbability ⟨r, hrn.1⟩
      (xs n).time hrn.2.le (xs n).point).map (C'.embedding (some n) ⟨r, hc.1⟩)) _).trans ?_
    refine (add_le_add e1 ((wassersteinOnePrimal_triangle _
      (((P (some n)).flow.kernelProbability ⟨r, hrn.1⟩ (xs' n).time hrn'.2.le
        (xs' n).point).map (C'.embedding (some n) ⟨r, hc.1⟩)) _).trans
      (add_le_add emid e2))).trans ?_
    rw [add_left_comm, ENNReal.add_halves]
  have hsr : s ≤ (⟨r, hrS.1⟩ : (P none).times) := hr.1
  exact ((P none).flow.wassersteinOnePrimal_kernel_mono s ⟨r, hrS.1⟩ tw hsr hrlt.le pw
    pw').trans hkr

end Generic

/-! ## Limit rows -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The translated row metric is the row metric at the untranslated time. -/
private theorem lid_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem lid_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + τ)) y.val z.val := by
  rw [← lid_shiftMetric_eq]
  rfl

/-- Two slab space-time points with the same time and the same underlying point are equal. -/
theorem LimitRow.slabSpaceTime_eq_of_time_val [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : LimitRow.{u} E Y}
    {w w' : Z.slabPair.flow.SpaceTime} (ht : (w.time : ℝ) = w'.time)
    (hp : Subtype.val w.point = Subtype.val w'.point) : w = w' := by
  obtain ⟨t₁, p₁⟩ := w
  obtain ⟨t₂, p₂⟩ := w'
  obtain rfl : t₁ = t₂ := Subtype.ext ht
  obtain rfl : p₁ = p₂ := Subtype.ext hp
  rfl

/-- Every time of the limit flow of a limit-row slab limit is a left-accumulation time. -/
theorem IsLimitRowSlabLimit.isLeftAccumulationTime [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (t : R.times) :
    IsLeftAccumulationTime R.times (t : ℝ) := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ a : ℝ, a ∈ R.times ↔ a ≤ 0 := fun a => Set.ext_iff.1 hR a
  have ht : (t : ℝ) ≤ 0 := (hmem t).1 t.2
  intro ε hε
  exact ⟨(t : ℝ) - ε / 2, (hmem _).2 (by linarith), by linarith, by linarith⟩

/-- **The kernel bound.** If `x_n → p` and `x'_n → p'` within `C` at the relative time `s` and
eventually `d_{g(T + s)}(x_n, x'_n) ≤ d`, then `t(p') = t(p)` and the limit kernels of `p` and
`p'` are `W₁`-within `d` at every earlier time. -/
theorem centredLimitPointsConverge_kernel_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ : ℕ → ℕ} {s : ℝ}
    {x x' : ∀ n, (Z (φ (κ n))).M} {p p' : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => s) x p)
    (hx' : CentredLimitPointsConverge C κ (fun _ => s) x' p') {d : ℝ≥0∞}
    (hd : ∀ᶠ n in atTop, riemannianEDistOf
      ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + s)) (x n) (x' n) ≤ d) :
    p'.time = p.time ∧ ∀ (τ : R.times) (h : τ < p.time) (h' : τ < p'.time),
      wassersteinOnePrimal (R.flow.kernelProbability τ p.time h.le p.point)
        (R.flow.kernelProbability τ p'.time h'.le p'.point) ≤ d := by
  obtain ⟨xs, hxs, hc⟩ := hx
  obtain ⟨xs', hxs', hc'⟩ := hx'
  obtain ⟨tw, pw⟩ := p
  obtain ⟨tw', pw'⟩ := p'
  have h1 := ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
  have h1' := ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc').1
  change Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (tw : ℝ)) at h1
  change Tendsto (fun n => ((xs' n).time : ℝ)) atTop (𝓝 (tw' : ℝ)) at h1'
  have e1 : (fun n => ((xs n).time : ℝ)) = fun _ => s := funext fun n => (hxs n).1
  have e1' : (fun n => ((xs' n).time : ℝ)) = fun _ => s := funext fun n => (hxs' n).1
  rw [e1] at h1
  rw [e1'] at h1'
  obtain rfl : tw = tw' := Subtype.ext (tendsto_nhds_unique h1 h1')
  refine ⟨rfl, fun τ h _ => ?_⟩
  have hrow : ∀ᶠ n in atTop, ∀ (r : (limitRowFamily Z φ R (some (κ n))).times)
      (h₁ : r ≤ (xs n).time) (h₂ : r ≤ (xs' n).time),
      wassersteinOnePrimal
        ((limitRowFamily Z φ R (some (κ n))).flow.kernelProbability r (xs n).time h₁
          (xs n).point)
        ((limitRowFamily Z φ R (some (κ n))).flow.kernelProbability r (xs' n).time h₂
          (xs' n).point) ≤ d := by
    filter_upwards [hd] with n hn
    obtain ⟨a₁, a₂⟩ := hxs n
    obtain ⟨b₁, b₂⟩ := hxs' n
    revert a₁ a₂ b₁ b₂
    generalize xs n = w
    generalize xs' n = w'
    obtain ⟨⟨t₁, _⟩, q₁⟩ := w
    obtain ⟨⟨t₂, _⟩, q₂⟩ := w'
    intro a₁ a₂ b₁ b₂ r k₁ _
    change t₁ = s at a₁
    change t₂ = s at b₁
    subst a₁
    subst b₁
    refine ((limitRowFamily Z φ R (some (κ n))).flow.wassersteinOnePrimal_kernel_le_edist r
      _ k₁ q₁ q₂).trans ?_
    refine (lid_slab_edist_eq (Z (φ (κ n))) _ q₁ q₂).trans_le ?_
    have a₂' : Subtype.val q₁ = x n := a₂
    have b₂' : Subtype.val q₂ = x' n := b₂
    rw [a₂', b₂']
    exact hn
  exact limitKernelWasserstein_le_of_pointConvergesWithin
    (P := fun o => limitRowFamily Z φ R (o.map κ)) (C := C.reindex (Option.map κ))
    (fun t => hZ.2.2.2.2.2.1 t) (fun t => hZ.2.2.2.2.2.2.1 t)
    (by rw [show (limitRowFamily Z φ R (none.map κ)).times = Iic 0 from hZ.2.1]
        exact ordConnected_Iic)
    R.subset tw pw pw' hc hc' hrow τ h

/-- **A chart point is determined by its time and past kernels.** -/
theorem IsLimitRowSlabLimit.eq_toSpaceTime_of_kernel_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (c : R.flow.RegularChart)
    (a : c.Carrier × c.times) {p' : R.flow.SpaceTime} (ht : (c.toSpaceTime a).time = p'.time)
    (hk : ∀ (τ : R.times) (h : τ < (c.toSpaceTime a).time) (h' : τ < p'.time),
      R.flow.kernelProbability τ (c.toSpaceTime a).time h.le (c.toSpaceTime a).point =
        R.flow.kernelProbability τ p'.time h'.le p'.point) :
    p' = c.toSpaceTime a := by
  have hins := R.flow.inseparable_of_samePastHistory _ _
    (hZ.isLeftAccumulationTime (c.toSpaceTime a).time) ⟨ht, hk⟩
  obtain ⟨q, rfl⟩ := (hins.mem_open_iff c.isOpen_range_toSpaceTime).1 ⟨a, rfl⟩
  rw [(c.isOpenEmbedding_toSpaceTime.isInducing.inseparable_iff.1 hins).eq]

/-- **Uniqueness of limits within `C` at chart points.** If `x_n → c(a)` and `x_n → p'` within
`C` at the relative time `s`, then `p' = c(a)`. -/
theorem centredLimitPointsConverge_chart_unique [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ : ℕ → ℕ} {s : ℝ}
    {x : ∀ n, (Z (φ (κ n))).M} (c : R.flow.RegularChart) (a : c.Carrier × c.times)
    {p' : R.flow.SpaceTime} (hx : CentredLimitPointsConverge C κ (fun _ => s) x (c.toSpaceTime a))
    (hx' : CentredLimitPointsConverge C κ (fun _ => s) x p') :
    p' = c.toSpaceTime a := by
  obtain ⟨ht, hk⟩ := centredLimitPointsConverge_kernel_le hZ hx hx' (d := 0)
    (Eventually.of_forall fun n => (riemannianEDistOf_self _ (x n)).le)
  exact hZ.eq_toSpaceTime_of_kernel_eq c a ht.symm fun τ h h' =>
    (wassersteinOnePrimal_eq_zero_iff _ _).1 (le_antisymm (hk τ h h') bot_le)

/-- **Continuity into a chart.** For a chart point `c(y, s)` there is `r > 0` such that, if
`x_n → c(y, s)` within `C` at the relative time `s`, `x'_n → p'`, and eventually
`d_{g(T + s)}(x_n, x'_n) ≤ r`, then `p' = c(y', s)` for some `y'` of the same chart. -/
theorem centredLimitPointsConverge_chart_capture [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (c : R.flow.RegularChart)
    (y : c.Carrier) {s : ℝ} (hs : s ∈ c.times) :
    ∃ r : ℝ, 0 < r ∧ ∀ (κ : ℕ → ℕ) (x x' : ∀ n, (Z (φ (κ n))).M) (p' : R.flow.SpaceTime),
      CentredLimitPointsConverge C κ (fun _ => s) x (c.toSpaceTime (y, ⟨s, hs⟩)) →
      CentredLimitPointsConverge C κ (fun _ => s) x' p' →
      (∀ᶠ n in atTop, riemannianEDistOf
        ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + s)) (x n) (x' n) ≤ ENNReal.ofReal r) →
      ∃ y' : c.Carrier, p' = c.toSpaceTime (y', ⟨s, hs⟩) := by
  set p := c.toSpaceTime (y, ⟨s, hs⟩) with hp
  obtain ⟨ρ, hρ, hb, hsub⟩ := (R.flow.mem_nhds_iff_exists_parabolicBall p
    (hZ.isLeftAccumulationTime p.time) (range c.toSpaceTime)).1
    (c.isOpen_range_toSpaceTime.mem_nhds ⟨_, rfl⟩)
  have hρ' : (0 : ℝ) < ρ := hρ
  refine ⟨(ρ : ℝ) / 2, by positivity, fun κ x x' p' hx hx' hd => ?_⟩
  obtain ⟨ht, hk⟩ := centredLimitPointsConverge_kernel_le hZ hx hx' hd
  have hτ : (⟨(p.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ), hb⟩ : R.times) < p.time := by
    change (p.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) < p.time
    have : (0 : ℝ) < ((ρ ^ 2 : ℝ≥0) : ℝ) := by push_cast; positivity
    linarith
  have hτ' : (⟨(p.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ), hb⟩ : R.times) < p'.time := by
    rw [ht]
    exact hτ
  have hmem : p' ∈ R.flow.parabolicBall p ρ hb := by
    refine ⟨hτ'.le, ?_, ?_⟩
    · rw [ht]
      exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    · refine (hk _ hτ hτ').trans_lt ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ').2 (half_lt_self hρ')
  obtain ⟨⟨y', τ'⟩, he⟩ := hsub hmem
  refine ⟨y', ?_⟩
  have hτs : τ' = ⟨s, hs⟩ := by
    apply Subtype.ext
    have h1 : ((c.toSpaceTime (y', τ')).time : ℝ) = τ' := rfl
    have h2 : (p.time : ℝ) = s := rfl
    rw [he, ht, h2] at h1
    exact h1.symm
  rw [← he, hτs]

/-- **The subsequence principle for `CentredLimitPointsConverge`.** If row points `x n` exist at
the relative time `s` (witnesses `xs`) and converge within `C` to `q` along a further
subsequence of every subsequence, they converge to `q`. -/
theorem centredLimitPointsConverge_of_forall_subseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {s : ℝ} {x : ∀ n, (Z (φ (κ n))).M} {q : R.flow.SpaceTime}
    (xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime)
    (hxs : ∀ n, ((xs n).time : ℝ) = s ∧ Subtype.val (xs n).point = x n)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      CentredLimitPointsConverge C (κ ∘ (σ ∘ τ)) (fun _ => s) (fun n => x (σ (τ n))) q) :
    CentredLimitPointsConverge C κ (fun _ => s) x q := by
  refine ⟨xs, hxs, pointConvergesWithin_of_forall_subseq fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, ys, hys, hc⟩ := h σ hσ
  refine ⟨τ, hτ, ?_⟩
  have hyx : ys = fun n => xs (σ (τ n)) := funext fun n =>
    LimitRow.slabSpaceTime_eq_of_time_val ((hys n).1.trans (hxs (σ (τ n))).1.symm)
      ((hys n).2.trans (hxs (σ (τ n))).2.symm)
  subst hyx
  have h1 := (pointConvergesWithin_reindex_map_map_iff (P := fun o => limitRowFamily Z φ R o)
    (C := C) (σ := κ) (κ := σ ∘ τ) q (fun n => xs (σ (τ n)))).2 hc
  exact (pointConvergesWithin_congr
    (extend_comp (P := fun o => limitRowFamily Z φ R (o.map κ)) (σ ∘ τ) q xs) ∅).2 h1

end RicciFlow.Bamler.Structure
