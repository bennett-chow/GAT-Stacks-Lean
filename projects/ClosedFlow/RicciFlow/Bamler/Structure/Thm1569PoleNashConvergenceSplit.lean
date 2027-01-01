/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SelfsimilarConstantProof
import RicciFlow.Bamler.Structure.NashEntropyConv
import RicciFlow.Bamler.Structure.NashSupportRowPrimeConsumers

/-! # The pole Nash-entropy convergence of Theorem 15.69, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_NN_pass_to_limit` (l.616–620) at the
pole `x₀ = x_∞` of the setup of Subsection 15.1 (l.4483–4487, `𝒳_0 = {x_∞}`, the limit pair is
`(𝒳, (ν_{x_∞;t}))`), i.e. `Thm_NN_in_limit` (a) (l.5251, proof l.5276–5302) at `t'_∞ = 0`.

The node is `Thm1569PoleNashConvergenceStatement` (`Thm1569SelfsimilarConstantProof.lean`).

## Route

The setting-free form of `Thm_NN_in_limit` (a) is proved
(`nashTransferEntropyConvergence'`, `NashEntropyConv.lean`) for every family satisfying the
standing assumptions `Setting` of Bamler II §9.4. The window forms
(`LimitRowWindowEntropyConvergenceStatement`) use the windows `Ioo a 0`, which do not contain the
pole time. Here the core is applied on the **closed-top window** `Ioc a 0`
(`limitRowTopWindow`), whose rows are restriction-branch rows
(`limitRowTopWindowNashSupportRow'`) and in which the poles and `x₀` are points at time `0`.

`Setting` has a terminal clause: at `t_max = 0` the convergence must be time-wise (`0 ∈ J`). The
given correspondence `C` need not be time-wise at `0` (its ambient slice at `0` and the
embeddings there are not constrained by the `𝔽`-convergence, since `{0}` is a null set of
times); since all slices at time `0` are singletons, it can be replaced at that single time.
This is why the setting child is existential in the correspondence.

## Children

* `Thm1569PoleTopSettingStatement` (setup at the top): for every `a < 0` a tail `M` with all
  slabs starting below `a`, and a correspondence on the closed-top window with `Setting` at
  `J = {0}`, within which the points at time `0` (the poles and `x₀`) converge.
* `Thm1569PoleTopNullStatement` (null condition, `eq_dnu_SS_0_condition` at every scale):
  in any such setting, `ν_{x₀; -r²}(𝒮*_{-r²}) = 0` (`Cor_RRstar_RR`, l.5264, and l.608).
* `Thm1569PoleTopRestrictNashStatement` (restriction): `𝒩_{x}(τ)` of `R` restricted to `Ioc a 0`
  equals that of `R` when `[t(x) - τ, t(x)] ⊆ (a, 0]`.

`thm1569PoleNashConvergence_of_children` closes the node over the three children and the proved
`nashTransferEntropyConvergence'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The closed-top window -/

section TopWindow

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}

/-- The tail pairs restricted to the closed-top window `Ioc a 0`, which contains the pole time. -/
abbrev limitRowTopWindow (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) (o : Option ℕ) :
    MetricFlowPair.{u} ((o.map (fun k => k + M)).elim (Iic (0 : ℝ))
      (fun k => Icc (Z (φ k)).shiftStart 0) ∩ Ioc a 0) :=
  (limitRowTail Z φ R M o).restrict (inter_subset_left : _ ∩ Ioc a 0 ⊆ _)

/-- The `k`-th closed-top window row as a restriction-branch support row, with pole time `0`
(as `limitRowWindowNashSupportRow'`). -/
def limitRowTopWindowNashSupportRow' (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) (k : ℕ) :
    NashSupportRow'.{u} E 1 Y (limitRowTopWindow Z φ R M a (some k)) where
  M := (Z (φ (k + M))).M
  D := Icc (Z (φ (k + M))).shiftStart 0
  ordConnected := ordConnected_Icc
  metric := (Z (φ (k + M))).shiftMetric
  isRicciFlowOn := (Z (φ (k + M))).shift_isRicciFlowOn
  kernel := (Z (φ (k + M))).shiftKernel
  isKernel := (Z (φ (k + M))).shift_isEvolvingHeatKernelOn
  top := 0
  isGreatest := (Z (φ (k + M))).isGreatest_slab
  pole := (Z (φ (k + M))).p
  ambient_subset := inter_subset_left
  noncollapsed_mem := ⟨by linarith [(Z (φ (k + M))).shiftStart_le_neg_one], by norm_num⟩
  noncollapsed := (Z (φ (k + M))).shift_noncollapsed
  point := fun z => z.point.val
  realize := ⟨rfl, fun z z' h => by obtain rfl := eq_of_heq h; rfl⟩

/-- The pole lies in the support of the conjugate heat kernel based at it, at the pole time. -/
theorem LimitRow.pole_mem_support_slabConjugate (Z : LimitRow.{u} E Y) :
    (show Z.slabFlow.Slice ⟨0, Z.isGreatest_slab.1⟩ from Z.p) ∈
      ((Z.slabConjugate.probability ⟨0, Z.isGreatest_slab.1⟩ :
        Measure (Z.slabFlow.Slice ⟨0, Z.isGreatest_slab.1⟩))).support := by
  have hd : ((Z.slabConjugate.probability ⟨0, Z.isGreatest_slab.1⟩ :
      Measure (Z.slabFlow.Slice ⟨0, Z.isGreatest_slab.1⟩))) =
      Measure.dirac (show Z.slabFlow.Slice ⟨0, Z.isGreatest_slab.1⟩ from Z.p) :=
    MetricFlow.conjugateHeatKernelOfGreatest_probability_self _ _ _
  rw [hd, Measure.mem_support_iff_forall]
  intro U hU
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
  exact one_pos

end TopWindow

/-! ## The children -/

variable (E) in
/-- **Child (setup at the top).** Source: the setup of Subsection 15.1 (l.4483–4487: `𝒳` over
`I_∞ = (-T_∞, 0]` with `𝒳_0 = {x_∞}`, the rows `(M_i, g_i, ν_{x_i,0;t})` converging within a
correspondence on compact time-intervals) read in the standing assumptions of Bamler II §9.4
(`Setting`, time-wise at `t_max = 0`). For every `a < 0` there are a tail `M` whose slabs all
start below `a` and a correspondence `C'` over `(a, 0]` of the closed-top window pairs with
`Setting` at `J = {0}`, within which any choice of points at time `0` (necessarily the poles and
`x₀`) converges.

*Why true.* The window setting (`Thm1569WindowSetting`) gives every clause on `(a, 0)` and
`a < 0` gives left-openness. At time `0` all slices are singletons (the slab supports at the pole
time, `R.HasSingletonSlice 0`), hence length spaces (intrinsic), and redefining the correspondence
at the single null time `0` to a one-point ambient slice makes the convergence time-wise there
without changing the comparisons on `(a, 0)`. Point convergence is a statement about the
backward kernels on the open pasts `(a, 0)`: these are the pair conjugate flows (`ν_{p_i,0;·}` and
`ν_{x₀;·}`, `𝒳_0 = {x_∞}`), which converge by the pair convergence (as in
`centredRowPoleConverges`). -/
def Thm1569PoleTopSettingStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ a : ℝ, a < 0 → ∃ M : ℕ, (∀ j, (Z (φ (j + M))).shiftStart < a) ∧
        ∃ C' : MetricFlow.Correspondence.{u, u}
            (fun o => (limitRowTopWindow Z φ R M a o).flow) (Iic (0 : ℝ) ∩ Ioc a 0),
          Setting (limitRowTopWindow Z φ R M a) C' {0} (bamlerHn (Module.finrank ℝ E)) ∧
          ∀ X : ∀ o, (limitRowTopWindow Z φ R M a o).flow.SpaceTime,
            (∀ o, ((X o).time : ℝ) = 0) →
            C'.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) {0}

variable (E) in
/-- **Child (null condition at the pole, every scale).** Source: `Cor_RRstar_RR` (l.5264;
Assumption 15.6 at `Δ = 1` is the `ε`-regularity theorem, l.4458) and l.608
(`ν_{x;s}(𝒮_s) = 0` for every `x ∈ 𝒳_t`, `s < t`). In any closed-top window setting as in
`Thm1569PoleTopSettingStatement`, at a point `x` of the limit at time `0` (that is, `x₀`) and
every `r > 0` with `-r²` a window time, `ν_{x; -r²}(𝒮*_{-r²}) = 0`
(`eq_dnu_SS_0_condition`).

*Why true.* By `Cor_RRstar_RR`, `𝒮* = 𝒮` for the given sequence (the proved window routes are
`limitRowRegularStar` / `limitRowWindowRadiusTransfer`: `ℛ ⊆ ℛ*` below `0`), and
`ν_{x₀;s}(𝒮_s) = 0` for every `s < 0` (l.608). -/
def Thm1569PoleTopNullStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (a : ℝ), a < 0 → ∀ M : ℕ, (∀ j, (Z (φ (j + M))).shiftStart < a) →
      ∀ (C' : MetricFlow.Correspondence.{u, u}
          (fun o => (limitRowTopWindow Z φ R M a o).flow) (Iic (0 : ℝ) ∩ Ioc a 0))
        (hS : Setting (limitRowTopWindow Z φ R M a) C' {0} (bamlerHn (Module.finrank ℝ E)))
        (hIn : ∀ o, (limitRowTopWindow Z φ R M a o).times.Nontrivial)
        (x : (limitRowTopWindow Z φ R M a none).flow.SpaceTime), (x.time : ℝ) = 0 →
      ∀ (r : ℝ), 0 < r →
      ∀ hbase : (x.time : ℝ) - r ^ 2 ∈ (limitRowTopWindow Z φ R M a none).times,
        (limitRowTopWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ x.time
            (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowTopWindow Z φ R M a none).flow.SpaceTime) ∉
              smoothSet C' {0} hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

/-- **Child (restriction invariance of the intrinsic Nash entropy).** Source: the definition
(l.607–613, l.4531–4539): `𝒩_x(τ)` only involves `ν_{x;t(x)-τ}` and the heat kernel `K(x;·)` on
the regular slice `ℛ_{t(x)-τ}`. If `R` is a pair over `(-∞, 0]` with `R.times = (-∞, 0]`, `a < 0`,
`x` a point at a time `t ∈ (a, 0]` and `t - τ ∈ (a, 0]`, then `𝒩_x(τ)` of the restriction of `R`
to `(a, 0]` equals `𝒩_x(τ)` of `R`.

*Why true.* The restriction keeps slices, distances and kernels; `(a, 0]` is relatively open in
`(-∞, 0]`, so the regular charts of the restriction are the regular charts of `R` with times
intersected with `(a, 0]`, the regular parts agree at times in `(a, 0]`
(`RegularSpacetimeTimeRestriction.lean`), and so do the heat kernels on `ℛ`. -/
def Thm1569PoleTopRestrictNashStatement : Prop :=
  ∀ (n : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (a : ℝ), a < 0 → ∀ (x : R.flow.SpaceTime)
      (hx : (x.time : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times) (τ : ℝ), 0 < τ →
      a < (x.time : ℝ) - τ →
      limitPointedNash (R.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Ioc a 0 ⊆ Iic 0)).flow n
          ⟨⟨x.time, hx⟩, x.point⟩ τ =
        limitPointedNash R.flow n x τ

/-! ## The node over the children -/

/-- **The pole Nash-entropy convergence over the three children.** For `τ > 0` take
`a = -τ - 1`; the setting child gives the closed-top window, its correspondence and the
convergence of the poles to `x₀`; the null child gives `eq_dnu_SS_0_condition` at `r = √τ`; the
proved `nashTransferEntropyConvergence'` gives the convergence of the window entropies, which are
the row entropies at the poles (translation, `LimitRow.pointedNashEntropy_shift`, and the tail
shift `k ↦ k + M`) and converge to `𝒩_{x₀}(τ)` of the restriction, i.e. of `R`. -/
theorem thm1569PoleNashConvergence_of_children
    (hset : Thm1569PoleTopSettingStatement.{u} E)
    (hnull : Thm1569PoleTopNullStatement.{u} E)
    (hres : Thm1569PoleTopRestrictNashStatement.{u}) :
    Thm1569PoleNashConvergenceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ τ hτ
  set a : ℝ := -τ - 1 with ha_def
  have ha : a < 0 := by linarith
  obtain ⟨M, hM, C', hS, hconvX⟩ := hset Y Z hlim φ R C hZ hW a ha
  have hx₀mem : (x₀.time : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times :=
    ⟨⟨hx₀.le, by rw [hx₀]; exact ha, hx₀.le⟩, x₀.time.2⟩
  let X : ∀ o, (limitRowTopWindow Z φ R M a o).flow.SpaceTime := fun o =>
    match o with
    | none => ⟨⟨x₀.time, hx₀mem⟩, x₀.point⟩
    | some k => ⟨⟨0, ⟨⟨(Z (φ (k + M))).isGreatest_slab.1, ha, le_rfl⟩,
        (Z (φ (k + M))).isGreatest_slab.1⟩⟩,
        ⟨(Z (φ (k + M))).p, (Z (φ (k + M))).pole_mem_support_slabConjugate⟩⟩
  have hXt : ∀ o, ((X o).time : ℝ) = 0 := by
    intro o
    cases o with
    | none => exact hx₀
    | some k => rfl
  have hIn : ∀ o, (limitRowTopWindow Z φ R M a o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (X o).time.2⟩
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hbase : ((X none).time : ℝ) - Real.sqrt τ ^ 2 ∈
      (limitRowTopWindow Z φ R M a none).times := by
    rw [hsq, hXt none]
    have h1 : (0 : ℝ) - τ ≤ 0 := by linarith
    have h2 : a < (0 : ℝ) - τ := by rw [ha_def]; linarith
    refine ⟨⟨h1, h2, h1⟩, ?_⟩
    change (0 : ℝ) - τ ∈ R.times
    rw [hZ.2.1]
    exact h1
  have hcore := nashTransferEntropyConvergence' (E := E) (limitRowTopWindow Z φ R M a) C' {0}
    hS hIn 1 Y one_pos (limitRowTopWindowNashSupportRow' Z φ R M a) ⟨0, fun _ => le_rfl⟩ X
    (Real.sqrt τ) hr hbase (hconvX X hXt)
    (hnull Y Z hlim φ R C hZ hW a ha M hM C' hS hIn (X none) (hXt none) (Real.sqrt τ) hr hbase)
  have hlimit : limitPointedNash (limitRowTopWindow Z φ R M a none).flow
      (Module.finrank ℝ E) (X none) (Real.sqrt τ ^ 2) =
      limitPointedNash R.flow (Module.finrank ℝ E) x₀ τ := by
    rw [hsq]
    exact hres (Module.finrank ℝ E) R hZ.2.1 a ha x₀ hx₀mem τ hτ (by rw [hx₀, ha_def]; linarith)
  rw [hlimit] at hcore
  rw [← tendsto_add_atTop_iff_nat M]
  refine hcore.congr fun k => ?_
  change pointedNashEntropy (Z (φ (k + M))).shiftMetric (Z (φ (k + M))).shiftKernel
    ((0 : ℝ) - Real.sqrt τ ^ 2) 0 (Z (φ (k + M))).p = _
  have hst : (0 : ℝ) - τ < 0 := by linarith
  have hs : (Z (φ (k + M))).shiftStart ≤ 0 - τ := by
    have := hM k
    rw [ha_def] at this
    linarith
  rw [hsq, (Z (φ (k + M))).pointedNashEntropy_shift hst
    ((Z (φ (k + M))).Icc_add_subset hs le_rfl), add_zero, zero_sub, ← sub_eq_add_neg]

end RicciFlow.Bamler.Structure
