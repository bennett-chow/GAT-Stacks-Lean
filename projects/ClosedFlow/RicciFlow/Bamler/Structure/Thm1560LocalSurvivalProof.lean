/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring
import RicciFlow.Bamler.MetricFlow.RegularSpacetimeTimeRestriction
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelContinuity
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive

/-! # Local two-sided survival at an entropy floor (Theorem 15.60), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.60
(`Thm_limit_from_static`, l.5453), Claim 15.65 (`Cl_traj_dt_exist_unti_t_star`, l.5512) and
the paragraph after it (l.5515–5519), with Theorem 15.45(b) (`Thm_NN_in_limit_b`, l.5254) and
Lemma 15.16(a),(g) (`Lem_tdrrm`, l.4741–4760).

## Proof of `Thm1560LocalSurvivalStatement` (glue, proved here)

Let `ε₀` be the constant of 15.45(b)' (`Thm1545bStatement'`). Given `y ∈ ℛ`, `t = t(y) < 0`,
`r > 0` with `𝒩_y(r²) ≥ -ε₀`:

1. Pass to a subsequence `(φ', C')` of the limit on which `r̃` is defined on every window
   (child `Thm1560WindowRadiusStatement`, Lemma 15.16(a)); `R.flow` is unchanged.
2. Work in the window `(a, 0)`, `a = t - r² - (ε₀ r)² - 1`, of a far tail
   (`IsLimitRowSlabLimit.exists_setting_restrict`), with the rows
   `limitRowWindowNashSupportRow'` (pole time `0`). The null condition of 15.45(b) holds
   (child `Thm1560WindowNullStatement`, Theorem 15.28(b) at `Δ ≥ 3`), and `𝒩_y(r²)` is the same
   in the window (`limitPointedNashRestrict`). So `r̃(y) ≥ ε₀ r`.
3. Lemma 15.16(g) at `y` gives `T* ∈ (0, r̃(y)²]` with `P°(y; r̃, -r̃², T*)` unscathed in the
   window; in particular `y` survives in the window, hence in `ℛ`
   (`survivalTimes_restrictRegularPart`), until every time of
   `(t - (ε₀ r)², t + T*) ∩ (a, 0)`.
4. If `t + T* ≥ min (t + (ε₀ r)²) 0`, this is the required window. Otherwise `T* < r̃(y)²`,
   `t + T* < 0`, and 15.16(g) gives `sup_{B(y, r')(s)} K(x''; ·) → 0` as `s ↗ t + T*` for all
   later `x''`; transported to `ℛ` (`regularPartHeatKernel_restrict_eq`) this contradicts the
   child `Thm1560NoEarlyDeathStatement` (the translation identity from `eq_K_dt_invariant` and
   the strong maximum principle, l.5515–5519).

## Children

* `Thm1560WindowRadiusStatement E` — Lemma 15.16(a) along a subsequence, in the form used by
  15.45(b)' and 15.16(g) for the window rows.
* `Thm1560WindowNullStatement E n Δ` — Theorem 15.28(b): the condition `eq_dnu_SS_0_condition`.
* `Thm1560NoEarlyDeathStatement E` — a worldline of `ℛ` along which every kernel `K(x''; ·)`
  tends to `0` cannot end before time `0`. Proved here (`thm1560NoEarlyDeath_of_children`)
  over two grandchildren, with the positivity of `K` (`MetricFlowPair.regularPartHeatKernel_pos`)
  and its continuity along worldlines (`thm1560_continuousAt_kernel_survivalPoint`) proved:
  * `Thm1560KernelTranslationStatement E` — `K(x₀(t₀ + b); y(σ)) = K(x₀; y(σ - b))`;
  * `Thm1560RegularSliceStatement E` — `ℛ_s ≠ ∅` for `s < 0`.

`thm1560LocalSurvival_of_leaves` is the headline over the four leaves.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child: Lemma 15.16(a) along a subsequence, for the window rows** (Bamler III,
`Lem_tdrrm` (a), l.4741–4745, proof l.4770–4870). Every limit-row slab limit `(φ, R, C)` has a
subsequence `(φ', C')`, again a limit-row slab limit of the same `R`, and a function `r̃` on
`R` such that on every window `(a, 0)` of every far tail (with its `Setting`), along every
sequence converging within the window correspondence, the curvature radii of the window rows
`limitRowWindowNashSupportRow'` converge to `r̃` of the limit point.

*Why true.* This is `Lem_tdrrm` (a) for the subsequence, as in
`Thm1528RadiusSelectionStatement` (with `φ' = φ ∘ ψ`, `C'` the reindexed correspondence,
`isLimitRowSlabLimit_subseq`), now for the curvature radius of the window rows on their own
slabs `[shiftStart, 0]`: at a singular point the radii tend to `0` along the whole sequence
(Claim 15.17(a), `Cl_rrm_conv_pt` (a)); at a regular point any two sequences converging to it
have the same `liminf` and `limsup` (Claim 15.17(b)); a diagonal subsequence over a countable
dense set and the `1`-Lipschitz bound of `r_Rm` give the limit everywhere. The slab starts
tend to `-∞`, so on a far tail the slab boundary does not affect the limit, and one
subsequence serves every window. -/
def Thm1560WindowRadiusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∃ (φ' : ℕ → ℕ) (C' : MetricFlow.Correspondence.{u, u}
          (fun o => (limitRowFamily Z φ' R o).flow) (Iic (0 : ℝ))),
        IsLimitRowSlabLimit Z φ' R C' ∧ ∃ rad : R.flow.SpaceTime → ℝ≥0∞,
        ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ' (j + M))).shiftStart < a) →
          Setting (limitRowWindow Z φ' R M a) (limitRowWindowCorrespondence Z φ' R C' M a)
            (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ X : ∀ o, (limitRowWindow Z φ' R M a o).flow.SpaceTime,
            (limitRowWindowCorrespondence Z φ' R C' M a).PointConvergesWithin
              (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
            Tendsto (fun k => (limitRowWindowNashSupportRow' Z φ' R M a k).radius (X (some k)))
              atTop (𝓝 (rad (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val))

variable (E) in
/-- **Child: the null condition `eq_dnu_SS_0_condition` on windows at `Δ ≥ 3`** (Bamler III,
Theorem 15.28(b), `Thm_SS_dimension_bound_limit`, l.4996, and the remark after
`Thm_NN_in_limit`, l.5259). In a window setting of a limit-row slab limit, for every point `x`
of the window limit and every `r > 0` with `t(x) - r²` a window time,
`ν_{x; t(x) - r²}(𝒮*_{t(x) - r²}) = 0`, where `𝒮*` is the complement of the smooth set `ℛ*`.

*Why true.* By Theorem 15.28(b), for `Δ ≥ 3` every slice `𝒮*_s` of the window has measure
zero (Definition 3.19: null for every conjugate heat kernel `ν_{x;s}`), which is
`Thm1528NullSliceEveryStatement` read through `𝒮* = {r̃ = 0}` (Lemma 15.16(b),(c)). -/
def Thm1560WindowNullStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      ∀ hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)),
      ∀ hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial,
      ∀ (x : (limitRowWindow Z φ R M a none).flow.SpaceTime) (r : ℝ), 0 < r →
      ∀ hbase : (x.time : ℝ) - r ^ 2 ∈ (limitRowWindow Z φ R M a none).times,
        (limitRowWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ x.time
            (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
              smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
                hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

variable (E) in
/-- **Child: no worldline of `ℛ` dies before time `0` with vanishing kernels** (Bamler III,
the paragraph after Claim 15.65, l.5515–5519). In the setting of Theorem 15.60 (with its
conclusions (1), (2) as premises), let `y ∈ ℛ` survive on `[t(y), T)`, `t(y) < T < 0`, and let
`K(x''; y(s)) → 0` as `s ↗ T` for every `x''` with `T < t(x'') < 0`. This is impossible.

*Why true.* Take a regular `x''` at a time `t'' ∈ (T, 0)` (`ℛ_{t''}` is dense in the nonempty
slice) and a chart worldline `γ₀` through it on `[t'', t'' + a₀] ⊂ (T, 0)`, `a₀ < T - t(y)`.
By `eq_K_dt_invariant` on a window `(a', 0)`, `a' < t(y)`, the function
`b ↦ K(γ₀(t'' + b), y(s + b))` is constant, so `K(γ₀(t'' + b), y(s)) = K(γ₀(t''), y(s - b))`.
Letting `s ↗ T` (continuity of `K(γ₀(t''); ·)` along `y`) gives `K(γ₀(t''), y(T - b)) = 0`
for `b ∈ (0, a₀]`, contradicting the strong maximum principle: `K(γ₀(t''); ·) > 0` on `ℛ`
below `t''`, since `ν_{γ₀(t''); s}` has full support. -/
def Thm1560NoEarlyDeathStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  Thm1560RicciFlatStatement.{u} E → Thm1560KernelIdentityStatement.{u} E →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (y : R.flow.regularPart) (T : ℝ), ((y : R.flow.SpaceTime).time : ℝ) < T → T < 0 →
        Ico ((y : R.flow.SpaceTime).time : ℝ) T ⊆
          (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y →
        (∀ x'' : R.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
          (thm1560Spacetime R.flow hI hIn hcompat).SupTendstoZero {y} T
            (fun z => R.flow.regularPartHeatKernel x'' z)) → False

/-! ## Transport from a window to the limit -/

/-- **Kernel vanishing along a worldline passes from an open time restriction to the flow.** If
`sup_{B(x, r')(s)} K(x''; ·) → 0` as `s ↗ T` in the restricted regular spacetime, with
`t(x) < T ∈ J`, then `K(x''; x(s)) → 0` as `s ↗ T` in the regular spacetime of `F`
(`survivesTo_restrictRegularPart_iff`, `regularPartHeatKernel_restrict_eq`). -/
theorem thm1560_supTendstoZero_restrict {I J : Set ℝ} {F : MetricFlow.{u} I} (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hJn : J.Nontrivial)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : (F.restrict hJI).regularPart) {r' T : ℝ} (hr' : 0 < r')
    (hxT : ((x : (F.restrict hJI).SpaceTime).time : ℝ) < T) (hTJ : T ∈ J)
    (x'' : (F.restrict hJI).SpaceTime)
    (h : ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).SupTendstoZero
      (((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).sliceBall x r') T
      (fun z => (F.restrict hJI).regularPartHeatKernel x'' z)) :
    (F.regularPartSpacetime hI hIn hc).SupTendstoZero
      {((restrictRegularPartHomeomorph hJI hJ hopen hleft) x).val} T
      (fun z => F.regularPartHeatKernel (F.restrictSpaceTimeEquiv hJI x'').val z) := by
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := h ε hε
  have hxT' : 0 < T - ((x : (F.restrict hJI).SpaceTime).time : ℝ) := by linarith
  refine ⟨min δ (T - ((x : (F.restrict hJI).SpaceTime).time : ℝ)), lt_min hδ hxT', ?_⟩
  intro s hs w hw z hz
  rw [mem_singleton_iff] at hw
  subst hw
  have h1 := min_le_left δ (T - ((x : (F.restrict hJI).SpaceTime).time : ℝ))
  have h2 := min_le_right δ (T - ((x : (F.restrict hJI).SpaceTime).time : ℝ))
  have hsJ : s ∈ J := hJ.out (x : (F.restrict hJI).SpaceTime).time.2 hTJ
    ⟨by linarith [hs.1], hs.2.le⟩
  have hzt : (((z : F.regularPart) : F.SpaceTime).time : ℝ) = s := hz.time_eq
  let e := restrictRegularPartHomeomorph (F := F) hJI hJ hopen hleft
  let zJ : (F.restrict hJI).regularPart :=
    e.symm (⟨z, show (((z : F.regularPart) : F.SpaceTime).time : ℝ) ∈ J from hzt ▸ hsJ⟩ :
      ↥{x : F.regularPart | (x.1.time : ℝ) ∈ J})
  have hez : (e zJ).val = z := congrArg Subtype.val (e.apply_symm_apply _)
  have hsurv : ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).SurvivesTo x s zJ :=
    (survivesTo_restrictRegularPart_iff hJI hJ hopen hleft hI hIn hJn hc hcJ x zJ s).mpr
      (by rw [hez]; exact hz)
  have hxB : x ∈ ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).sliceBall x r' :=
    ⟨rfl, by
      rw [RicciFlow.Geometry.RicciFlowSpacetime.sliceEDist_self _ rfl]
      exact ENNReal.ofReal_pos.2 hr'⟩
  have hlt := hh s ⟨by linarith [hs.1], hs.2⟩ x hxB zJ hsurv
  have hK := regularPartHeatKernel_restrict_eq hJI hI hIl hJ hopen hleft x'' zJ.1
  have hzz : (F.restrictSpaceTimeEquiv hJI zJ.1).val = ((z : F.regularPart) : F.SpaceTime) := by
    rw [← restrictRegularPartHomeomorph_apply hJI hJ hopen hleft]
    exact congrArg Subtype.val hez
  change (F.restrict hJI).regularPartHeatKernel x'' zJ.1 < ε at hlt
  rw [hK, hzz] at hlt
  exact hlt

/-! ## The glue -/

/-- **Theorem 15.60, local survival (`Thm1560LocalSurvivalStatement`), over its children.** -/
theorem thm1560LocalSurvival_of_children {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E)
    (hnull : Thm1560WindowNullStatement.{u} E n Δ)
    (hdeath : Thm1560NoEarlyDeathStatement.{u} E) :
    Thm1560LocalSurvivalStatement.{u} E n Δ := by
  intro _ hn h45 hg hRic hK hΔ h3
  obtain ⟨ε₀, hε₀, h45'⟩ := h45
  refine ⟨ε₀, hε₀, ?_⟩
  intro Y Z hlim hB φ R C hZ hI hIn hcompat y r hr hy0 hNy
  set t : ℝ := ((y : R.flow.SpaceTime).time : ℝ) with ht
  obtain ⟨φ', C', hZ', rad, hrad'⟩ := hrad Y Z hlim φ R C hZ
  have hεr : 0 < ε₀ * r := mul_pos hε₀ hr
  have hεr2 : 0 < (ε₀ * r) ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  set a : ℝ := t - r ^ 2 - (ε₀ * r) ^ 2 - 1 with ha
  have ha0 : a < 0 := by linarith
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hS⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hS
  have hsw : t ∈ Ioo a 0 := ⟨by linarith, hy0⟩
  -- the window as an open time restriction of `R.flow`
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, a < s → s < 0 → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (a + t) / 2 < (t : ℝ) by linarith⟩
  have hcJ := hS.regularPartsCompatible' none
  -- the point `y` in the window
  let yw := limitRowWindowPoint Z φ' R N a (y : R.flow.SpaceTime).time.2 hsw
    (y : R.flow.SpaceTime).point
  have hyw : yw ∈ (limitRowWindow Z φ' R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z φ' R hZ'.2.1 N a _ hsw _ y.2
  have hywt : ((yw.time : ℝ)) = t := rfl
  have hwin : Icc (t - r ^ 2) t ⊆ (limitRowWindow Z φ' R N a none).times := fun s hs =>
    hJmem s (by linarith [hs.1]) (by linarith [hs.2])
  have hbase : (yw.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    hwin ⟨le_rfl, sub_le_self _ hr2.le⟩
  have hNw : -ε₀ ≤ limitPointedNash (limitRowWindow Z φ' R N a none).flow
      (Module.finrank ℝ E) yw (r ^ 2) := by
    have heq := limitPointedNashRestrict R.flow inter_subset_right hI hIl hJ hopen hleft
      (Module.finrank ℝ E) yw (r ^ 2) hbase
    rw [← hn] at hNy
    exact hNy.trans_eq heq.symm
  -- the radius of 15.45(b)'
  let Rw : (limitRowWindow Z φ' R N a none).flow.SpaceTime → ℝ≥0∞ :=
    fun X => rad (R.flow.restrictSpaceTimeEquiv inter_subset_right X).val
  have hRw : ∀ X : ∀ o, (limitRowWindow Z φ' R N a o).flow.SpaceTime,
      (∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, ((X none).time : ℝ) < s) →
      (limitRowWindowCorrespondence Z φ' R C' N a).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
      Tendsto (fun k => (limitRowWindowNashSupportRow' Z φ' R N a k).radius (X (some k)))
        atTop (𝓝 (Rw (X none))) := fun X _ hc => hrad' a N hlt hS X hc
  have hnull' := hnull hn hΔ h3 Y Z hlim φ' R C' hZ' a N hlt hS hInw yw r hr hbase
  obtain ⟨hsmooth, hRad⟩ := h45' (limitRowWindow Z φ' R N a)
    (limitRowWindowCorrespondence Z φ' R C' N a) (∅ ∩ Ioo a 0) hS hInw 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ' R N a) ⟨0, fun _ => le_rfl⟩ Rw hRw yw r hr
    (limitRowWindow_htop yw) hwin hnull' hNw
  -- Lemma 15.16(g) at `y`
  have hpos : 0 < Rw yw := (ENNReal.ofReal_pos.2 hεr).trans_le hRad
  have hRad2 : ENNReal.ofReal ((ε₀ * r) ^ 2) ≤ Rw yw ^ 2 := by
    rw [ENNReal.ofReal_pow hεr.le]
    exact pow_le_pow_left' hRad 2
  obtain ⟨Tstar, hT0, -, -, hU, hD⟩ := hg (limitRowWindow Z φ' R N a)
    (limitRowWindowCorrespondence Z φ' R C' N a) (∅ ∩ Ioo a 0) hS hInw 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ' R N a) ⟨0, fun _ => le_rfl⟩
    ⟨0, fun s hs => hs.2.2.le⟩ Rw hRw yw hsmooth (limitRowWindow_htop yw) hpos hyw
  let SJ := (limitRowWindow Z φ' R N a none).flow.regularPartSpacetime
    (hS.ordConnected_times none) (hInw none) hcJ
  let S := thm1560Spacetime R.flow hI hIn hcompat
  let ywr : (limitRowWindow Z φ' R N a none).flow.regularPart := ⟨yw, hyw⟩
  have hsurvJ : SJ.survivalTimes ywr =
      S.survivalTimes y ∩ ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :=
    survivalTimes_restrictRegularPart (F := R.flow) inter_subset_right hJ hopen hleft hI hIn
      (hInw none) hcompat hcJ ywr
  -- survival of `y` on `(t - (ε₀ r)², t + T*) ∩ (a, 0)`
  have hsurv : ∀ s : ℝ, a < s → s < 0 → t - (ε₀ * r) ^ 2 < s → s < t + Tstar →
      s ∈ S.survivalTimes y := by
    intro s h1 h2 h3 h4
    have hs : s ∈ SJ.survivalTimes ywr := by
      refine hU.2 ywr rfl ?_ s (hJmem s h1 h2) ?_ h4
      · exact lt_of_eq_of_lt (RicciFlow.Geometry.RicciFlowSpacetime.sliceEDist_self _ rfl) hpos
      · refine lt_of_lt_of_le ?_ hRad2
        exact (ENNReal.ofReal_lt_ofReal_iff hεr2).2 (by change t - s < _; linarith)
    rw [hsurvJ] at hs
    exact hs.1
  rintro s ⟨⟨hs1, hs2⟩, hs3⟩
  have hs0 : s < 0 := hs3
  by_cases hsT : s < t + Tstar
  · exact hsurv s (by linarith) hs0 hs1 hsT
  exfalso
  replace hsT := not_lt.1 hsT
  have hTneg : t + Tstar < 0 := by linarith
  have hTlt : ENNReal.ofReal Tstar < Rw yw ^ 2 :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hεr2).2 (by linarith)) hRad2
  obtain ⟨-, hvan⟩ := hD hTlt ⟨(t + Tstar) / 2, (hJmem _ (by linarith) (by linarith)).1,
    show t + Tstar < (t + Tstar) / 2 by linarith⟩
  refine hdeath hRic hK Y Z hlim hB φ R C hZ hI hIn hcompat y (t + Tstar) (by linarith)
    hTneg ?_ ?_
  · intro s' hs'
    exact hsurv s' (by linarith [hs'.1]) (by linarith [hs'.2]) (by linarith [hs'.1]) hs'.2
  · intro x'' h1 h2
    have hx''J : ((x''.time : ℝ)) ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
      hJmem _ (by linarith) h2
    let x''w := (R.flow.restrictSpaceTimeEquiv (inter_subset_right :
      (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).symm ⟨x'', hx''J⟩
    have hεr' : 0 < ε₀ * r / 2 := by positivity
    have hv := hvan x''w h1 (ε₀ * r / 2) hεr'
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hεr).2 (by linarith)) hRad)
    have htr := thm1560_supTendstoZero_restrict inter_subset_right hJ hopen hleft hI hIn hIl
      (hInw none) hcompat hcJ ywr hεr' (by change t < t + Tstar; linarith)
      (hJmem _ (by linarith) hTneg) x''w hv
    exact htr

/-! ## `Thm1560NoEarlyDeathStatement` over two smaller children -/

variable (E) in
/-- **Grandchild: the translation identity along worldlines** (Bamler III, l.5515–5517, from
`eq_K_dt_invariant`). In the setting of Theorem 15.60 (with its conclusions (1), (2) as
premises), if `x₀ ∈ ℛ` survives on `[t(x₀), t(x₀) + b]`, `t(x₀) + b < 0`, and `y ∈ ℛ` survives
on `[σ - b, σ]`, `σ < t(x₀)`, then `K(x₀(t(x₀) + b); y(σ)) = K(x₀; y(σ - b))`.

*Why true.* On a window `(a', 0)` with `a' < σ - b` (`IsLimitRowSlabLimit.exists_setting_restrict`),
`Thm1560KernelIdentityStatement` gives `∂_{𝔱,x₁} K(x₁; x₀) + ∂_{𝔱,x₀} K(x₁; x₀) = 0` in
regular charts. Along the two worldlines (chart lines of `∂_𝔱`, whose chart transitions
preserve `∂_𝔱`), `β ↦ K(x₀(t(x₀) + β); y(σ - b + β))` is differentiable on `[0, b]` with
derivative `0` (the time gap `t(x₀) - σ + b > 0` is constant), hence constant. -/
def Thm1560KernelTranslationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  Thm1560RicciFlatStatement.{u} E → Thm1560KernelIdentityStatement.{u} E →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (x₀ y : R.flow.regularPart) (b σ : ℝ), 0 ≤ b →
        ((x₀ : R.flow.SpaceTime).time : ℝ) + b < 0 →
        Icc ((x₀ : R.flow.SpaceTime).time : ℝ) (((x₀ : R.flow.SpaceTime).time : ℝ) + b) ⊆
          (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes x₀ →
        Icc (σ - b) σ ⊆ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y →
        σ < ((x₀ : R.flow.SpaceTime).time : ℝ) →
        R.flow.regularPartHeatKernel
            ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x₀
              (((x₀ : R.flow.SpaceTime).time : ℝ) + b) : R.flow.SpaceTime)
            ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint y σ : R.flow.SpaceTime) =
          R.flow.regularPartHeatKernel (x₀ : R.flow.SpaceTime)
            ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint y (σ - b) :
              R.flow.SpaceTime)

variable (E) in
/-- **Grandchild: every slice `ℛ_s`, `s < 0`, is nonempty** (Bamler III,
`Thm_XX_reg_determines_XX_intro` (a),(c), l.512–518: `ℛ_t ⊂ 𝒳_t` is open and dense).

*Why true.* `𝒳_s` is nonempty (it carries the probability measure of the pair,
`MetricFlowPair.nonempty_slice`) and `ℛ_s` is dense in it; equivalently `𝒮_s` has measure
zero (part (b)) while `ν_{s}` is a probability measure.

**OFF-ROUTE** (coordinator, 2026-11-30): its only discharge is fixed-time nullity (Thm 15.28(b)),
circular at `Δ ≤ 2`. The worldline chain uses the weaker primed sibling
`Thm1560RegularTimesDenseStatement` (proved, `Thm1560RegularSliceNonCircular.lean`; closure scan
`Checks/ClaudeARegularTimesDenseScan001.lean`). -/
def Thm1560RegularSliceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ s : ℝ, s < 0 → ∃ x ∈ R.flow.regularPart, (x.time : ℝ) = s

/-- **`K(x₀; ·)` is continuous along a worldline** below `t(x₀)` (journal Theorem 9.12(f):
`continuousAt_regularPartHeatKernel`, and its zero-dimensional case; worldlines are
continuous, `IsWorldlineOn.continuousOn`). -/
theorem thm1560_continuousAt_kernel_survivalPoint {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x₀ : F.SpaceTime) (y : F.regularPart) {σ₁ σ₀ σ₂ : ℝ}
    (hsub : Icc σ₁ σ₂ ⊆ (F.regularPartSpacetime hI hIn hc).survivalTimes y)
    (h1 : σ₁ < σ₀) (h2 : σ₀ < σ₂) (h3 : σ₂ < x₀.time) :
    ContinuousAt (fun σ => F.regularPartHeatKernel x₀
      ((F.regularPartSpacetime hI hIn hc).survivalPoint y σ : F.SpaceTime)) σ₀ := by
  set S := F.regularPartSpacetime hI hIn hc
  have hw : S.IsWorldlineOn (S.survivalPoint y) (Icc σ₁ σ₂) :=
    RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint hsub
  have hcont : ContinuousAt (S.survivalPoint y) σ₀ :=
    hw.continuousOn.continuousAt (Icc_mem_nhds h1 h2)
  have hz : S.time (S.survivalPoint y σ₀) = σ₀ := S.time_survivalPoint (hsub ⟨h1.le, h2.le⟩)
  have hlt : (((S.survivalPoint y σ₀ : F.regularPart) : F.SpaceTime).time : ℝ) < x₀.time := by
    change S.time (S.survivalPoint y σ₀) < _
    rw [hz]
    linarith
  have hK : ContinuousAt (fun z : F.SpaceTime => F.regularPartHeatKernel x₀ z)
      ((S.survivalPoint y σ₀ : F.regularPart) : F.SpaceTime) := by
    obtain ⟨φ, hφt, hφr⟩ := (S.survivalPoint y σ₀).2
    have hpair : ContinuousAt (fun z : F.SpaceTime => (x₀, z))
        ((S.survivalPoint y σ₀ : F.regularPart) : F.SpaceTime) :=
      continuousAt_const.prodMk continuousAt_id
    rcases Nat.eq_zero_or_pos φ.dim with h0 | hpos
    · exact (continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl ⟨φ, h0, hφt, hφr⟩
        hlt).comp hpair
    · exact (continuousAt_regularPartHeatKernel hI hIl hpos ⟨φ, rfl, hφt, hφr⟩ hlt).comp hpair
  have hc2 : ContinuousAt (fun σ => ((S.survivalPoint y σ : F.regularPart) : F.SpaceTime)) σ₀ :=
    ContinuousAt.comp (x := σ₀)
      (continuous_subtype_val (p := fun z : F.SpaceTime => z ∈ F.regularPart)).continuousAt
      hcont
  exact ContinuousAt.comp (f := fun σ => ((S.survivalPoint y σ : F.regularPart) : F.SpaceTime))
    (g := fun z : F.SpaceTime => F.regularPartHeatKernel x₀ z) hK hc2

/-- **`Thm1560NoEarlyDeathStatement` over the translation identity and the nonemptiness of
`ℛ_s`.** Take `x₀ ∈ ℛ_{T/2}` with its short chart survival, `b > 0` small and
`z = y(T - b)`; `K(x₀; z) > 0` (`MetricFlowPair.regularPartHeatKernel_pos`, full support).
For `σ` close to `T`, the translation identity gives
`K(x₀; y(σ - b)) = K(x₀(T/2 + b); y(σ)) < K(x₀; z)/2`, while continuity of `K(x₀; ·)` along
`y` gives `K(x₀; y(σ - b)) > K(x₀; z)/2`. -/
theorem thm1560NoEarlyDeath_of_children
    (htr : Thm1560KernelTranslationStatement.{u} E)
    (hreg : Thm1560RegularSliceStatement.{u} E) :
    Thm1560NoEarlyDeathStatement.{u} E := by
  intro _ hRic hK Y Z hlim hB φ R C hZ hI hIn hcompat y T hyT hT0 hsurv hvan
  set S := thm1560Spacetime R.flow hI hIn hcompat with hSdef
  set ty : ℝ := ((y : R.flow.SpaceTime).time : ℝ) with hty
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  -- a regular point at time `T / 2` and its short chart survival
  obtain ⟨x, hxreg, hxt⟩ := hreg Y Z hlim φ R C hZ (T / 2) (by linarith)
  let x₀ : R.flow.regularPart := ⟨x, hxreg⟩
  have hx₀t : S.time x₀ = T / 2 := hxt
  obtain ⟨_, -, hts, hmemr, ε, hε, hεs⟩ :=
    S.exists_chartSlice_survival_near (⟨x₀, rfl⟩ : S.slice (S.time x₀))
  have hx₀s : ∀ s, T / 2 - ε < s → s < T / 2 + ε → s ≤ 0 → s ∈ S.survivalTimes x₀ :=
    fun s h1 h2 h3 => hεs _ hmemr ⟨⟨by rw [hx₀t]; exact h1, by rw [hx₀t]; exact h2⟩, hmem s h3⟩
  -- the step `b`
  set b : ℝ := min (ε / 2) (min ((T - ty) / 2) (-T / 4)) with hbdef
  have hb0 : 0 < b := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hb1 : b ≤ ε / 2 := min_le_left _ _
  have hb2 : b ≤ (T - ty) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hb3 : b ≤ -T / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hx₀surv : Icc (S.time x₀) (S.time x₀ + b) ⊆ S.survivalTimes x₀ := fun s hs => by
    rw [hx₀t] at hs
    exact hx₀s s (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.2])
  have hysurv : ∀ s, ty ≤ s → s < T → s ∈ S.survivalTimes y := fun s h1 h2 => hsurv ⟨h1, h2⟩
  -- positivity at `z = y(T - b)`
  have hTb : T - b ∈ S.survivalTimes y := hysurv _ (by linarith) (by linarith)
  have hzt : S.time (S.survivalPoint y (T - b)) = T - b := S.time_survivalPoint hTb
  have hzpos : 0 < R.flow.regularPartHeatKernel (x₀ : R.flow.SpaceTime)
      (S.survivalPoint y (T - b) : R.flow.SpaceTime) := by
    refine R.regularPartHeatKernel_pos hI hIl (S.survivalPoint y (T - b)).2 ?_
    change S.time (S.survivalPoint y (T - b)) < S.time x₀
    rw [hzt, hx₀t]
    linarith
  set κ := R.flow.regularPartHeatKernel (x₀ : R.flow.SpaceTime)
    (S.survivalPoint y (T - b) : R.flow.SpaceTime) with hκ
  -- continuity of `K(x₀; ·)` along `y` at `T - b`
  have hcont := thm1560_continuousAt_kernel_survivalPoint hI hIn hIl hcompat
    (x₀ : R.flow.SpaceTime) y (σ₁ := ty) (σ₀ := T - b) (σ₂ := T - b / 2)
    (fun s hs => hysurv s hs.1 (by linarith [hs.2])) (by linarith) (by linarith)
    (by change T - b / 2 < S.time x₀; rw [hx₀t]; linarith)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (lt_mem_nhds (half_lt_self hzpos)))
  -- vanishing of `K(x₀(T/2 + b); y(σ))` as `σ ↗ T`
  have hx''t : S.time (S.survivalPoint x₀ (S.time x₀ + b)) = S.time x₀ + b :=
    S.time_survivalPoint (hx₀surv ⟨by linarith, le_rfl⟩)
  obtain ⟨δ, hδ, hδv⟩ := hvan (S.survivalPoint x₀ (S.time x₀ + b) : R.flow.SpaceTime)
    (by change T < S.time (S.survivalPoint x₀ (S.time x₀ + b)); rw [hx''t, hx₀t]; linarith)
    (by change S.time (S.survivalPoint x₀ (S.time x₀ + b)) < 0; rw [hx''t, hx₀t]; linarith)
    (κ / 2) (half_pos hzpos)
  set m : ℝ := min δ (min η (b / 2)) with hmdef
  have hm0 : 0 < m := lt_min hδ (lt_min hη (by linarith))
  have hm1 : m ≤ δ := min_le_left _ _
  have hm2 : m ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ b / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set σ : ℝ := T - m / 2 with hσ
  have hσS : σ ∈ S.survivalTimes y := hysurv σ (by linarith) (by linarith)
  have hlt1 := hδv σ ⟨by linarith, by linarith⟩ y rfl (S.survivalPoint y σ)
    (S.survivesTo_survivalPoint hσS)
  have heq := htr hRic hK Y Z hlim hB φ R C hZ hI hIn hcompat x₀ y b σ hb0.le
    (by change S.time x₀ + b < 0; rw [hx₀t]; linarith) hx₀surv
    (fun s hs => hysurv s (by linarith [hs.1]) (by linarith [hs.2]))
    (by change σ < S.time x₀; rw [hx₀t]; linarith)
  have hlt2 := hηball (y := σ - b) (by
    rw [Real.dist_eq, show σ - b - (T - b) = -(m / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith)
  change κ / 2 < R.flow.regularPartHeatKernel (x₀ : R.flow.SpaceTime)
    (S.survivalPoint y (σ - b) : R.flow.SpaceTime) at hlt2
  change R.flow.regularPartHeatKernel
    (S.survivalPoint x₀ (S.time x₀ + b) : R.flow.SpaceTime)
    (S.survivalPoint y σ : R.flow.SpaceTime) < κ / 2 at hlt1
  change R.flow.regularPartHeatKernel
    (S.survivalPoint x₀ (S.time x₀ + b) : R.flow.SpaceTime)
    (S.survivalPoint y σ : R.flow.SpaceTime) = _ at heq
  linarith

/-- **Theorem 15.60, local survival, over the three leaf children**
(`Thm1560WindowRadiusStatement`, `Thm1560WindowNullStatement`, and the two grandchildren of
`Thm1560NoEarlyDeathStatement`). -/
theorem thm1560LocalSurvival_of_leaves {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E)
    (hnull : Thm1560WindowNullStatement.{u} E n Δ)
    (htr : Thm1560KernelTranslationStatement.{u} E)
    (hreg : Thm1560RegularSliceStatement.{u} E) :
    Thm1560LocalSurvivalStatement.{u} E n Δ :=
  thm1560LocalSurvival_of_children hrad hnull (thm1560NoEarlyDeath_of_children htr hreg)

end RicciFlow.Bamler.Structure
