/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleNashConvergenceSplit

/-! # The pole null condition of Theorem 15.69, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. The node is
`Thm1569PoleTopNullStatement` (`Thm1569PoleNashConvergenceSplit.lean`):
`ν_{x₀; -r²}(𝒮*_{-r²}) = 0` at every scale, for any closed-top correspondence `C'`
(`eq_dnu_SS_0_condition`, l.5248).

## Route

`𝒮* ⊆ 𝒮` below the top: a regular point at a negative time is a point of smooth convergence
within `C'` (child 1, `Cor_RRstar_RR`), so `{y ∉ ℛ*_{-r²}} ⊆ {y ∉ ℛ_{-r²}}`, and the latter is
`ν_{x₀;-r²}`-null (child 2).

## Children

* `Thm1569PoleTopRegularStarStatement` (`Cor_RRstar_RR`, l.5264, at `Δ = 1`): for every
  closed-top correspondence `C'` with `Setting` at `J = {0}`, `ℛ_{<0} ⊆ ℛ*(C')`.
* `Thm1569PoleTopSingularNullStatement` (l.608): `ν_{x₀; -r²}(𝒮_{-r²}) = 0` for every `r > 0`.
  **Route warning.** At `Δ = 1` the source gives this only for almost every `r`
  (l.5261; `Thm_SS_dimension_bound_limit` (b), l.4996: "for almost all `t` if `Δ = 1, 2`, for
  all `t ≠ 0` if `Δ ≥ 3`"; Lean `Thm1528NullSliceAEStatement` vs
  `Thm1528NullSliceEveryStatement`, which needs `CanonicalSplittingRegularity n Δ`, `3 ≤ Δ`).
  The line l.608 is in the setting of the introduction, after codimension 4 is known.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 1 (`ℛ ⊆ ℛ*` within any closed-top correspondence).** Source: `Cor_RRstar_RR`
(l.5264) from `Thm_NN_in_limit` (b) (l.5253) at the null scales of
`Thm_SS_dimension_bound_limit` (b) at `Δ = 1` (Assumption 15.6 at `Δ = 1` is the
`ε`-regularity theorem, l.4458). In a closed-top window setting as in
`Thm1569PoleTopSettingStatement`, every regular point `y` of the window limit at a time `< 0` is
a point of smooth convergence within `C'` (Definition 9.20, time-wise set `{0}`).

*Why true.* `Cor_RRstar_RR` holds for the given sequence and within any correspondence realising
the convergence: the proof of `Thm_NN_in_limit` (b) uses only the convergence within `𝔉` on
compact time-intervals. At `t(y) < 0` the terminal clause of Definition 9.20 is vacuous, and
point convergence within `C'` at `t(y) ∉ {0}` only involves the kernels at times `< t(y)`. The
proved window form is `limitRowRegularStar` (window correspondence on `Ioo a 0`); the same
proof (`limitRowRegularStar_of_radiusTransfer`: radius transfer through the setting-free
`nashTransferEntropyConvergence'`, then chart realization) applies to `C'`. -/
def Thm1569PoleTopRegularStarStatement : Prop :=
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
        (y : (limitRowTopWindow Z φ R M a none).flow.SpaceTime), (y.time : ℝ) < 0 →
        y ∈ (limitRowTopWindow Z φ R M a none).flow.regularPart →
        y ∈ smoothSet C' {0} hS.ordConnected_times hIn hS.regularPartsCompatible'

/-- **Child 2 (the singular slice is null for the pole kernel, every scale).** Source: l.608
(`ν_{x;s}(𝒮_s) = 0` for `x ∈ 𝒳_t`, `s < t`). At a point `x` of the closed-top window limit at
time `0` (that is, `x₀`) and every `r > 0` with `-r²` a window time,
`ν_{x; -r²}(𝒮_{-r²}) = 0`, `𝒮 = 𝒳 ∖ ℛ` of the window limit.

*Why true.* By `Thm_SS_dimension_bound_limit` (b) (l.4996) at `Δ ≥ 3`, `𝒮*_t` is a set of
measure zero for every `t ≠ 0` (Lean: `Thm1528NullSliceEveryStatement n 3` with
`IsMeasureZeroSubset`), and `𝒮 ⊆ 𝒮*`; the window limit is `R` restricted to `(a, 0]`, whose
regular part at window times `< 0` is that of `R` and whose kernels are those of `R`. Assumption
15.6 at `Δ = 3` is `CanonicalSplittingRegularity n 3` (Sections 16–17; in this project
`CSR(n,3)` over `hLim-Gen`, `CSRThreeOfHLimGen.lean`).

**Not available at `Δ = 1`:** there the source gives the nullity only for almost every scale
(l.5261). -/
def Thm1569PoleTopSingularNullStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (a : ℝ), a < 0 → ∀ M : ℕ, (∀ j, (Z (φ (j + M))).shiftStart < a) →
      ∀ (x : (limitRowTopWindow Z φ R M a none).flow.SpaceTime), (x.time : ℝ) = 0 →
      ∀ (r : ℝ), 0 < r →
      ∀ hbase : (x.time : ℝ) - r ^ 2 ∈ (limitRowTopWindow Z φ R M a none).times,
        (limitRowTopWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ x.time
            (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowTopWindow Z φ R M a none).flow.SpaceTime) ∉
              (limitRowTopWindow Z φ R M a none).flow.regularPart} = 0

/-- **The pole null condition over the two children.** The base time `-r²` is negative, so a
point of `ℛ_{-r²}` lies in `ℛ*(C')` (child 1); hence the complement of `ℛ*(C')` in the slice is
contained in `𝒮_{-r²}`, which is null for the pole kernel (child 2). -/
theorem thm1569PoleTopNull_of_children
    (hstar : Thm1569PoleTopRegularStarStatement.{u} E)
    (hsing : Thm1569PoleTopSingularNullStatement.{u} E) :
    Thm1569PoleTopNullStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW a ha M hM C' hS hIn x hx r hr hbase
  have hneg : (x.time : ℝ) - r ^ 2 < 0 := by
    rw [hx]
    have := pow_pos hr 2
    linarith
  refine measure_mono_null (fun y hy => ?_) (hsing Y Z hlim φ R C hZ hW a ha M hM x hx r hr hbase)
  exact fun hreg => hy (hstar Y Z hlim φ R C hZ hW a ha M hM C' hS hIn _ hneg hreg)

end RicciFlow.Bamler.Structure
