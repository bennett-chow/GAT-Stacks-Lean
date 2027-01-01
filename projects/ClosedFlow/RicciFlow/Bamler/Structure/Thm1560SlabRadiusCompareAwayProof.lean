/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFamilyTransferSplit
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof

/-! # (F2-ii) `Thm1560SlabRadiusCompareAwayStatement` over two named children (J783)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (a), (g), l.4741–4760, with
`Cl_rrm_RRstar_conv` (l.4772–4795); `Thm_loc_reg_XX_intro` and the remark before it,
l.910–930. Bamler II, Theorem 9.24 (`SYNConvParabNbhd`) and Theorem 9.31 (b), (c).

The frozen `Thm1560SlabRadiusCompareAwayStatement` (`Thm1560SlabRadiusFamilyTransferSplit.lean`)
compares radii `r̃_κ`, `r̃_σ` selected along two subsequences `φ ∘ κ`, `φ ∘ σ` of one limit
`(φ, R, C)`: if `r̃_κ(z) ≥ r` and `t(z) + r²/4 < 0`, then `r̃_σ(z) > r/2`.

## The split

Fix `ρ ∈ (r/2, min(r, √(-t(z))))`, so `ρ < r̃_κ(z)` and `t(z) + ρ² < 0`.

* **(F2-ii-S)** `Thm1560SlabRadiusForwardSurvivalStatement` (**open**, the crux): for a radius
  `r̃` selected along any subsequence, a regular `x` and `ρ > 0` with `ρ < r̃(x)` and
  `t(x) + ρ² < 0`, the point `x` survives within `ℛ` until the time `t(x) + ρ²`.
* **(F2-ii-T)** `Thm1560SlabRadiusCompareSurvivingStatement` (**open**): if moreover
  `ρ < r̃_κ(x)` and `x` survives until `t(x) + ρ²`, then `r̃_σ(x) ≥ ρ`.

`thm1560SlabRadiusCompareAway_of_children` (proved here) combines them: (F2-ii-S) along `φ ∘ κ`,
then (F2-ii-T), and `r/2 < ρ`. The regular part `ℛ` of `R` is a Ricci flow spacetime by the
proved `thm1560_compat`, and `R.times = Iic 0`.

## Why (F2-ii-T) is true

Bamler II Theorem 9.24 along `φ ∘ κ` at radius `ρ` and height `ρ²` (`lem1516g_finite`) gives
`T' ∈ (0, ρ²]` with `P°(x; ρ, -ρ², T')` unscathed in `ℛ*` and, if `T' < ρ²`, no point of it
surviving past `t(x) + T'`. Survival of `x` until `t(x) + ρ²` excludes the second case, so
`P°(x; ρ, -ρ², ρ²)` is unscathed; the rows along `κ` give `|Rm| ≤ ρ⁻²` on it. The closed
cylinders `P(x; ρ'')`, `ρ'' < ρ`, are compact in `ℛ ∩ {t < 0}`. On `ℛ` the convergence along
every subsequence is smooth (the proved `limitRowRegularStar`, Theorem 9.31), in particular
along `φ ∘ σ`; so the rows along `σ` have `|Rm| ≤ ρ⁻² + o(1)` on `P(a_k; ρ'')` for families
`a_k → x`, whose time window lies in `(shiftStart, 0)`. Hence their slab radii are eventually
`≥ ρ''`, and `r̃_σ(x) ≥ ρ''` for every `ρ'' < ρ`. Possible sub-split: (T-1) the unscathed
cylinder from `lem1516g_finite` and the survival (the window plumbing of
`thm1560SlabRadiusBackwardSurvival_of_lt`); (T-2) the transfer to `σ` from an unscathed
limit cylinder with `|Rm| ≤ ρ⁻²` (`selbr_ofReal_le_slabRadius_of_rmBoundedOn` on the rows).

## Refute notes on (F2-ii-S)

*Static models.* On the static cone `ℝ² × C(S¹_θ)` (rows smoothing the axis) and on flat
`ℝⁿ`, every regular point survives until `0` within `ℛ` (`ℛ` is static), so (F2-ii-S) holds;
`r̃(z)` is the distance to the axis (resp. `∞`) along every subsequence, and
`Thm1560SlabRadiusCompareAwayStatement` holds there.

*The source does not provide it.* `Lem_tdrrm` (g) (l.4752–4760) gives only
`T* ∈ (0, r̃²(x)]`, with the alternative "if `T* < r̃²` and `t + T* < 0`, no point of `P°`
survives past `t + T*`", and the remark at l.912–913 says the parabolic neighbourhood "may not
be unscathed at its forward end ... the flow ceases to exist ... over the entire ball". So
(F2-ii-S) asserts that this forward death does not occur below the selected radius. If it did,
with `T* < r²/4`, the forward part of `P(z; r/2)` would not lie in `ℛ`: the rows along `σ` there
are not seen by the limit, and the argument recorded in the docstring of
`Thm1560SlabRadiusCompareAwayStatement` ("the closed cylinder `P(z; r/2 + ε)` lies in
`{t ≤ -δ}`, a compact part of `ℛ`") would have no support. (F2-ii-S) is therefore the
mathematical content that `Thm1560SlabRadiusCompareAwayStatement` adds to the source.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Box216BridgeTransport`, `hDevWA`, spine
box, structure at `Δ ≥ 3`, unproved `Δ = 2` statement, time-shift invariance,
`Thm1569PoleNashConvergenceStatement` or `Thm1569PoleTopSingularNullStatement` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(F2-ii-S): no forward death below the selected radius** (Bamler III, `Lem_tdrrm` (g),
l.4752–4760; it excludes the alternative `T* < r̃²`, `t + T* < 0` there, at heights `ρ² < -t`).
For an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to `0`, a radius `r̃`
selected along a subsequence of `φ` (`Thm1560IsSlabWindowRadius`), a regular point `x` and
`ρ > 0` with `ρ < r̃(x)` and `t(x) + ρ² < 0`: `x` survives within `ℛ` until `t(x) + ρ²`.

*Status.* True on static limits (cone `ℝ² × C(S¹_θ)`, flat `ℝⁿ`). Not a consequence of the
source: `Lem_tdrrm` (g) and the remark at l.912–913 allow the flow to cease over the whole ball
at a time `t + T* < 0`, `T* < r̃²`. See the module docstring. -/
def Thm1560SlabRadiusForwardSurvivalStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (x : R.flow.regularPart),
      ∀ ρ : ℝ, 0 < ρ → ((x : R.flow.SpaceTime).time : ℝ) + ρ ^ 2 < 0 →
        ENNReal.ofReal ρ < Rad x.val →
        ((x : R.flow.SpaceTime).time : ℝ) + ρ ^ 2 ∈
          (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

variable (E) in
/-- **(F2-ii-T): the comparison of two selected radii over a surviving centre** (Bamler II
Theorems 9.24 and 9.31 (b), (c); Bamler III `Lem_tdrrm` (a), (g)). Radii `r̃_κ`, `r̃_σ` selected
along subsequences of `φ ∘ κ` and `φ ∘ σ`, a regular `x` and `ρ > 0` with `t(x) + ρ² < 0`,
`ρ < r̃_κ(x)` and `x` surviving within `ℛ` until `t(x) + ρ²`: then `r̃_σ(x) ≥ ρ`.

*Why true.* Theorem 9.24 along `φ ∘ κ` at height `ρ²` gives `P°(x; ρ, -ρ², T')` unscathed with
`|Rm| ≤ ρ⁻²`, and `T' = ρ²` since otherwise `x` would die at `t(x) + T' < t(x) + ρ²`. The closed
cylinders `P(x; ρ'')`, `ρ'' < ρ`, are compact in `ℛ ∩ {t < 0}`, where the convergence along
`φ ∘ σ` is smooth (`limitRowRegularStar`); so the slab radii of the rows along `σ` at families
converging to `x` are eventually `≥ ρ''`. -/
def Thm1560SlabRadiusCompareSurvivingStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (ψ₁ : ℕ → ℕ) (Rad₁ : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) ψ₁ Rad₁ →
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (ψ₂ : ℕ → ℕ) (Rad₂ : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius Z (φ ∘ σ) R (thm1528SubseqCorrespondence Z φ R C σ) ψ₂ Rad₂ →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (x : R.flow.regularPart),
      ∀ ρ : ℝ, 0 < ρ → ((x : R.flow.SpaceTime).time : ℝ) + ρ ^ 2 < 0 →
        ENNReal.ofReal ρ < Rad₁ x.val →
        ((x : R.flow.SpaceTime).time : ℝ) + ρ ^ 2 ∈
          (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
        ENNReal.ofReal ρ ≤ Rad₂ x.val

/-- **(F2-ii) `Thm1560SlabRadiusCompareAwayStatement` over (F2-ii-S) and (F2-ii-T).** With
`m = min(r, √(-t(z))) > r/2` and `ρ = (r/2 + m)/2`: `ρ < r ≤ r̃_κ(z)`, `t(z) + ρ² < 0`;
(F2-ii-S) along `φ ∘ κ` lets `z` survive until `t(z) + ρ²`, and (F2-ii-T) gives
`r̃_σ(z) ≥ ρ > r/2`. -/
theorem thm1560SlabRadiusCompareAway_of_children
    (hsurv : Thm1560SlabRadiusForwardSurvivalStatement.{u} E)
    (htr : Thm1560SlabRadiusCompareSurvivingStatement.{u} E) :
    Thm1560SlabRadiusCompareAwayStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ ψ₁ Rad₁ hRad₁ σ hσ ψ₂ Rad₂ hRad₂ z hz r hr hrt hR₁
  have hI : R.times.OrdConnected := by rw [hZ.2.1]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by rw [hZ.2.1]; exact thm1560_nontrivial_Iic
  have hcompat := thm1560_compat hZ
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hnt : 0 < -(z.time : ℝ) := by linarith
  have hs0 := Real.sqrt_nonneg (-(z.time : ℝ))
  have hss := Real.sq_sqrt hnt.le
  have hsq : r / 2 < Real.sqrt (-(z.time : ℝ)) :=
    lt_of_not_ge fun h => by nlinarith
  have hm2 : r / 2 < min r (Real.sqrt (-(z.time : ℝ))) := lt_min (by linarith) hsq
  have hmr := min_le_left r (Real.sqrt (-(z.time : ℝ)))
  have hms := min_le_right r (Real.sqrt (-(z.time : ℝ)))
  set ρ : ℝ := (r / 2 + min r (Real.sqrt (-(z.time : ℝ)))) / 2 with hρ_def
  have hρ0 : 0 < ρ := by linarith
  have hρr : ρ < r := by linarith
  have hρs : ρ < Real.sqrt (-(z.time : ℝ)) := by linarith
  have hρt : (z.time : ℝ) + ρ ^ 2 < 0 := by nlinarith
  have hρ1 : ENNReal.ofReal ρ < Rad₁ z :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 hρr).trans_le hR₁
  let x : R.flow.regularPart := ⟨z, hz⟩
  have hS := hsurv Y Z hlim (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
    (isLimitRowSlabLimit_subseq hZ hκ) ψ₁ Rad₁ hRad₁ hI hIn hcompat x ρ hρ0 hρt hρ1
  have h2 := htr Y Z hlim φ R C hZ κ hκ ψ₁ Rad₁ hRad₁ σ hσ ψ₂ Rad₂ hRad₂ hI hIn hcompat x ρ
    hρ0 hρt hρ1 hS
  exact ((ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)).trans_le h2

end RicciFlow.Bamler.Structure
