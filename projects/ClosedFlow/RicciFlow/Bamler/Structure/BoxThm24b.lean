/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitSingularSliceNull
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001

/-! # Bamler III, Theorem 2.4(b) in the setting of Subsection 2.3, closed over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.4(b)
(`Thm_XX_reg_determines_XX_intro`, l.512–521, (b) at l.516), in the setting of Subsection 2.3
(`Thm_more_general_F_limit`, l.666–671): for every `t ∈ (-T_∞, 0)` the slice `𝒮_t` of the
singular part has measure zero (journal Definition 3.19, `IsMeasureZeroSubset`).

## Route

Bamler's proof of Theorem 15.28(b) (l.5017): the Minkowski cover of Theorem 15.28(a) with
`ε < Δ - 2` and the pole mass bound `Lem_nu_Pstar_bound` (l.4668–4673) give
`μ_{∞,t}(𝒮_t ∩ P*) ≤ C r^{Δ-2-ε} → 0`. The working assumption holds with `Δ = 4` in the
noncollapsed setting (`Cor_working_ass_holds`, l.5997); only `Δ = 3` is used here.

The core is generalised from `𝒮` to an arbitrary set `B` of space-time points
(`sliceMass_eq_zero_of_setCovers`), so that the same engine also serves `𝒮* = 𝒳 ∖ ℛ*`
(`Box210NullEvery.lean`).

## Children (statements only)

* `NoncollapsedRFLimitPoleMassStatement` (`Lem_nu_Pstar_bound` for `μ_∞`);
* `NoncollapsedRFLimitSingularCoverStatement` (Theorem 15.28(a) for `𝒮`, `Δ = 3`).

## Why not the `LimitRow` route

Lane A's Theorem 15.28 lives on `IsLimitRowSlabLimit` limits over `(-∞, 0]`, reached from `L`
only by the row bridge for `T_∞ = ∞` (`NoncollapsedRFLimitRowBridgeStatement`); for finite
`T_∞` the bridge is over `IsLimitRowSlabLimitOn`, where 15.28 is not stated. Moreover
`Thm1528NullSliceEveryStatement` takes the radius `r̃` (`IsThm1528Radius`) as a hypothesis
along the fixed `φ`; `Lem_tdrrm` (l.4741) gives it only after passing to a further
subsequence, which changes `φ` and the correspondence. The setting-free children below avoid
both issues and hold for every `T_∞`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal

attribute [local instance] Classical.propDecidable
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The core for an arbitrary set -/

section General

variable {I : Set ℝ}

/-- **The cover of Theorem 15.28(a) for a set `B`** at the time `t`, with exponent `Δ`: as
`SingularSliceCoverAt`, with `B` in place of the singular part. -/
def SetSliceCoverAt (F : MetricFlow.{u} I) (B : Set F.SpaceTime) (n Δ : ℕ) (t : I) : Prop :=
  ∃ U : ℕ → Set F.SpaceTime,
    (∀ x : F.Slice t, (⟨t, x⟩ : F.SpaceTime) ∈ B → ∃ A, (⟨t, x⟩ : F.SpaceTime) ∈ U A) ∧
    ∀ A, ∃ a σ r₀ C₀ η : ℝ, a ∈ I ∧ 0 < σ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ 0 < η ∧
      η < (Δ : ℝ) - 2 ∧ (∀ z ∈ U A, a + σ ≤ (z.time : ℝ)) ∧
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ B ∩ U A ∧
          (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
          ∀ z ∈ U A, z ∈ B →
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
              z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- The radius that vanishes on `B` and is infinite elsewhere. -/
def setIndicatorRadius {F : MetricFlow.{u} I} (B : Set F.SpaceTime) : F.SpaceTime → ℝ≥0∞ :=
  fun z => if z ∈ B then 0 else ⊤

theorem setIndicatorRadius_le_coe_iff {F : MetricFlow.{u} I} (B : Set F.SpaceTime)
    (z : F.SpaceTime) (r : ℝ≥0) : setIndicatorRadius B z ≤ (r : ℝ≥0∞) ↔ z ∈ B := by
  by_cases hz : z ∈ B <;> simp [setIndicatorRadius, hz]

theorem setIndicatorRadius_eq_zero_iff {F : MetricFlow.{u} I} (B : Set F.SpaceTime)
    (z : F.SpaceTime) : setIndicatorRadius B z = 0 ↔ z ∈ B := by
  by_cases hz : z ∈ B <;> simp [setIndicatorRadius, hz]

/-- **The core of Theorem 15.28(b) for a set `B`** (l.5017): the pole-mass bound and the cover
of `B` with `η < Δ - 2` at the time `t` give `μ_t(B_t) = 0`. -/
theorem sliceMass_eq_zero_of_setCovers (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (hI : OrdConnected I) (B : Set F.SpaceTime) {n Δ : ℕ} (t : I)
    (hmass : PoleParabolicMassBoundAt F μ n t) (hcover : SetSliceCoverAt F B n Δ t) :
    (μ.probability t : Measure (F.Slice t)) {x | (⟨t, x⟩ : F.SpaceTime) ∈ B} = 0 := by
  obtain ⟨U, hUcov, hU⟩ := hcover
  have hpiece : ∀ A, (μ.probability t : Measure (F.Slice t))
      {y | (⟨t, y⟩ : F.SpaceTime) ∈ U A ∧
        setIndicatorRadius B (⟨t, y⟩ : F.SpaceTime) = 0} = 0 := by
    intro A
    obtain ⟨a, σ, r₀, C₀, η, ha, hσ, hr₀, hC₀, hη, hηΔ, hUt, hc⟩ := hU A
    obtain ⟨Cmass, hCm, hm⟩ := hmass a ha σ hσ
    refine (radius_zero_local_nullity_of_sublevel_covers F μ (n := n) (Δ := Δ)
      (u := (t : ℝ)) (v := (t : ℝ)) hI ha hσ hr₀ hC₀ hCm hη (by linarith)
      (setIndicatorRadius B) (U A) ?_ hUt ?_).2 hηΔ t ⟨le_rfl, le_rfl⟩
    · intro q hq s hs r hr
      obtain rfl : s = t := Subtype.ext (le_antisymm hs.2 hs.1)
      exact hm q (hUt q hq) r hr
    · intro r hr
      obtain ⟨c, hcsub, hcard, hcov⟩ := hc r hr
      refine ⟨c, ?_, hcard, ?_⟩
      · intro q hq
        exact ⟨(hcsub hq).2, (setIndicatorRadius_le_coe_iff B q r).2 (hcsub hq).1⟩
      · intro z hz hR
        exact hcov z hz ((setIndicatorRadius_le_coe_iff B z r).1 hR)
  refine measure_mono_null (t := ⋃ A, {y | (⟨t, y⟩ : F.SpaceTime) ∈ U A ∧
      setIndicatorRadius B (⟨t, y⟩ : F.SpaceTime) = 0}) ?_ (measure_iUnion_null hpiece)
  intro x hx
  obtain ⟨A, hA⟩ := hUcov x hx
  exact mem_iUnion.2 ⟨A, hA, (setIndicatorRadius_eq_zero_iff B _).2 hx⟩

/-- **Theorem 15.28(b) for a set `B` at one time**, Definition 3.19 form. -/
theorem isMeasureZeroSubset_of_setCovers (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (hI : OrdConnected I) (B : Set F.SpaceTime) {n Δ : ℕ} (t : I)
    (hmass : PoleParabolicMassBoundAt F μ n t) (hcover : SetSliceCoverAt F B n Δ t) :
    F.IsMeasureZeroSubset t {x | (⟨t, x⟩ : F.SpaceTime) ∈ B} := by
  intro s hts y
  exact ((ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset μ hts _).1
    (sliceMass_eq_zero_of_setCovers F μ hI B t hmass hcover)) s hts y

end General

/-! ## The children -/

/-- **Child: `Lem_nu_Pstar_bound` (l.4668–4673) for `μ_∞` in the Subsection 2.3 setting.** At
every limit time `t ∈ (-T_∞, 0)`, for every earlier time `a` and margin `σ > 0`, one constant
`C` bounds the `μ_{∞,t}`-mass of the slice at `t` of every `P*(q; r)` with `t(q) ≥ a + σ`,
`r² ≤ σ / 4`, by `C r^n`.

*Why true.* Extend the limit by `𝒳_0 = {x_max}`, `ν_{x_max;t} = μ_{∞,t}` (l.647–648); then
`μ_{∞,t} = ν_{x_max;t}` with `t < 0`, whose density is bounded on `𝒳_t` by the Gaussian upper
bound of Bamler I passed to the limit (`Lem_limit_HK_bound`; the bound `K ≤ C |t|^{-n/2}` needs
only the noncollapsing (2.13)), and `P*(q; r) ∩ 𝒳_t` has volume `≤ C r^n` (Bamler I,
`HKPstarVolBound`). If `t ∉ [t(q) - r², t(q) + r²]` the slice is empty. The sibling for
`NoncollapsedFLimit` is `NoncollapsedPoleParabolicMassStatement`. -/
def NoncollapsedRFLimitPoleMassStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times), PoleParabolicMassBoundAt L.flow L.limit.conjugate n t

/-- **Child: Theorem 15.28(a) (`Thm_SS_dimension_bound_limit`, l.4988–4995) for `𝒮`, `Δ = 3`,
in the Subsection 2.3 setting.** At every limit time, the singular slice is covered by
countably many pieces, and the singular part of each piece by at most `C₀ r^{-n+1-η}`
neighbourhoods `P*(q; r)` centred on it, `0 < η < 1`.

*Why true.* Theorem 15.28(a) holds with `Δ = 4` (`Cor_working_ass_holds`, l.5997, from the
noncollapsing (2.13)) and transfers to Subsection 2.3 by `Thm_more_general_F_limit`; the
pieces are `P*(x_max; A, -T)`, `A ∈ ℕ`, `-T < t` (the times are left-open), and the centres lie
in `𝒮` (`𝒮 ⊆ 𝒮*`, Lemma `Lem_tdrrm`(b)). The cover is intrinsic to `𝒮`, so the subsequence
of `Lem_tdrrm` is harmless. Exponent `Δ = 4`, `η' ∈ (0, 2)` implies `Δ = 3`, `η ∈ (0, 1)` for
`r ≤ 1`, as `r^{-n+2-η'} ≤ r^{-n+1-η}`. -/
def NoncollapsedRFLimitSingularCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times), SingularSliceCoverAt L.flow n 3 t

/-! ## The box -/

/-- **Bamler III, Theorem 2.4(b) in the Subsection 2.3 setting, closed over its children.** -/
theorem bamStruct_thm_2_4b_of_children (hmass : NoncollapsedRFLimitPoleMassStatement)
    (hcover : NoncollapsedRFLimitSingularCoverStatement) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement := by
  intro n _ Y₀ τ₀ Tinf L t
  exact isMeasureZeroSubset_singularSlice_of_covers L.flow L.limit.conjugate L.ordConnected t
    (hmass L t) (hcover L t)

end RicciFlow.Bamler.Structure
