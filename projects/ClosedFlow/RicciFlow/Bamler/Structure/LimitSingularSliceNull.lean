/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicCoverNullity
import RicciFlow.Bamler.Structure.NoncollapsedFLimitPresentation
import RicciFlow.Bamler.MetricFlow.MeasureZeroSubsets
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! # Every singular slice of a noncollapsed limit has measure zero

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.4(b)
(`Thm_XX_reg_determines_XX_intro`, l.512–521, (b) at l.516): for every `t ∈ (-T_∞, 0)` the
slice `𝒮_t = 𝒮 ∩ 𝒳_t` has measure zero, in the sense of Bamler II, journal Definition 3.19
(pinned `Bamler.MetricFlow.IsMeasureZeroSubset`).

## Route

Bamler's own route (Theorem 15.28 = `Thm_SS_dimension_bound_limit`, l.4988–5001, proof of (b)
at l.5017): assertion (a), the Minkowski cover of `𝒮 ∩ P*(x_∞; A, -T)` by at most
`C r^{-n-2+Δ-ε}` neighbourhoods `P*(x'_i; r)` centred on `𝒮`, combined with
`Lem_nu_Pstar_bound` (l.4668–4673), slice mass `≤ C r^n`, gives slice mass
`≤ C r^{Δ-2-ε} → 0` at every fixed time once `Δ ≥ 3`. In the noncollapsed setting
`Δ = 4` (`Cor_working_ass_holds`, l.5997; used in this form at l.7360).

The a.e. statement `SingularNullAeBelowTop` of the bad-row limits (`Δ = 1`, l.5893) does not
transfer: its time integral `C r^{Δ-ε}` only controls almost every time. We found no valid
a.e.-to-every-time upgrade; the reproduction formula changes the later base point, not the
singular time.

## What is proved

* `sliceMass_singular_eq_zero_of_covers`: the setting-free core. For any metric flow over an
  interval and any conjugate heat flow `μ`, the pole-mass bound and the singular cover with
  `η < Δ - 2` at the time `t` give `μ_t(𝒮_t) = 0`. It is the pointwise half of the proved
  engine `radius_zero_local_nullity_of_sublevel_covers`, with the singular indicator radius
  and the band `[t, t]`.
* `isMeasureZeroSubset_singularSlice_of_covers`, `isMeasureZeroSubset_singularSlice_forall`:
  the same in the sense of Definition 3.19, at one time and at every time.
* `noncollapsedFLimit_singularSlice_isMeasureZeroSubset`: every slice of the singular part of a
  general noncollapsed `𝔽`-limit (`NoncollapsedFLimit`) has measure zero, over the two named
  children below. At the final time the conclusion is vacuous.

## Children

* `NoncollapsedPoleParabolicMassStatement E` (`Lem_nu_Pstar_bound`, l.4668–4673, for the pole
  measure).
* `NoncollapsedSingularCoverStatement E` (`Thm_SS_dimension_bound_limit`(a), l.4988–4995, with
  `Δ = 4`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal

attribute [local instance] Classical.propDecidable
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The local data at one time -/

section General

variable {I : Set ℝ}

/-- **Pole-measure form of `Lem_nu_Pstar_bound`** (l.4668–4673) at the time `t`: for every
earlier time `a` and margin `σ > 0` there is one constant `C` such that every parabolic
neighbourhood `P*(q; r)`, with `t(q) ≥ a + σ` and `r² ≤ σ / 4`, has `μ_t`-mass at most `C r^n`
in the slice at `t`. -/
def PoleParabolicMassBoundAt (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (n : ℕ)
    (t : I) : Prop :=
  ∀ a ∈ I, ∀ σ : ℝ, 0 < σ → ∃ Cmass : ℝ, 0 < Cmass ∧
    ∀ q : F.SpaceTime, a + σ ≤ (q.time : ℝ) → ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 →
      ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
        (μ.probability t : Measure (F.Slice t))
          {y | (⟨t, y⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} ≤
          ENNReal.ofReal (Cmass * (r : ℝ) ^ n)

/-- **`Thm_SS_dimension_bound_limit`(a)** (l.4988–4995) at the time `t`, with exponent `Δ`:
the singular slice at `t` is covered by countably many pieces `U A` (in the source, the sets
`P*(x_∞; A, -T)`), each lying above a time `a + σ`, and for small `r` the singular part of each
piece is covered by at most `C₀ r^{-n-2+Δ-η}` neighbourhoods `P*(q; r)` centred on it, for one
`η ∈ (0, Δ - 2)`. -/
def SingularSliceCoverAt (F : MetricFlow.{u} I) (n Δ : ℕ) (t : I) : Prop :=
  ∃ U : ℕ → Set F.SpaceTime,
    (∀ x : F.Slice t, (⟨t, x⟩ : F.SpaceTime) ∈ F.singularPart →
      ∃ A, (⟨t, x⟩ : F.SpaceTime) ∈ U A) ∧
    ∀ A, ∃ a σ r₀ C₀ η : ℝ, a ∈ I ∧ 0 < σ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ 0 < η ∧
      η < (Δ : ℝ) - 2 ∧ (∀ z ∈ U A, a + σ ≤ (z.time : ℝ)) ∧
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ F.singularPart ∩ U A ∧
          (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
          ∀ z ∈ U A, z ∈ F.singularPart →
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
              z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- The radius that vanishes on the singular part and is infinite elsewhere. -/
def singularIndicatorRadius (F : MetricFlow.{u} I) : F.SpaceTime → ℝ≥0∞ :=
  fun z => if z ∈ F.singularPart then 0 else ⊤

theorem singularIndicatorRadius_le_coe_iff (F : MetricFlow.{u} I) (z : F.SpaceTime)
    (r : ℝ≥0) : singularIndicatorRadius F z ≤ (r : ℝ≥0∞) ↔ z ∈ F.singularPart := by
  by_cases hz : z ∈ F.singularPart <;> simp [singularIndicatorRadius, hz]

theorem singularIndicatorRadius_eq_zero_iff (F : MetricFlow.{u} I) (z : F.SpaceTime) :
    singularIndicatorRadius F z = 0 ↔ z ∈ F.singularPart := by
  by_cases hz : z ∈ F.singularPart <;> simp [singularIndicatorRadius, hz]

/-! ## The core -/

/-- **The core of Theorem 15.28(b)** (l.5017) at one time: the pole-mass bound and the
singular cover with `η < Δ - 2` give `μ_t(𝒮_t) = 0`. -/
theorem sliceMass_singular_eq_zero_of_covers (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (hI : OrdConnected I) {n Δ : ℕ} (t : I) (hmass : PoleParabolicMassBoundAt F μ n t)
    (hcover : SingularSliceCoverAt F n Δ t) :
    (μ.probability t : Measure (F.Slice t))
      {x | (⟨t, x⟩ : F.SpaceTime) ∈ F.singularPart} = 0 := by
  obtain ⟨U, hUcov, hU⟩ := hcover
  have hpiece : ∀ A, (μ.probability t : Measure (F.Slice t))
      {y | (⟨t, y⟩ : F.SpaceTime) ∈ U A ∧
        singularIndicatorRadius F (⟨t, y⟩ : F.SpaceTime) = 0} = 0 := by
    intro A
    obtain ⟨a, σ, r₀, C₀, η, ha, hσ, hr₀, hC₀, hη, hηΔ, hUt, hc⟩ := hU A
    obtain ⟨Cmass, hCm, hm⟩ := hmass a ha σ hσ
    refine (radius_zero_local_nullity_of_sublevel_covers F μ (n := n) (Δ := Δ)
      (u := (t : ℝ)) (v := (t : ℝ)) hI ha hσ hr₀ hC₀ hCm hη (by linarith)
      (singularIndicatorRadius F) (U A) ?_ hUt ?_).2 hηΔ t ⟨le_rfl, le_rfl⟩
    · intro q hq s hs r hr
      obtain rfl : s = t := Subtype.ext (le_antisymm hs.2 hs.1)
      exact hm q (hUt q hq) r hr
    · intro r hr
      obtain ⟨c, hcsub, hcard, hcov⟩ := hc r hr
      refine ⟨c, ?_, hcard, ?_⟩
      · intro q hq
        exact ⟨(hcsub hq).2, (singularIndicatorRadius_le_coe_iff F q r).2 (hcsub hq).1⟩
      · intro z hz hR
        exact hcov z hz ((singularIndicatorRadius_le_coe_iff F z r).1 hR)
  refine measure_mono_null (t := ⋃ A, {y | (⟨t, y⟩ : F.SpaceTime) ∈ U A ∧
      singularIndicatorRadius F (⟨t, y⟩ : F.SpaceTime) = 0}) ?_ (measure_iUnion_null hpiece)
  intro x hx
  obtain ⟨A, hA⟩ := hUcov x hx
  exact mem_iUnion.2 ⟨A, hA, (singularIndicatorRadius_eq_zero_iff F _).2 hx⟩

/-- **Theorem 15.28(b) at one time**, Definition 3.19 form: if some time is later than `t`, the
pole-mass bound and the singular cover with `η < Δ - 2` at `t` make `𝒮_t` a set of measure
zero. -/
theorem isMeasureZeroSubset_singularSlice_of_covers (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (hI : OrdConnected I) {n Δ : ℕ} (t : I)
    (hmass : PoleParabolicMassBoundAt F μ n t) (hcover : SingularSliceCoverAt F n Δ t) :
    F.IsMeasureZeroSubset t {x | (⟨t, x⟩ : F.SpaceTime) ∈ F.singularPart} := by
  intro s hts y
  exact ((ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset μ hts _).1
    (sliceMass_singular_eq_zero_of_covers F μ hI t hmass hcover)) s hts y

/-- **Theorem 15.28(b) at every time**: if the pole-mass bound and the singular cover hold at
every time that has a later time, then every singular slice has measure zero. At a time with
no later time, Definition 3.19 is vacuous. -/
theorem isMeasureZeroSubset_singularSlice_forall (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (hI : OrdConnected I) {n Δ : ℕ}
    (hdata : ∀ t s : I, t < s →
      PoleParabolicMassBoundAt F μ n t ∧ SingularSliceCoverAt F n Δ t) (t : I) :
    F.IsMeasureZeroSubset t {x | (⟨t, x⟩ : F.SpaceTime) ∈ F.singularPart} := by
  intro s hts y
  obtain ⟨hmass, hcover⟩ := hdata t s hts
  exact isMeasureZeroSubset_singularSlice_of_covers F μ hI t hmass hcover s hts y

end General

/-! ## The noncollapsed `𝔽`-limit -/

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child (`Lem_nu_Pstar_bound`, l.4668–4673, for the pole measure).** On a noncollapsed
`𝔽`-limit, at every time `t` below the final time, the conjugate heat flow `ν_{x_∞;t}` of the
limit gives every `P*(q; r)` with `t(q) ≥ a + σ`, `r² ≤ σ / 4`, slice mass at most `C r^n`,
with `C` depending on `a`, `σ` and `t` only.

Why true: `ν_{x_∞;t}` has density bounded on `𝒳_t` for `t` below the final time
(`Lem_limit_HK_bound`, Paper I Gaussian upper bound), and `P*(q; r) ∩ 𝒳_t` has volume
`≤ C r^n` (Paper I, `HKPstarVolBound`, an upper volume bound that needs no noncollapsing).
The proved factory `exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point`
(`AllCenterLimitParabolicMass.lean`) is this bound on original-sequence limits; only the
translation to `ClosedPointedRicciSequence`, a tail reindexing and the Nash bound at the time
`t` (from `IsNoncollapsed` by monotonicity) are missing. At the final time the bound fails
(`ν_{x_∞;T} = δ_{x_∞}`), hence `t < T`. -/
def NoncollapsedPoleParabolicMassStatement : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ (L : NoncollapsedFLimit S) (t : L.limit.times), (t : ℝ) < S.time →
      PoleParabolicMassBoundAt L.limit.flow L.limit.conjugate (Module.finrank ℝ E) t

/-- **Child (`Thm_SS_dimension_bound_limit`(a), l.4988–4995, with `Δ = 4`).** On a
noncollapsed `𝔽`-limit, at every time `t` below the final time, the singular slice is covered
by countably many pieces, and the singular part of each piece by at most `C₀ r^{-n+2-η}`
neighbourhoods `P*(q; r)` centred on it, `0 < η < 2`.

Why true: Theorem 15.28(a) is Proposition `Prop_cover_sublevel_tdrrm` (l.4931–4935) with
`𝒮 ⊆ 𝒮* = {r̃_Rm = 0}`; its centres lie in `𝒮 ∩ P*(x_∞; A, -T)`. Assumption
`Aspt_working_ass` holds for `Δ = 4` (`Cor_working_ass_holds`, l.5997). The pieces are
`P*(x_∞; A, -T)`, `A ∈ ℕ`, for one `-T ≤ t` with `-T - σ` a limit time (the limit times are
left-open). The cover is intrinsic to `𝒮`, so the subsequence of Lemma `Lem_tdrrm` does not
change `L`. -/
def NoncollapsedSingularCoverStatement : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ (L : NoncollapsedFLimit S) (t : L.limit.times), (t : ℝ) < S.time →
      SingularSliceCoverAt L.limit.flow (Module.finrank ℝ E) 4 t

variable {E}

/-- **Theorem 2.4(b) for a general noncollapsed `𝔽`-limit** (l.516, via Theorem 15.28(b),
l.4991, and `Δ = 4`): every slice `𝒮_t` of the singular part has measure zero, at every limit
time (vacuously at the final time). Closed over the two named children. -/
theorem noncollapsedFLimit_singularSlice_isMeasureZeroSubset
    (hmass : NoncollapsedPoleParabolicMassStatement.{u} E)
    (hcover : NoncollapsedSingularCoverStatement.{u} E)
    (S : ClosedPointedRicciSequence.{u} E) {τ₀ Y₀ : ℝ} (hS : S.IsNoncollapsed τ₀ Y₀)
    (L : NoncollapsedFLimit S) (t : L.limit.times) :
    L.limit.flow.IsMeasureZeroSubset t
      {x | (⟨t, x⟩ : L.limit.flow.SpaceTime) ∈ L.limit.flow.singularPart} := by
  refine isMeasureZeroSubset_singularSlice_forall L.limit.flow L.limit.conjugate
    (L.ordConnected none) (n := Module.finrank ℝ E) (Δ := 4) ?_ t
  intro t' s hts
  have hsT : (s : ℝ) ≤ S.time := L.times_greatest.2 (L.limit.subset s.2)
  have htT : (t' : ℝ) < S.time := lt_of_lt_of_le hts hsT
  exact ⟨hmass S τ₀ Y₀ hS L t' htT, hcover S τ₀ Y₀ hS L t' htT⟩

end RicciFlow.Bamler.Structure
