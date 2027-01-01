/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar
import RicciFlow.Bamler.Structure.NoncollapsedRFLimit
import RicciFlow.MeasureTheory.WassersteinOne.Basic

/-! # Lemma 22.2: the worldline lemma (`Lem_LL_in_XX`), with source correction SC-1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 22.2 (`Lem_LL_in_XX`, TeX
l.7491–7506, proof l.7508–7527), after the definition of the `𝓛`-length (l.7480–7485). Consumer:
Claim 22.9(a) (`Cl_HK_no_drift`, l.7575–7586). ConeALE box `bamStruct_lemma_22_2_worldline`
(`the project notes`, §2.3 setting `NoncollapsedRFLimit`); this file freezes the
in-house version.

## Setting and readings

* The setting of `Thm1569Statement`: rows `Z : ℕ → LimitRow E Y` (pole entropy
  `𝒩_{p,T}(1) ≥ -Y`, so `Y₀ = Y`, `τ₀ = 1`), tolerances `εᵢ → 0`, an `𝔽`-limit `(φ, R, 𝓒)` over
  `I_∞ = (-∞, 0]` (`IsLimitRowSlabLimit`) with the window assumptions `Thm1569WindowSetting`.
  `n = dim E`. Only `T_∞ = ∞` is expressible, so the hypothesis `s + T_∞ > ε` is vacuous and the
  constants depend only on `E` (that is, `n`) and `Y` (`∀ Y, ∃ c C`).
* `ℛ` is the Ricci flow spacetime `lem222Spacetime hZ` of the regular part (Bamler II
  Thm 9.12(a), `IsHConcentrated.regularPartSpacetime`, `H = H_n` from the compactness bounds of
  `IsLimitRowSlabLimit`): the object Lane C calls `L.regSpacetime`. `R` is its `scalar`, `|·|_{g_s}`
  its `sliceVolume` (`lem222SliceVolume`, Lane C's `regSliceVolume`), `K` is
  `regularPartHeatKernel` (first argument the later point), `𝒩` is `limitPointedNash`.
* **Specialisation (as in the box).** `γ` is a `∂_𝔱`-worldline in `ℛ` on `[s, t]`
  (`IsWorldlineOn`, journal Def 9.3). Then `|γ'|_{ker d𝔱} = 0` and
  `𝓛_t(γ) = ∫₀^{t-s} √τ R(γ(t-τ)) dτ`. Also `t < 0`, as in the box (Lane C's limit is over the
  open `(-T_∞, 0)`).
* **SC-1 (confirmed).** The printed `x := γ(s)`, `y := γ(t)` are swapped: with them `K(x; y)` has
  its first argument earlier (`K = 0` there, so (22.3) would be false), `δ_y` and `ν_{x;s}` live
  on different slices in (22.4), and the proof's
  `∫_{B(y,r)} K(x;·) dg_s = ν_{x;s}(B(y, r)) ≥ 1/2` (l.7524–7526) integrates over a ball at time
  `s`. Corrected: `x = γ(t) ∈ 𝒳_t`, `y = γ(s) ∈ 𝒳_s`, (22.5) on `B(y, r) ∩ ℛ_s`.
* **Radicand.** (22.4)–(22.5) assume `0 ≤ 1 + 𝓛/(2√(t-s)) - 𝒩`; (22.3) is unconditional. In this
  setting the radicand is in fact `≥ 1` (`R ≥ 0` on `ℛ` and `𝒩 ≤ 0`, children below); the glue
  needs this, since the constant `C` cannot absorb the log-constant of (22.6) near radicand `0`.

## Refutation findings

* Sign and normalisation: `K(x;·) = (4πτ)^{-n/2} e^{-f}` and `𝒩 = ∫ f dν - n/2`
  (`limitPointedNash`), as in the source. Gaussian test, static `ℝⁿ`, `γ` constant: `R = 0`,
  `𝓛 = 0`, and `K(x; y) = (4π(t-s))^{-n/2}` exactly, so (22.3) holds with equality. `𝒩 = 0`,
  `d_{W₁}(δ_y, ν_{x;s}) = E|N(0, 2τ I)| ≤ √(2nτ)` and `|B(y, r)| = ω_n r^n`: (22.4), (22.5) hold.
* Constants: independent of `γ`, `s`, `t` (they come from Bamler HK Thm 7.2 through
  `Lem_limit_HK_bound`(a) and from Markov's inequality).
* **REVISE: (22.5) as printed is false.** The proof gives
  `|B(y, r) ∩ ℛ_s| ≥ c e^{𝒩} (t-s)^{n/2}`, which is `≥ c' e^{𝒩} r^n` only while the radicand is
  bounded. Counterexample to the printed form: the Bryant soliton (`n ≥ 3`, `R_max = 1`) as an
  `𝔽`-limit, `γ` the tip worldline. Then `R(γ) ≡ 1`, `𝓛 = (2/3)(t-s)^{3/2}`, the radicand is
  `≈ (t-s)/3`, `𝒩` stays bounded (its asymptotic shrinker is the cylinder), so `r ~ C(t-s)`, while
  `|B(tip, r)| ~ r^{(n+1)/2} ≪ r^n` as `s → -∞`. The frozen (22.5′) is the proved form
  `c e^{𝒩} (t-s)^{n/2}`. Claim 22.9(a) uses the lemma on a static limit (`R = 0`, `𝓛 = 0`,
  radicand `1 - 𝒩`), where the radicand is bounded and the printed form follows from (22.5′)
  (`lem222_printed_volume_of_radicand_le`).

## Shape differences with the box

* Setting (rows instead of `NoncollapsedRFLimit`; `T_∞ = ∞`; constants `∀ Y, ∃ c C`).
* (22.5′) replaces `r ^ n` by `(t-s)^{n/2}` (REVISE above).
* Everything else is the box's text with `L.regSpacetime ↦ lem222Spacetime hZ`,
  `L.nash t x ↦ limitPointedNash R.flow n ⟨t, x⟩`, `L.regSliceVolume ↦ lem222SliceVolume hZ`.

## Children and glue

* `Lem222KernelLowerStatement`: (22.3), Perelman's reduced-length bound passed to the limit;
* `Lem222HeatKernelUpperStatement`: (22.6), `Lem_limit_HK_bound`(a) with `𝒩_x`;
* `Lem222ScalarNonnegStatement`: `R ≥ 0` on `ℛ_{<0}`;
* `Lem222NashNonposStatement`: `𝒩_x(τ) ≤ 0`;
* `Lem222MassVolumeStatement`: the ball-volume step `ν_{x;s}(B) ≤ (sup_{B ∩ ℛ_s} K) |B ∩ ℛ_s|`.

`Lem_mass_ball_Var`'s role (`ν_{x;s}(B(y, r)) ≥ 1/2`, "possibly adjust `r`") is proved here by
Markov's inequality from (22.4) (`lem222_half_le_measure_ball`). `lem222_of_children` is the glue.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Markov's inequality for a Dirac `W₁` bound (the role of `Lem_mass_ball_Var`) -/

/-- If `d_{W₁}(δ_y, μ) ≤ r₀` with `r₀ > 0`, then `μ(B(y, 2r₀)) ≥ 1/2` (Markov's inequality for
`z ↦ d(y, z)`, whose `μ`-mean is `d_{W₁}(δ_y, μ)`). -/
theorem lem222_half_le_measure_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) (y : X) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h : ProbabilityMeasure.wassersteinOne (Measure.dirac y).toProbabilityMeasure μ ≤
      ENNReal.ofReal r₀) :
    ENNReal.ofReal (1 / 2) ≤ (μ : Measure X) (Metric.ball y (2 * r₀)) := by
  rw [ProbabilityMeasure.wassersteinOne_dirac] at h
  have hm : Measurable fun z : X => edist y z := (continuous_const.edist continuous_id).measurable
  set S := {z : X | ENNReal.ofReal (2 * r₀) ≤ edist y z}
  have hS : MeasurableSet S := measurableSet_le measurable_const hm
  have hmk : ENNReal.ofReal (2 * r₀) * (μ : Measure X) S ≤ ENNReal.ofReal r₀ :=
    (mul_meas_ge_le_lintegral₀ hm.aemeasurable _).trans h
  have h2 : (0 : ℝ) < 2 * r₀ := by positivity
  have hS2 : (μ : Measure X) S ≤ ENNReal.ofReal (1 / 2) := by
    have : (μ : Measure X) S ≤ ENNReal.ofReal r₀ / ENNReal.ofReal (2 * r₀) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using h2)) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      exact hmk
    rw [← ENNReal.ofReal_div_of_pos h2] at this
    convert this using 2
    field_simp
  have hsub : Sᶜ ⊆ Metric.ball y (2 * r₀) := by
    intro z hz
    have hz' : ¬ ENNReal.ofReal (2 * r₀) ≤ edist y z := hz
    rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal]
    exact not_le.1 hz'
  have hadd := measure_add_measure_compl (μ := (μ : Measure X)) hS
  rw [measure_univ] at hadd
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hc : ENNReal.ofReal (1 / 2) ≤ (μ : Measure X) Sᶜ := by
    have : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal (1 / 2) + (μ : Measure X) Sᶜ := by
      rw [hhalf, ← hadd]
      exact add_le_add hS2 le_rfl
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 this
  exact hc.trans (measure_mono hsub)

/-- **The printed (22.5) from (22.5′) on a bounded radicand.** If `0 ≤ ρ ≤ A` and
`r = C √ρ √τ`, then `(c / (C^n (√A)^n)) e^N r^n ≤ c e^N τ^{n/2}`; with (22.5′) this gives the
printed `|B(y, r) ∩ ℛ_s| ≥ c' e^{𝒩} r^n`, `c' = c / (C^n (√A)^n)`, whenever the radicand
`ρ = 1 + 𝓛/(2√(t-s)) - 𝒩` is at most `A` (e.g. `ρ = 1 - 𝒩 ≤ 1 + Y'` on a static limit, as in
Claim 22.9(a)). -/
theorem lem222_printed_volume_of_radicand_le {n : ℕ} {c C A ρ τ N : ℝ} (hc : 0 ≤ c)
    (hC : 0 < C) (hA : 0 < A) (hρA : ρ ≤ A) (hτ : 0 ≤ τ) :
    c / (C ^ n * Real.sqrt A ^ n) * Real.exp N * (C * Real.sqrt ρ * Real.sqrt τ) ^ n ≤
      c * Real.exp N * τ ^ ((n : ℝ) / 2) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hτn : τ ^ ((n : ℝ) / 2) = Real.sqrt τ ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ]
    ring_nf
  have hq : Real.sqrt ρ ^ n ≤ Real.sqrt A ^ n :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hρA) n
  have heq : c / (C ^ n * Real.sqrt A ^ n) * Real.exp N * (C * Real.sqrt ρ * Real.sqrt τ) ^ n =
      c * Real.exp N * Real.sqrt τ ^ n * (Real.sqrt ρ ^ n / Real.sqrt A ^ n) := by
    rw [mul_pow, mul_pow]
    field_simp
  rw [heq, hτn]
  exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hq (by positivity))

/-! ## The regular part of the limit -/

section Objects

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}

/-- **The regular part `ℛ` of the limit as a Ricci flow spacetime** (Bamler II, Thm 9.12(a)):
`IsHConcentrated.regularPartSpacetime`, with `H_n`-concentration from the compactness bounds of
`IsLimitRowSlabLimit` and `R.times = (-∞, 0]`. Its time function is `𝔱` and its atlas the
restricted regular charts. -/
def lem222Spacetime (hZ : IsLimitRowSlabLimit Z φ R 𝓒) :
    RicciFlow.Geometry.RicciFlowSpacetime R.times R.flow.regularPart :=
  (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated.regularPartSpacetime
    (by rw [hZ.2.1]; exact ordConnected_Iic)
    (by rw [hZ.2.1]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩)

/-- The time function of `lem222Spacetime` is `𝔱`. -/
theorem lem222Spacetime_time (hZ : IsLimitRowSlabLimit Z φ R 𝓒) (z : R.flow.regularPart) :
    (lem222Spacetime hZ).time z = ((z : R.flow.SpaceTime).time : ℝ) :=
  rfl

/-- **`|A ∩ ℛ_s|_{g_s}`** for a subset `A` of the slice `𝒳_s` (Lane C's `regSliceVolume`). -/
def lem222SliceVolume (hZ : IsLimitRowSlabLimit Z φ R 𝓒) (s : R.times)
    (A : Set (R.flow.Slice s)) : ℝ≥0∞ :=
  (lem222Spacetime hZ).sliceVolume s {z | ∃ y ∈ A, (z : R.flow.SpaceTime) = ⟨s, y⟩}

end Objects

/-! ## The frozen statement -/

variable (E) in
/-- **Bamler III, Lemma 22.2 (`Lem_LL_in_XX`, TeX l.7491), with SC-1, specialised to
`∂_𝔱`-worldlines, and with (22.5) in its proved form (22.5′).** For every `Y` there are
`c, C > 0` such that, for rows with entropy bound `Y` and tolerances `→ 0`, an `𝔽`-limit
`(φ, R, 𝓒)` over `(-∞, 0]` with the window assumptions, times `s < t < 0`, and a
`∂_𝔱`-worldline `γ` in `ℛ` on `[s, t]` from `y = γ(s) ∈ 𝒳_s` to `x = γ(t) ∈ 𝒳_t`, with
`𝓛 = ∫₀^{t-s} √τ R(γ(t-τ)) dτ`, `𝒩 = 𝒩_x(t-s)`, `r = C (1 + 𝓛/(2√(t-s)) - 𝒩)^{1/2} √(t-s)`:

* (22.3) `K(x; y) ≥ (4π(t-s))^{-n/2} exp(-𝓛/(2√(t-s)))`;
* if the radicand is `≥ 0`: (22.4) `d_{W₁}(δ_y, ν_{x;s}) ≤ r` and
  (22.5′) `|B(y, r) ∩ ℛ_s|_{g_s} ≥ c e^{𝒩} (t-s)^{n/2}`.

See the module docstring for the readings, SC-1 and the REVISE of (22.5). -/
def Lem222Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ Y : ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R 𝓒), Thm1569WindowSetting Z φ R 𝓒 →
    ∀ (s t : R.times) (hst : s < t), (t : ℝ) < 0 →
    ∀ (γ : ℝ → R.flow.regularPart) (x : R.flow.Slice t) (y : R.flow.Slice s),
      (lem222Spacetime hZ).IsWorldlineOn γ (Icc (s : ℝ) t) →
      ((γ t : R.flow.SpaceTime) = ⟨t, x⟩) → ((γ s : R.flow.SpaceTime) = ⟨s, y⟩) →
      let Λ := ∫ τ in (0 : ℝ)..((t : ℝ) - s),
        Real.sqrt τ * (lem222Spacetime hZ).scalar (γ ((t : ℝ) - τ))
      let N := limitPointedNash R.flow (Module.finrank ℝ E) ⟨t, x⟩ ((t : ℝ) - s)
      let r := C * Real.sqrt (1 + Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N) *
        Real.sqrt ((t : ℝ) - s)
      -- (22.3)
      (4 * Real.pi * ((t : ℝ) - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(Λ / (2 * Real.sqrt ((t : ℝ) - s)))) ≤
        R.flow.regularPartHeatKernel ⟨t, x⟩ ⟨s, y⟩ ∧
      -- radicand of `r`
      (0 ≤ 1 + Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N →
        -- (22.4)
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac y, inferInstance⟩ : ProbabilityMeasure (R.flow.Slice s))
            (R.flow.kernelProbability s t hst.le x) ≤ ENNReal.ofReal r ∧
        -- (22.5′), corrected (SC-1, REVISE): ball at time `s` about `y = γ(s)`
        ENNReal.ofReal (c * Real.exp N * ((t : ℝ) - s) ^ ((Module.finrank ℝ E : ℝ) / 2)) ≤
          lem222SliceVolume hZ s (Metric.ball y r))

/-! ## Children -/

variable (E) in
/-- **Child (22.3): Perelman's reduced-length bound, passed to the limit.** Source: proof of
Lemma 22.2, l.7509–7515, citing Perelman [9.5]. *Content:* `K(x; y) ≥ (4π(t-s))^{-n/2}
exp(-𝓛_t(γ)/(2√(t-s)))` for a `∂_𝔱`-worldline `γ` in `ℛ` from `y = γ(s)` to `x = γ(t)`.
*Why true:* on a smooth Ricci flow on a closed manifold, Perelman's Corollary 9.5 gives
`f ≤ ℓ` for `K = (4πτ)^{-n/2} e^{-f}`, i.e. `K(x; ·) ≥ (4πτ)^{-n/2} e^{-ℓ_x}` with the reduced
length `ℓ_x(y) ≤ 𝓛(β)/(2√τ)` for every curve `β` from `y` to `x`. Along any subsequence the
convergence is smooth on `ℛ = ℛ*` (Bamler II Thm 9.31, `Cor_RRstar_RR`) with maps `ψᵢ`; for large
`i`, `γ([s, t]) ⊂ Uᵢ`, `𝓛_t(ψᵢ ∘ γ) → 𝓛_t(γ)` (the curves converge in `C¹` and `Rᵢ → R`
locally uniformly), and `Kᵢ(ψᵢ x; ψᵢ y) → K(x; y)` (two-point kernel convergence on `ℛ`).
The `𝓛`-integrand is continuous on `[0, t-s]`, so the Bochner integral is the true one. -/
def Lem222KernelLowerStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R 𝓒), Thm1569WindowSetting Z φ R 𝓒 →
    ∀ (s t : R.times), s < t → (t : ℝ) < 0 →
    ∀ (γ : ℝ → R.flow.regularPart) (x : R.flow.Slice t) (y : R.flow.Slice s),
      (lem222Spacetime hZ).IsWorldlineOn γ (Icc (s : ℝ) t) →
      ((γ t : R.flow.SpaceTime) = ⟨t, x⟩) → ((γ s : R.flow.SpaceTime) = ⟨s, y⟩) →
      (4 * Real.pi * ((t : ℝ) - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-((∫ τ in (0 : ℝ)..((t : ℝ) - s),
            Real.sqrt τ * (lem222Spacetime hZ).scalar (γ ((t : ℝ) - τ))) /
              (2 * Real.sqrt ((t : ℝ) - s)))) ≤
        R.flow.regularPartHeatKernel ⟨t, x⟩ ⟨s, y⟩

variable (E) in
/-- **Child (22.6): the Gaussian heat kernel upper bound on the limit.** Source: proof of
Lemma 22.2, l.7517–7521, citing `Lem_limit_HK_bound`(a) (TeX l.4643–4647, "Moreover" clause).
*Content:* there is `C₁(n, Y)` with `K(x; y') ≤ C₁ (t-s)^{-n/2}
exp(-𝒩_x(t-s) - d²/(10(t-s)))` for `x ∈ 𝒳_t`, `t < 0`, `y' ∈ ℛ_s`, `s < t`, and every
`0 ≤ d ≤ d_{W₁}(δ_{y'}, ν_{x;s})`. *Why true:* Bamler HK Thm 7.2 on the rows (with `ε = 2`,
`8 + ε = 10`; the rows have `R ≥ -n/(2(σ + εᵢ⁻¹))`, so `R_min(t-s) → 0`), passed to the limit
as in `Lem_limit_HK_bound`(a) (`Thm_ConvImpliesStrict`, continuity of `K`), with
`lim 𝒩_{x'ᵢ}(t-s) = 𝒩_x(t-s)` (`Thm_NN_in_limit`(a); Bamler III Thm 2.10 for Ricci flow
limits) in place of `limsup`. Stating it for every `d ≤ d_{W₁}` avoids `toReal` of `∞`. -/
def Lem222HeatKernelUpperStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ Y : ℝ, ∃ C₁ : ℝ, 0 < C₁ ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))), IsLimitRowSlabLimit Z φ R 𝓒 → Thm1569WindowSetting Z φ R 𝓒 →
    ∀ (s t : R.times) (hst : s < t), (t : ℝ) < 0 →
    ∀ (x : R.flow.Slice t) (y' : R.flow.Slice s),
      (⟨s, y'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal d ≤ ProbabilityMeasure.wassersteinOne
        (⟨Measure.dirac y', inferInstance⟩ : ProbabilityMeasure (R.flow.Slice s))
        (R.flow.kernelProbability s t hst.le x) →
      R.flow.regularPartHeatKernel ⟨t, x⟩ ⟨s, y'⟩ ≤
        C₁ * ((t : ℝ) - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-limitPointedNash R.flow (Module.finrank ℝ E) ⟨t, x⟩ ((t : ℝ) - s) -
            d ^ 2 / (10 * ((t : ℝ) - s)))

variable (E) in
/-- **Child: `R ≥ 0` on `ℛ_{<0}`.** Source: standard; used implicitly in (22.4) (the radicand is
`≥ 1`). *Content:* `scalar z ≥ 0` for `z ∈ ℛ` with `𝔱(z) < 0`. *Why true:* the row at time
`σ` of its slab `[-εᵢ⁻¹, 0]` has `R ≥ -n/(2(σ + εᵢ⁻¹))` (maximum principle,
`∂_t R ≥ ΔR + (2/n)R²`), which tends to `0`; the convergence is smooth on `ℛ` (Bamler II
Thm 9.31), so `R ≥ 0` at every chart point, and `scalar` reads a chart. -/
def Lem222ScalarNonnegStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R 𝓒), Thm1569WindowSetting Z φ R 𝓒 →
    ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) < 0 →
      0 ≤ (lem222Spacetime hZ).scalar z

variable (E) in
/-- **Child: `𝒩_x(τ) ≤ 0`.** Source: standard (Bamler HK, `𝒩 ≤ 0`); used implicitly in (22.4).
*Content:* `limitPointedNash R.flow n x τ ≤ 0` for `x ∈ 𝒳_t`, `t < 0`, `τ > 0`. *Why true:* for
the rows `𝒩_{x'ᵢ,t'ᵢ}(τ) ≤ 0` (Bamler HK, Prop 5.2: `𝒩` is nonincreasing in `τ` with limit
`0` at `τ = 0`); by `Thm_NN_in_limit`(a) (Bamler III Thm 2.10 for Ricci flow limits) the intrinsic
`𝒩_x(τ)` is their limit for `(x'ᵢ, t'ᵢ) → x` within `𝓒`. (`f_x` is bounded below since `K` is
bounded above, and `∫ f_x dν ≤ n/2`, so the Bochner integral is the true one.) -/
def Lem222NashNonposStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))), IsLimitRowSlabLimit Z φ R 𝓒 → Thm1569WindowSetting Z φ R 𝓒 →
    ∀ (t : R.times) (x : R.flow.Slice t) (τ : ℝ), (t : ℝ) < 0 → 0 < τ →
      limitPointedNash R.flow (Module.finrank ℝ E) ⟨t, x⟩ τ ≤ 0

variable (E) in
/-- **Child: the ball-volume step.** Source: proof of Lemma 22.2, l.7524–7527
(`∫_{B(y,r)} K(x;·) dg_s = ν_{x;s}(B(y,r))`). *Content:* if `K(x; ·) ≤ M` on `B(z, ρ) ∩ ℛ_s`
then `ν_{x;s}(B(z, ρ)) ≤ M |B(z, ρ) ∩ ℛ_s|_{g_s}`. *Why true:* `ν_{x;s} = K(x;·) dg_s` on `ℛ_s`
(Bamler II Thm 9.12(f)) and `ν_{x;s}(𝒮_s) = 0` (Ricci flow limits, Bamler III Thm 2.4(b) via
Thm 2.14, from `ℛ = ℛ*` and the dimension bound). `B(z, ρ) ∩ ℛ_s` is open, so its `g_s`-volume is
exhausted by finitely many disjoint chart images of open sets (coordinate balls with null
boundaries), which is the supremum defining `sliceVolume`. -/
def Lem222MassVolumeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R 𝓒), Thm1569WindowSetting Z φ R 𝓒 →
    ∀ (s t : R.times) (hst : s < t), (t : ℝ) < 0 →
    ∀ (x : R.flow.Slice t) (z : R.flow.Slice s) (ρ M : ℝ), 0 ≤ M →
      (∀ y' ∈ Metric.ball z ρ, (⟨s, y'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        R.flow.regularPartHeatKernel ⟨t, x⟩ ⟨s, y'⟩ ≤ M) →
      (R.flow.kernelProbability s t hst.le x : Measure (R.flow.Slice s)) (Metric.ball z ρ) ≤
        ENNReal.ofReal M * lem222SliceVolume hZ s (Metric.ball z ρ)

/-! ## The glue -/

theorem lem222_of_children
    (hLow : Lem222KernelLowerStatement.{u} E) (hUp : Lem222HeatKernelUpperStatement.{u} E)
    (hR : Lem222ScalarNonnegStatement.{u} E) (hN : Lem222NashNonposStatement.{u} E)
    (hV : Lem222MassVolumeStatement.{u} E) : Lem222Statement.{u} E := by
  intro _ Y
  obtain ⟨C₁, hC₁, hUpY⟩ := hUp Y
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := ⟨_, rfl⟩
  have hP0 : 0 < P := hP ▸ Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max (Real.log (C₁ * P)) 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ le_max_right _ _
  have hlogA : Real.log (C₁ * P) ≤ A := hA ▸ le_max_left _ _
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = Real.sqrt (10 * A) := ⟨_, rfl⟩
  have hC₀0 : 0 < C₀ := hC₀ ▸ Real.sqrt_pos.2 (by linarith)
  refine ⟨1 / (2 * C₁), 2 * C₀, by positivity, by positivity, ?_⟩
  intro Z hlim φ R 𝓒 hZ hW s t hst ht γ x y hγ hγt hγs Λ N r
  have hst' : (s : ℝ) < t := hst
  have hτ : 0 < (t : ℝ) - s := sub_pos.2 hst'
  have hsτ : 0 < Real.sqrt ((t : ℝ) - s) := Real.sqrt_pos.2 hτ
  have hNdef : N = limitPointedNash R.flow (Module.finrank ℝ E) ⟨t, x⟩ ((t : ℝ) - s) := rfl
  have hreg : (⟨s, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    rw [← hγs]
    exact (γ s).2
  -- (22.3)
  have hlow : (4 * Real.pi * ((t : ℝ) - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(Λ / (2 * Real.sqrt ((t : ℝ) - s)))) ≤
        R.flow.regularPartHeatKernel ⟨t, x⟩ ⟨s, y⟩ :=
    hLow Y Z hlim φ R 𝓒 hZ hW s t hst ht γ x y hγ hγt hγs
  -- `𝓛 ≥ 0` and `𝒩 ≤ 0`
  have hΛ : 0 ≤ Λ := by
    apply intervalIntegral.integral_nonneg hτ.le
    intro u hu
    refine mul_nonneg (Real.sqrt_nonneg _) (hR Y Z hlim φ R 𝓒 hZ hW _ ?_)
    have hmem : (t : ℝ) - u ∈ Icc (s : ℝ) t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := hγ.time_eq hmem
    rw [lem222Spacetime_time] at h
    rw [h]
    linarith [hu.1]
  have hN0 : N ≤ 0 := hN Y Z hlim φ R 𝓒 hZ hW t x _ ht hτ
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    have : 0 ≤ Λ / (2 * Real.sqrt ((t : ℝ) - s)) := by positivity
    rw [hX]
    linarith
  refine ⟨hlow, fun _ => ?_⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = C₀ * Real.sqrt (1 + X) * Real.sqrt ((t : ℝ) - s) :=
    ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by
    rw [hr₀]
    exact mul_pos (mul_pos hC₀0 (Real.sqrt_pos.2 (by linarith))) hsτ
  have hr : r = 2 * r₀ := by
    have : r = 2 * C₀ * Real.sqrt (1 + Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N) *
        Real.sqrt ((t : ℝ) - s) := rfl
    rw [this, hr₀, hX]
    ring_nf
  -- the exponent split `(4πτ)^{-n/2} = P⁻¹ τ^{-n/2}`
  have hneg : -(Module.finrank ℝ E : ℝ) / 2 = -((Module.finrank ℝ E : ℝ) / 2) := neg_div _ _
  have hsplit : (4 * Real.pi * ((t : ℝ) - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      P⁻¹ * ((t : ℝ) - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hτ.le, hP, hneg, Real.rpow_neg (by positivity)]
  have hT0 : 0 < ((t : ℝ) - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) := Real.rpow_pos_of_pos hτ _
  -- (22.4): every `d ≤ d_{W₁}` is `≤ r₀`
  have hkey : ∀ d : ℝ, 0 ≤ d → ENNReal.ofReal d ≤ ProbabilityMeasure.wassersteinOne
      (⟨Measure.dirac y, inferInstance⟩ : ProbabilityMeasure (R.flow.Slice s))
      (R.flow.kernelProbability s t hst.le x) → d ≤ r₀ := by
    intro d hd hdW
    have hk := hUpY Z hlim φ R 𝓒 hZ hW s t hst ht x y hreg d hd hdW
    rw [← hNdef] at hk
    have h0 := hlow.trans hk
    rw [hsplit] at h0
    have h1 : ((t : ℝ) - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (P⁻¹ * Real.exp (-(Λ / (2 * Real.sqrt ((t : ℝ) - s))))) ≤
        ((t : ℝ) - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (C₁ * Real.exp (-N - d ^ 2 / (10 * ((t : ℝ) - s)))) := by
      calc _ = P⁻¹ * ((t : ℝ) - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-(Λ / (2 * Real.sqrt ((t : ℝ) - s)))) := by ring
        _ ≤ _ := h0
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_left h1 hT0
    rw [inv_mul_le_iff₀ hP0] at h2
    have h3 : Real.exp (d ^ 2 / (10 * ((t : ℝ) - s))) ≤ C₁ * P * Real.exp X := by
      calc Real.exp (d ^ 2 / (10 * ((t : ℝ) - s)))
          = Real.exp (-(Λ / (2 * Real.sqrt ((t : ℝ) - s)))) *
              Real.exp (Λ / (2 * Real.sqrt ((t : ℝ) - s)) + d ^ 2 / (10 * ((t : ℝ) - s))) := by
            rw [← Real.exp_add]
            ring_nf
        _ ≤ P * (C₁ * Real.exp (-N - d ^ 2 / (10 * ((t : ℝ) - s)))) *
              Real.exp (Λ / (2 * Real.sqrt ((t : ℝ) - s)) + d ^ 2 / (10 * ((t : ℝ) - s))) := by
            gcongr
        _ = C₁ * P * Real.exp X := by
            rw [mul_comm P, mul_assoc C₁, mul_comm _ P, mul_assoc, mul_assoc, ← Real.exp_add,
              hX]
            ring_nf
    have h4 := Real.log_le_log (Real.exp_pos _) h3
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h4
    have hAX : X ≤ A * X := le_mul_of_one_le_left hX0 hA1
    have h5 : d ^ 2 / (10 * ((t : ℝ) - s)) ≤ A * (1 + X) := by nlinarith
    rw [div_le_iff₀ (by positivity)] at h5
    have hr₀sq : r₀ ^ 2 = 10 * A * (1 + X) * ((t : ℝ) - s) := by
      rw [hr₀, hC₀, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
        Real.sq_sqrt hτ.le]
    have h6 : d ^ 2 ≤ r₀ ^ 2 := by rw [hr₀sq]; nlinarith
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd).symm
      _ ≤ Real.sqrt (r₀ ^ 2) := Real.sqrt_le_sqrt h6
      _ = r₀ := Real.sqrt_sq hr₀0.le
  have hW1 : ProbabilityMeasure.wassersteinOne
      (⟨Measure.dirac y, inferInstance⟩ : ProbabilityMeasure (R.flow.Slice s))
      (R.flow.kernelProbability s t hst.le x) ≤ ENNReal.ofReal r₀ := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨d, hd, hd1, hd2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcon
    have h1 := hkey d hd hd2.le
    have h2 := ((ENNReal.ofReal_lt_ofReal_iff' ).1 hd1).1
    linarith
  refine ⟨hW1.trans (ENNReal.ofReal_le_ofReal (by rw [hr]; linarith)), ?_⟩
  -- (22.5′): Markov, the ball-volume step and (22.6) at `d = 0`
  have hmass : ENNReal.ofReal (1 / 2) ≤
      (R.flow.kernelProbability s t hst.le x : Measure (R.flow.Slice s)) (Metric.ball y r) := by
    rw [hr]
    exact lem222_half_le_measure_ball _ y hr₀0 hW1
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = C₁ * ((t : ℝ) - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-N) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hvol := hV Y Z hlim φ R 𝓒 hZ hW s t hst ht x y r M hM0.le (fun y' _ hy' => by
    have hk := hUpY Z hlim φ R 𝓒 hZ hW s t hst ht x y' hy' 0 le_rfl (by simp)
    rw [← hNdef] at hk
    refine hk.trans (le_of_eq ?_)
    rw [hM]
    simp)
  have hcM : 1 / (2 * C₁) * Real.exp N * ((t : ℝ) - s) ^ ((Module.finrank ℝ E : ℝ) / 2) =
      1 / 2 / M := by
    rw [hM, hneg, Real.rpow_neg hτ.le, Real.exp_neg]
    have : 0 < ((t : ℝ) - s) ^ ((Module.finrank ℝ E : ℝ) / 2) := Real.rpow_pos_of_pos hτ _
    field_simp
  rw [hcM]
  have h6 : ENNReal.ofReal M * ENNReal.ofReal (1 / 2 / M) ≤
      ENNReal.ofReal M * lem222SliceVolume hZ s (Metric.ball y r) := by
    rw [← ENNReal.ofReal_mul hM0.le, mul_div_cancel₀ _ hM0.ne']
    exact hmass.trans hvol
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hM0).ne' ENNReal.ofReal_ne_top).1 h6

end RicciFlow.Bamler.Structure
