/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Elementary steps from projected heights to surface area estimates

Source: the Differential Geometry Stacks Project, page
`/geometric-measure-theory/height-transfer.html` (Chapter 12, §11, "From projected heights to
surface area estimates"). This file checks the elementary measure-theoretic steps of that page.
The geometric inputs (the projection formula, the integrated projection error, the higher power
estimate and the harmonic limit lemma) are not proved here; where a step uses one of them, the
statement below takes its conclusion as an explicit hypothesis.

* The cancellation trap (section `#trap`). Over the base interval `[0, 1]` put a sheet at height `0`
  and, over `[0, s]`, two more sheets at heights `a` and `-a`. The sum of the heights is `0` at
  every base point (`trap_height_sum`), while the integral of the sum of the squared heights is
  `2 s a²` (`trap_squared_integral`). With `a = 1 / √s` it equals `2` for every `s ∈ (0, 1]`
  (`trap_squared_integral_rescaled`), so convergence of the sum says nothing about the squares.
* The count estimate (item `#exceptional-proof`). If the count `N` is integer valued almost
  everywhere and `|N - 1|` is integrable, then `μ {N ≠ 1} ≤ ∫ |N - 1| dμ`
  (`measureReal_ne_one_le_integral`). Integer values are needed: for a Dirac mass and the
  constant `N ≡ 1.01` the inequality fails (checked in the checks file). Since
  `N ≤ 1 + |N - 1|` (section `#statement`, after that item), for `A ⊆ D` we get
  `∫_A N ≤ |A| + ∫_D |N - 1|` (`setIntegral_le_measureReal_add`).
* The mass split (section `#statement`, after item `#exceptional-proof`). Writing
  `1 = J + (1 - J)` and using `1 - J ≥ 0` on `C` gives
  `ν(C_A) ≤ ∫_{C_A} J dν + ∫_C (1 - J) dν` for `C_A ⊆ C`, `ν(C) < ∞`
  (`measureReal_le_setIntegral_add_setIntegral_one_sub`). Combined with the projection formula,
  taken as the hypothesis `∫_{C_A} J dν ≤ ∫_A N dμ`, this gives
  `ν(C_A) ≤ |A| + ∫_D |N - 1| + ∫_C (1 - J) dν`
  (`measureReal_le_measureReal_add_count_add_defect`), which is the bound of figure `#theorem`
  before its last term is estimated. The further bound `∫_C (1 - J) dν ≤ C₀ E²` comes from the
  integrated projection error and is not proved here. The page explains (item `#vertical-area`;
  not proved here) why the `(1 - J)` term cannot be dropped: a vertical segment has positive
  length over a base null set.
* The component step (section `#proof`): if `v ∈ ℝᵏ` has `‖v‖ > ε ≥ 0`, then some component has
  `|vᵢ| > ε / √k` (`exists_lt_abs_apply`).
* The squared error (section `#square`): `‖w - v‖² ≤ 2‖w‖² + 2‖v‖²` (`norm_sub_sq_le`), and the
  limit algebra: if `X_j ≥ 0` and, for every `ε > 0`, eventually
  `X_j ≤ ε² M + C F_j(ε)^{1/m} + 2 V² F_j(ε)` with `F_j(ε) → 0`, then `X_j → 0`
  (`tendsto_zero_of_three_term_bound`). That the integral of the squared error satisfies such a
  bound uses the higher power estimate and is not proved here.
-/

namespace RicciFlow.MeasureTheory.HeightTransferCount

open _root_.MeasureTheory Filter Topology

/-- The cancellation trap, pointwise: over a base point `x`, the sheet at height `0` and the two
extra sheets at heights `a` and `-a` (present only when `x ≤ s`; an absent sheet contributes `0`)
have height sum `0`. -/
theorem trap_height_sum (s a x : ℝ) :
    (0 : ℝ) + (if x ≤ s then a else 0) + (if x ≤ s then -a else 0) = 0 := by
  split_ifs <;> ring

/-- The cancellation trap, squared: if the two extra sheets at heights `a` and `-a` lie over the
fraction `[0, s]` of the base `[0, 1]` (`0 ≤ s ≤ 1`), the integral over the base of the sum of
the squared heights is `2 s a²`. Both hypotheses on `s` are needed: the left side is
`2 a² · |[0, 1] ∩ (-∞, s]|`. -/
theorem trap_squared_integral (s a : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      ((0 : ℝ) ^ 2 + (if x ≤ s then a else 0) ^ 2 + (if x ≤ s then -a else 0) ^ 2))
      = 2 * s * a ^ 2 := by
  have hfun : (fun x : ℝ => (0 : ℝ) ^ 2 + (if x ≤ s then a else 0) ^ 2
      + (if x ≤ s then -a else 0) ^ 2) = (Set.Iic s).indicator (fun _ => 2 * a ^ 2) := by
    funext x
    by_cases hx : x ≤ s
    · simp only [Set.indicator_apply, Set.mem_Iic, hx, ↓reduceIte]; ring
    · simp only [Set.indicator_apply, Set.mem_Iic, hx, ↓reduceIte]; norm_num
  have hset : Set.Iic s ∩ Set.Ioc 0 1 = Set.Ioc 0 s :=
    Set.ext fun x => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs1⟩⟩
  rw [hfun, intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, setIntegral_const, hset,
    Real.volume_real_Ioc_of_le hs0, smul_eq_mul]
  ring

/-- The cancellation trap with heights `±1/√s` over the fraction `s ∈ (0, 1]`: the integral of
the sum of the squared heights is `2` however small `s` is, while the height sum is `0`. -/
theorem trap_squared_integral_rescaled (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      ((0 : ℝ) ^ 2 + (if x ≤ s then 1 / Real.sqrt s else 0) ^ 2
        + (if x ≤ s then -(1 / Real.sqrt s) else 0) ^ 2)) = 2 := by
  rw [trap_squared_integral s _ hs0.le hs1, div_pow, Real.sq_sqrt hs0.le]
  field_simp

/-- The integral count estimate. Let `N` be a measurable real function (the sheet count) that
is integer valued `μ`-almost everywhere, with `|N - 1|` integrable. Then the set where the count
is not one has measure at most `∫ |N - 1| dμ`: at an integer `n ≠ 1` one has `|n - 1| ≥ 1`.
The page's estimate `|B_j| ≤ ∫_D |N_j - 1|` over the base `D` is the case of `μ` restricted
to `D`.
-/
theorem measureReal_ne_one_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N : α → ℝ} (hN : Measurable N) (hZ : ∀ᵐ x ∂μ, N x ∈ Set.range ((↑) : ℤ → ℝ))
    (hint : Integrable (fun x => |N x - 1|) μ) :
    μ.real {x | N x ≠ 1} ≤ ∫ x, |N x - 1| ∂μ := by
  have hS : MeasurableSet {x | N x ≠ 1} := (hN (measurableSet_singleton 1)).compl
  rw [← integral_indicator_one hS]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) hint ?_
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · filter_upwards [hZ] with x hx
    obtain ⟨n, hn⟩ := hx
    by_cases h1 : N x = 1
    · simp [h1]
    · rw [Set.indicator_of_mem (show x ∈ {x | N x ≠ 1} from h1), Pi.one_apply, ← hn]
      rw [← hn] at h1
      have hne : n - 1 ≠ 0 := fun h => h1 (by rw [show n = 1 by omega]; simp)
      have h2 : (1 : ℝ) ≤ ((|n - 1| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hne
      simpa [Int.cast_abs] using h2

/-- The count integral over a subset. For `A ⊆ D` and `|N - 1|` integrable on `D`,
`∫_A N dμ ≤ μ(A) + ∫_D |N - 1| dμ`, from `N ≤ 1 + |N - 1|` and `|N - 1| ≥ 0`. (If `N` is not
integrable on `A`, the left side is `0` by Lean's convention; otherwise `μ(A) < ∞` follows from
the integrability of `N` and of `N - 1` on `A`.) -/
theorem setIntegral_le_measureReal_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N : α → ℝ} {A D : Set α} (hAD : A ⊆ D) (hND : IntegrableOn (fun x => |N x - 1|) D μ) :
    (∫ x in A, N x ∂μ) ≤ μ.real A + ∫ x in D, |N x - 1| ∂μ := by
  have hD0 : 0 ≤ ∫ x in D, |N x - 1| ∂μ := integral_nonneg fun _ => abs_nonneg _
  by_cases hNA : IntegrableOn N A μ
  swap
  · rw [integral_undef hNA]; exact add_nonneg measureReal_nonneg hD0
  have hA1 : IntegrableOn (fun x => |N x - 1|) A μ := hND.mono_set hAD
  have hsub : IntegrableOn (fun x => N x - 1) A μ :=
    Integrable.mono' hA1 (hNA.aestronglyMeasurable.sub aestronglyMeasurable_const)
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).le)
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) A μ :=
    (hNA.sub hsub).congr (Eventually.of_forall fun x => by simp)
  calc (∫ x in A, N x ∂μ) ≤ ∫ x in A, (1 + |N x - 1|) ∂μ :=
        setIntegral_mono hNA (h1.add hA1) fun x => by linarith [le_abs_self (N x - 1)]
    _ = μ.real A + ∫ x in A, |N x - 1| ∂μ := by
        rw [integral_add h1 hA1, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ μ.real A + ∫ x in D, |N x - 1| ∂μ := by
        have := setIntegral_mono_set hND (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall hAD)
        linarith

/-- The mass split. For a measurable set `C` of finite `ν`-measure, `C_A ⊆ C`, and a function
`J` (the projection Jacobian) integrable on `C` with `J ≤ 1` on `C`:
`ν(C_A) = ∫_{C_A} J dν + ∫_{C_A} (1 - J) dν ≤ ∫_{C_A} J dν + ∫_C (1 - J) dν`.
The bound `J ≤ 1` makes `1 - J ≥ 0`, which allows enlarging the domain; `J ≥ 0` is not needed. -/
theorem measureReal_le_setIntegral_add_setIntegral_one_sub {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {J : β → ℝ} {C CA : Set β} (hC : MeasurableSet C) (hCfin : ν C ≠ ⊤)
    (hCA : CA ⊆ C) (hJ : IntegrableOn J C ν) (hJ1 : ∀ x ∈ C, J x ≤ 1) :
    ν.real CA ≤ (∫ x in CA, J x ∂ν) + ∫ x in C, (1 - J x) ∂ν := by
  have hCAfin : ν CA ≠ ⊤ := ne_top_of_le_ne_top hCfin (measure_mono hCA)
  have hJA : IntegrableOn J CA ν := hJ.mono_set hCA
  have h1C : IntegrableOn (fun _ => (1 : ℝ)) C ν := integrableOn_const hCfin
  have h1A : IntegrableOn (fun _ => (1 : ℝ)) CA ν := integrableOn_const hCAfin
  have hsplit : ν.real CA = (∫ x in CA, J x ∂ν) + ∫ x in CA, (1 - J x) ∂ν := by
    rw [integral_sub h1A hJA, setIntegral_const, smul_eq_mul, mul_one]; ring
  have hmono : (∫ x in CA, (1 - J x) ∂ν) ≤ ∫ x in C, (1 - J x) ∂ν :=
    setIntegral_mono_set (h1C.sub hJ)
      (ae_restrict_of_forall_mem hC fun x hx => sub_nonneg.mpr (hJ1 x hx))
      (Eventually.of_forall hCA)
  linarith

/-- The mass bound of the page with the projection formula as a hypothesis. Let `μ` be the base
measure, `A ⊆ D` base sets, `N` the count with `|N - 1|` integrable on `D`; let `ν` be the
surface measure, `C` a measurable set of finite `ν`-measure, `C_A ⊆ C`, and `J ≤ 1` on `C`
integrable on `C`. If `∫_{C_A} J dν ≤ ∫_A N dμ` (the projection formula; not proved here), then
`ν(C_A) ≤ μ(A) + ∫_D |N - 1| dμ + ∫_C (1 - J) dν`. The page then bounds the last term by
`C₀ E²` (not proved here). -/
theorem measureReal_le_measureReal_add_count_add_defect {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {N : α → ℝ} {J : β → ℝ}
    {A D : Set α} {C CA : Set β} (hAD : A ⊆ D) (hND : IntegrableOn (fun x => |N x - 1|) D μ)
    (hC : MeasurableSet C) (hCfin : ν C ≠ ⊤) (hCA : CA ⊆ C) (hJ : IntegrableOn J C ν)
    (hJ1 : ∀ x ∈ C, J x ≤ 1)
    (hproj : (∫ x in CA, J x ∂ν) ≤ ∫ y in A, N y ∂μ) :
    ν.real CA ≤ μ.real A + (∫ y in D, |N y - 1| ∂μ) + ∫ x in C, (1 - J x) ∂ν := by
  have h1 := measureReal_le_setIntegral_add_setIntegral_one_sub hC hCfin hCA hJ hJ1
  have h2 := setIntegral_le_measureReal_add (μ := μ) (N := N) hAD hND
  linarith

/-- The component step. If a vector `v ∈ ℝᵏ` has Euclidean norm `‖v‖ > ε` with `ε ≥ 0`, then
some component satisfies `|vᵢ| > ε / √k`: otherwise `‖v‖² = ∑ vᵢ² ≤ k (ε / √k)² = ε²`.
(`ε ≥ 0` excludes `k = 0`, where there is no component.) -/
theorem exists_lt_abs_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 ≤ ε)
    (hv : ε < ‖v‖) : ∃ i, ε / Real.sqrt k < |v i| := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have hsq : ‖v‖ ^ 2 ≤ ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin k, (ε / Real.sqrt k) ^ 2 := by
          gcongr with i
          rw [Real.norm_eq_abs]; exact h i
      _ = (k : ℝ) * (ε / Real.sqrt k) ^ 2 := by simp
      _ ≤ ε ^ 2 := by
          rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk; simp only [Nat.cast_zero, zero_mul]; positivity
          · have hk' : (k : ℝ) ≠ 0 := by positivity
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
            exact le_of_eq (by field_simp)
  nlinarith [mul_lt_mul'' hv hv hε hε]

/-- The pointwise squared-error split `‖w - v‖² ≤ 2‖w‖² + 2‖v‖²`, from the triangle inequality
and `(a + b)² ≤ 2a² + 2b²`. -/
theorem norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (w v : E) :
    ‖w - v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le w v
  have h2 := mul_le_mul h h (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg (‖w‖ - ‖v‖)]

/-- The limit algebra of the squared error. Let `X_j ≥ 0` (the integral of the squared error),
and suppose that for every `ε > 0`, for all large `j`,
`X_j ≤ ε² M + C F_j(ε)^{1/m} + 2 V² F_j(ε)`, where `F_j(ε) → 0` as `j → ∞` (the mass of the set
where the error exceeds `ε`) and `m ≥ 1`. Then `X_j → 0`. Here `M` bounds the mass, `C` is the
higher power constant and `V` bounds `|v|`; no sign conditions on `M`, `C`, `V` are needed. -/
theorem tendsto_zero_of_three_term_bound (X : ℕ → ℝ) (F : ℝ → ℕ → ℝ) (M C V : ℝ) (m : ℕ)
    (hm : 0 < m) (hX : ∀ j, 0 ≤ X j) (hF : ∀ ε > 0, Tendsto (F ε) atTop (𝓝 0))
    (hbound : ∀ ε > 0, ∀ᶠ j in atTop,
      X j ≤ ε ^ 2 * M + C * F ε j ^ (1 / (m : ℝ)) + 2 * V ^ 2 * F ε j) :
    Tendsto X atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun j => lt_of_lt_of_le ha (hX j), fun b hb => ?_⟩
  have hb2 : 0 < b / 2 := half_pos hb
  have hcont : Tendsto (fun ε : ℝ => ε ^ 2 * M) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε ^ 2 * M) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 * M)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεM, hε⟩ := ((hcont.eventually (gt_mem_nhds hb2)).and self_mem_nhdsWithin).exists
  have hp : (1 / (m : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have h0 : (0 : ℝ) ^ (1 / (m : ℝ)) = 0 := Real.zero_rpow hp
  have h1 := ((hF ε hε).rpow_const (p := 1 / (m : ℝ)) (Or.inr (by positivity))).const_mul C
  have h2 := (hF ε hε).const_mul (2 * V ^ 2)
  rw [h0, mul_zero] at h1
  rw [mul_zero] at h2
  have htail := h1.add h2
  rw [add_zero] at htail
  filter_upwards [hbound ε hε, htail.eventually (gt_mem_nhds hb2)] with j hj hj2
  linarith

end RicciFlow.MeasureTheory.HeightTransferCount
