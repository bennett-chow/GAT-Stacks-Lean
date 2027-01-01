/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Elementary steps for coupling a family of heat distributions

Source: Metric Geometry · Metric Measure Spaces, "Coupling a family of heat distributions"
(`metric-geometry/metric-measure-spaces/kernel-plans.html`: sections `#problem`, `#weak` and
`#proof`, and the fold-outs `#detect` and `#minimum`).

On that page a start `z` has law `q`, and at each start there are two endpoint laws `A_z` and
`B_z`. A *lift* is a joint law `Λ` of `(z, x, y)` whose `(z, x)`-marginal is `q(dz) A_z(dx)` and
whose `(z, y)`-marginal is `q(dz) B_z(dy)`. This file proves the elementary steps of that page.

* **Why the start is recorded** (`#problem`). If a coupling `γ` of two real laws has Dirac
  marginals `δ_a` and `δ_b`, then `γ = δ_(a,b)` (`eq_dirac_of_map_fst_of_map_snd`), so its cost
  `∫ |x - y| dγ` is `|a - b|`. In the two-start example (starts `0, 1 : Fin 2`, each with
  weight `1/2`, `A_0 = δ_0`, `B_0 = δ_1`, `A_1 = δ_1`, `B_1 = δ_0`) every lift has cost
  `∫ |x - y| dΛ = 1` (`twoStart_lift_cost`). If the start is forgotten, both endpoint laws become
  `(δ_0 + δ_1)/2`, and the diagonal coupling `(δ_(0,0) + δ_(1,1))/2` has these marginals and cost
  `0` (`twoStart_forget_start_diagonal`). So heat from one start would pay for heat from another.
* **Layer formula** (`#detect`). For a measurable `f` with `0 ≤ f ≤ 1`,
  `∫⁻ ofReal (f x) da = ∫⁻_{t ∈ (0,1]} a{f > t} dt` (`lintegral_ofReal_eq_setLIntegral_Ioc`).
* **Countable cube distance** (`#weak`, after the fold-out `#detect`). For sequences with values
  in `[0,1]`, `ρ(u, v) = ∑_{j ≥ 0} 2^{-(j+1)} |u_j - v_j|` (`cubeDist`; this is the page's
  `∑_j 2^{-j}`, with tests listed from `j = 1`, after shifting the index) is summable, lies in
  `[0, 1]`, is symmetric, satisfies the triangle inequality, vanishes only on the diagonal, and
  controls each coordinate: `|u_j - v_j| ≤ 2^{j+1} ρ(u, v)`.
* **Cell selection** (`#proof`). In a cell `U` with `0 < q(U) < ∞` on which the cost `W` is
  integrable, some start `z ∈ U` has `W z ≤ ⨍_U W dq + 1/n` (`exists_le_setAverage_add`); and for
  finitely many cells with nonnegative masses `m_i` of total at most `1`, choices
  `w_i ≤ avg_i + 1/n` give `∑ m_i w_i ≤ ∑ m_i avg_i + 1/n` (`sum_mul_le_sum_mul_add`).
* **Product coupling** (`#minimum`). For probability measures `a, b` the product `a ⊗ b` has
  marginals `a` and `b` (`map_fst_prod_and_map_snd_prod`).

Not proved here: the open-set tests `min{1, k d(x, Gᶜ)}`, weak convergence, the existence and
lower semicontinuity of the least cost, disintegration, and the limit argument for `Λ_n`.
-/

namespace RicciFlow.MeasureTheory.StartRecordedCoupling

open _root_.MeasureTheory

/-! ### Recording the start -/

/-- **A coupling of two Dirac laws is the Dirac law of the pair.** Let `γ` be a measure on
`α × β` whose first marginal is `δ_a` and whose second marginal is `δ_b`. Then `γ = δ_(a,b)`.

The first marginal gives `γ(α × β) = 1` and `γ({x ≠ a}) = 0`; the second gives `γ({y ≠ b}) = 0`.
So `γ` is carried by the single point `(a, b)`, which has mass `1`. Measurable singletons are
used to make `{a}ᶜ` and `{b}ᶜ` measurable. -/
theorem eq_dirac_of_map_fst_of_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {a : α} {b : β}
    {γ : Measure (α × β)} (hfst : γ.map Prod.fst = Measure.dirac a)
    (hsnd : γ.map Prod.snd = Measure.dirac b) : γ = Measure.dirac (a, b) := by
  have huniv : γ Set.univ = 1 := by
    have h := congrArg (fun μ : Measure α => μ Set.univ) hfst
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
  have h1 : γ (Prod.fst ⁻¹' {a}ᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton a).compl, hfst]
    simp
  have h2 : γ (Prod.snd ⁻¹' {b}ᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton b).compl, hsnd]
    simp
  have hae : ∀ᵐ p ∂γ, p ∈ ({(a, b)} : Set (α × β)) := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) (measure_union_null h1 h2)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hp
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_contra h
    exact hp (Prod.ext (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2))
  have hS : γ {(a, b)} = 1 := by
    rw [← huniv, ← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hae]
  calc γ = γ.restrict {(a, b)} := (Measure.restrict_eq_self_of_ae_mem hae).symm
    _ = Measure.dirac (a, b) := by rw [Measure.restrict_singleton, hS, one_smul]

/-- **The cost of coupling two Dirac laws on the line.** If `γ` has marginals `δ_a` and `δ_b`,
then the transport cost `∫ |x - y| dγ` equals `|a - b|`: by
`eq_dirac_of_map_fst_of_map_snd` the only such `γ` is `δ_(a,b)`. -/
theorem integral_abs_sub_of_map_fst_of_map_snd {a b : ℝ} {γ : Measure (ℝ × ℝ)}
    (hfst : γ.map Prod.fst = Measure.dirac a) (hsnd : γ.map Prod.snd = Measure.dirac b) :
    (∫ p, |p.1 - p.2| ∂γ) = |a - b| := by
  rw [eq_dirac_of_map_fst_of_map_snd hfst hsnd, integral_dirac]

/-- A two-atom measure `c • δ_x + d • δ_y` is carried by `{x, y}`: almost every point is `x`
or `y`. Measurable singletons identify the almost-everywhere filter of a Dirac law. -/
theorem ae_mem_pair {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (x y : α)
    (c d : ENNReal) :
    ∀ᵐ p ∂(c • Measure.dirac x + d • Measure.dirac y), p ∈ ({x, y} : Set α) := by
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (by simp)) c,
    Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (by simp)) d⟩

/-- **Every lift in the two-start example has cost one.** The starts are `0, 1 : Fin 2`, each
with weight `1/2`. At start `0` the endpoint laws are `A_0 = δ_0` and `B_0 = δ_1`; at start `1`
they are `A_1 = δ_1` and `B_1 = δ_0`. A lift is a measure `Λ` on `Fin 2 × ℝ × ℝ` (points
`(z, x, y)`) whose `(z, x)`-marginal is `½ δ_(0,0) + ½ δ_(1,1)` and whose `(z, y)`-marginal is
`½ δ_(0,1) + ½ δ_(1,0)`. Then its cost `∫ |x - y| dΛ` equals `1`.

The `(z, x)`-marginal gives total mass `1`. Almost every point has `(z, x) ∈ {(0,0), (1,1)}`
(first marginal) and `(z, y) ∈ {(0,1), (1,0)}` (second marginal); the start `z` forces
`|x - y| = 1`. -/
theorem twoStart_lift_cost {Λ : Measure (Fin 2 × ℝ × ℝ)}
    (hzx : Λ.map (fun p => (p.1, p.2.1)) =
      (2⁻¹ : ENNReal) • Measure.dirac ((0 : Fin 2), (0 : ℝ)) +
        (2⁻¹ : ENNReal) • Measure.dirac ((1 : Fin 2), (1 : ℝ)))
    (hzy : Λ.map (fun p => (p.1, p.2.2)) =
      (2⁻¹ : ENNReal) • Measure.dirac ((0 : Fin 2), (1 : ℝ)) +
        (2⁻¹ : ENNReal) • Measure.dirac ((1 : Fin 2), (0 : ℝ))) :
    (∫ p, |p.2.1 - p.2.2| ∂Λ) = 1 := by
  have hm1 : Measurable (fun p : Fin 2 × ℝ × ℝ => (p.1, p.2.1)) := by fun_prop
  have hm2 : Measurable (fun p : Fin 2 × ℝ × ℝ => (p.1, p.2.2)) := by fun_prop
  have : IsProbabilityMeasure Λ := by
    constructor
    have h := congrArg (fun μ : Measure (Fin 2 × ℝ) => μ Set.univ) hzx
    simp only [Measure.map_apply hm1 MeasurableSet.univ, Set.preimage_univ] at h
    rw [h]
    simp [ENNReal.inv_two_add_inv_two]
  have hx0 := ae_mem_pair ((0 : Fin 2), (0 : ℝ)) ((1 : Fin 2), (1 : ℝ)) 2⁻¹ 2⁻¹
  rw [← hzx] at hx0
  have hy0 := ae_mem_pair ((0 : Fin 2), (1 : ℝ)) ((1 : Fin 2), (0 : ℝ)) 2⁻¹ 2⁻¹
  rw [← hzy] at hy0
  have hc : ∀ᵐ p ∂Λ, |p.2.1 - p.2.2| = 1 := by
    filter_upwards [ae_of_ae_map hm1.aemeasurable hx0, ae_of_ae_map hm2.aemeasurable hy0]
      with p h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨h1z, h1x⟩ | ⟨h1z, h1x⟩ <;> rcases h2 with ⟨h2z, h2y⟩ | ⟨h2z, h2y⟩ <;>
      simp_all
  rw [integral_congr_ae hc]
  simp

/-- **Forgetting the start lowers the cost to zero.** In the two-start example of
`twoStart_lift_cost`, keep only the laws of `x` and `y`: the law of `x` is
`½ A_0 + ½ A_1 = ½ δ_0 + ½ δ_1` and the law of `y` is `½ B_0 + ½ B_1 = ½ δ_1 + ½ δ_0`. The
diagonal measure `D = ½ δ_(0,0) + ½ δ_(1,1)` on `ℝ × ℝ` has exactly these two marginals, and its
cost `∫ |x - y| dD` is `0`, since `D` is carried by the diagonal. Compare the cost `1` of every
lift. -/
theorem twoStart_forget_start_diagonal :
    ((2⁻¹ : ENNReal) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        (2⁻¹ : ENNReal) • Measure.dirac ((1 : ℝ), (1 : ℝ))).map Prod.fst =
      (2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ) + (2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) ∧
    ((2⁻¹ : ENNReal) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        (2⁻¹ : ENNReal) • Measure.dirac ((1 : ℝ), (1 : ℝ))).map Prod.snd =
      (2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) + (2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ) ∧
    (∫ p, |p.1 - p.2| ∂((2⁻¹ : ENNReal) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        (2⁻¹ : ENNReal) • Measure.dirac ((1 : ℝ), (1 : ℝ)))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
    all_goals exact measurable_fst.aemeasurable
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd, add_comm]
    all_goals exact measurable_snd.aemeasurable
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_pair ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) 2⁻¹ 2⁻¹] with p hp
    rcases hp with rfl | rfl <;> simp

/-! ### The layer formula -/

/-- **Layer formula on `(0, 1]`.** Let `a` be any measure on `X` and let `f : X → ℝ` be
measurable with `0 ≤ f ≤ 1`. Then
`∫⁻ x, ofReal (f x) da = ∫⁻ t in (0, 1], a {x | t < f x} dt`.

The layer-cake formula (`lintegral_eq_lintegral_meas_lt`, which uses `0 ≤ f` and measurability)
gives the same identity with `t` ranging over `(0, ∞)`. For `t > 1` the set `{t < f}` is empty
because `f ≤ 1`, so the part over `(1, ∞)` vanishes. -/
theorem lintegral_ofReal_eq_setLIntegral_Ioc {X : Type*} [MeasurableSpace X] (a : Measure X)
    {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂a) = ∫⁻ t in Set.Ioc (0 : ℝ) 1, a {x | t < f x} := by
  rw [lintegral_eq_lintegral_meas_lt a (Filter.Eventually.of_forall h0) hf.aemeasurable,
    ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  rw [setLIntegral_eq_zero measurableSet_Ioi (fun t ht => ?_), add_zero]
  have hempty : {x | t < f x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (h1 x).trans (le_of_lt ht)
  simp [hempty]

/-! ### The countable cube distance -/

/-- **Distance on the countable cube.** For sequences `u v : ℕ → ℝ`,
`cubeDist u v = ∑' j, (1/2)^(j+1) * |u j - v j|`. On `[0,1]^ℕ` the series converges and
`cubeDist` is a metric whose convergence is coordinatewise convergence; see the lemmas below.
(Outside `[0,1]^ℕ` the series may diverge, and then Lean's `tsum` is `0`.) The page writes the
same series as `∑_{j ≥ 1} 2^{-j} |u_j - v_j|`. -/
noncomputable def cubeDist (u v : ℕ → ℝ) : ℝ :=
  ∑' j, (1 / 2 : ℝ) ^ (j + 1) * |u j - v j|

/-- Two numbers in `[0, 1]` differ by at most `1`. -/
theorem abs_sub_le_one_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : |x - y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The weights `(1/2)^(j+1)` are summable. -/
theorem summable_half_pow_succ : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) :=
  (summable_geometric_two.mul_right (1 / 2)).congr fun j => (pow_succ _ j).symm

/-- The weights `(1/2)^(j+1)` have total `1`. -/
theorem tsum_half_pow_succ : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 := by
  simp only [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

/-- **The cube series converges.** For `u, v` with values in `[0, 1]`, the terms
`(1/2)^(j+1) |u j - v j|` are nonnegative and at most `(1/2)^(j+1)` (since `|u j - v j| ≤ 1`),
so they are summable. -/
theorem summable_cubeDist {u v : ℕ → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun j => (1 / 2 : ℝ) ^ (j + 1) * |u j - v j|) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (abs_nonneg _))
    (fun j => mul_le_of_le_one_right (by positivity) (abs_sub_le_one_of_mem_Icc (hu j) (hv j)))
    summable_half_pow_succ

/-- The cube distance is nonnegative (for all real sequences; every term is nonnegative). -/
theorem cubeDist_nonneg (u v : ℕ → ℝ) : 0 ≤ cubeDist u v :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (abs_nonneg _)

/-- **The cube distance is at most one.** For `u, v` with values in `[0, 1]`, each term is at
most `(1/2)^(j+1)`, and these weights sum to `1`. -/
theorem cubeDist_le_one {u v : ℕ → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) : cubeDist u v ≤ 1 := by
  calc cubeDist u v ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) :=
        (summable_cubeDist hu hv).tsum_le_tsum
          (fun j => mul_le_of_le_one_right (by positivity)
            (abs_sub_le_one_of_mem_Icc (hu j) (hv j)))
          summable_half_pow_succ
    _ = 1 := tsum_half_pow_succ

/-- The cube distance is symmetric (for all real sequences). -/
theorem cubeDist_comm (u v : ℕ → ℝ) : cubeDist u v = cubeDist v u := by
  simp only [cubeDist]
  exact tsum_congr fun j => by rw [abs_sub_comm]

/-- **Triangle inequality for the cube distance.** For `u, v, w` with values in `[0, 1]`
(used for the summability of all three series), `cubeDist u w ≤ cubeDist u v + cubeDist v w`,
term by term from `|u j - w j| ≤ |u j - v j| + |v j - w j|`. -/
theorem cubeDist_triangle {u v w : ℕ → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) :
    cubeDist u w ≤ cubeDist u v + cubeDist v w := by
  simp only [cubeDist]
  rw [← (summable_cubeDist hu hv).tsum_add (summable_cubeDist hv hw)]
  refine (summable_cubeDist hu hw).tsum_le_tsum (fun j => ?_)
    ((summable_cubeDist hu hv).add (summable_cubeDist hv hw))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

/-- **Each coordinate is controlled by the cube distance.** For `u, v` with values in `[0, 1]`
and every index `j`, `|u j - v j| ≤ 2^(j+1) * cubeDist u v`. The `j`-th term
`(1/2)^(j+1) |u j - v j|` is at most the sum, because the series is summable with nonnegative
terms. Hence convergence in `cubeDist` gives convergence of every coordinate. -/
theorem abs_sub_le_cubeDist {u v : ℕ → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    |u j - v j| ≤ 2 ^ (j + 1) * cubeDist u v := by
  have hle : (1 / 2 : ℝ) ^ (j + 1) * |u j - v j| ≤ cubeDist u v :=
    (summable_cubeDist hu hv).le_tsum j (fun i _ => mul_nonneg (by positivity) (abs_nonneg _))
  have h2 : (2 : ℝ) ^ (j + 1) * (1 / 2) ^ (j + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc |u j - v j| = 2 ^ (j + 1) * ((1 / 2) ^ (j + 1) * |u j - v j|) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ (j + 1) * cubeDist u v := mul_le_mul_of_nonneg_left hle (by positivity)

/-- **The cube distance separates points.** For `u, v` with values in `[0, 1]`, if
`cubeDist u v = 0` then `u = v`: by `abs_sub_le_cubeDist`, `|u j - v j| ≤ 2^(j+1) · 0`. The
positive weights `(1/2)^(j+1)` are what make this work. -/
theorem eq_of_cubeDist_eq_zero {u v : ℕ → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) (h : cubeDist u v = 0) : u = v := by
  funext j
  have hj := abs_sub_le_cubeDist hu hv j
  rw [h, mul_zero] at hj
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hj)

/-! ### Choosing starts in cells -/

/-- **A start whose cost is at most the cell average plus `1/n`.** Let `q` be a measure, `U` a
cell with `q U ≠ 0` and `q U ≠ ∞`, and `W` a real function integrable on `U`. Then for every
natural number `n` some `z ∈ U` has `W z ≤ (⨍ x in U, W x ∂q) + 1/n`.

Mathlib's `exists_le_setAverage` (which uses all three hypotheses) gives `z ∈ U` with `W z` at
most the average itself; the slack `1/n ≥ 0` is then free. Without `q U ≠ 0` the cell may be
empty and no `z` exists. -/
theorem exists_le_setAverage_add {Z : Type*} [MeasurableSpace Z] {q : Measure Z} {U : Set Z}
    {W : Z → ℝ} (hU0 : q U ≠ 0) (hUtop : q U ≠ ⊤) (hW : IntegrableOn W U q) (n : ℕ) :
    ∃ z ∈ U, W z ≤ (⨍ x in U, W x ∂q) + 1 / (n : ℝ) := by
  obtain ⟨z, hz, hle⟩ := exists_le_setAverage hU0 hUtop hW
  exact ⟨z, hz, hle.trans (le_add_of_nonneg_right (by positivity))⟩

/-- **The cost bound for the selected plan.** Let `s` be a finite set of cells with masses
`m i ≥ 0` of total `∑ m i ≤ 1`, and suppose the chosen costs satisfy `w i ≤ avg i + 1/n`. Then
`∑ m i * w i ≤ ∑ m i * avg i + 1/n`.

Multiply each bound by `m i ≥ 0` and add; the extra term is `(∑ m i) / n ≤ 1/n` because
`∑ m i ≤ 1` and `1/n ≥ 0`. -/
theorem sum_mul_le_sum_mul_add {ι : Type*} (s : Finset ι) (m w avg : ι → ℝ) (n : ℕ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hsum : (∑ i ∈ s, m i) ≤ 1)
    (hw : ∀ i ∈ s, w i ≤ avg i + 1 / (n : ℝ)) :
    (∑ i ∈ s, m i * w i) ≤ (∑ i ∈ s, m i * avg i) + 1 / (n : ℝ) := by
  have h1 : (∑ i ∈ s, m i * w i) ≤ ∑ i ∈ s, m i * (avg i + 1 / (n : ℝ)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hw i hi) (hm i hi)
  have h2 : (∑ i ∈ s, m i * (avg i + 1 / (n : ℝ))) =
      (∑ i ∈ s, m i * avg i) + (∑ i ∈ s, m i) * (1 / (n : ℝ)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  have h3 : (∑ i ∈ s, m i) * (1 / (n : ℝ)) ≤ 1 / (n : ℝ) :=
    mul_le_of_le_one_left (by positivity) hsum
  linarith

/-! ### The product coupling -/

/-- **For fixed marginals, the product is a coupling.** If `a` and `b` are probability measures,
then the product measure `a ⊗ b` has first marginal `a` and second marginal `b`. In general the
marginals are `b(Y) • a` and `a(X) • b`; total mass one makes the factors `1`. -/
theorem map_fst_prod_and_map_snd_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
    (a.prod b).map Prod.fst = a ∧ (a.prod b).map Prod.snd = b :=
  ⟨by simp, by simp⟩

end RicciFlow.MeasureTheory.StartRecordedCoupling
