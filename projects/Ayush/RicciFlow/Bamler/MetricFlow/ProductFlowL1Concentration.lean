/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductFlowL1
import RicciFlow.Bamler.MetricFlow.ProductGaussianCounterexample
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic

/-!
# Concentration of the `ℓ¹` product (journal Proposition 3.39(c))

Journal Proposition 3.39(c) asserts that the product of an `H₁`-concentrated and an
`H₂`-concentrated metric flow is `(H₁ + H₂)`-concentrated. For the Euclidean product this holds
at the kernel level (`metricVariance_productKernel_le`), but the Euclidean product need not be a
metric flow (`ProductGaussianCounterexample.lean`). For the `ℓ¹` product, which is a metric flow
(`ProductFlowL1.lean`), the statement is false. This file records what is true.

**Exact variance** (`metricVariance_prod_withLp_one`). For independent pairs, the `ℓ¹` variance
of product probabilities is
`Var₁ + Var₂ + 2 E₁ E₂`, where `E_i` is the independent mean distance in the `i`-th factor. The
cross term is what the Euclidean distance avoids.

**What is true** (`metricVariance_productKernelL1_le`). If `𝒳¹` is `H₁`-concentrated and `𝒳²` is
`H₂`-concentrated, put `A_i = d_i(x_i, y_i)² + H_i (t - s)`. Then the `ℓ¹` product kernels satisfy

`Var(ν_{x;s}, ν_{y;s}) ≤ (√A₁ + √A₂)²`,

and hence `Var ≤ 2 d_{ℓ¹}(x, y)² + 2 (H₁ + H₂)(t - s)`
(`metricVariance_productKernelL1_le_two_mul`).

**What is false** (`not_isHConcentrated_productL1`). Let `uniformFlow` be the two-point flow whose
two backward rows are both uniform on `{0, 1}`. It is `1/2`-concentrated
(`isHConcentrated_uniformFlow`), but its `ℓ¹` square is not `(1/2 + 1/2)`-concentrated: at a
diagonal pair the variance is `3/2 > 1`. No constant `H(H₁, H₂)` can work in general: the cross
term `2 √(H₁ τ) d₂` is unbounded in the distance. This last claim is a mathematical remark, not
formalized here.
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

universe u

noncomputable section

namespace MeasureTheory

/-- The extended `ℓ¹` product distance is the sum of the factor distances. -/
theorem _root_.WithLp.edist_prod_one {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (x y : WithLp 1 (X × Y)) : edist x y = edist x.fst y.fst + edist x.snd y.snd := by
  simpa using WithLp.prod_edist_eq_add (p := 1) (by norm_num) x y

private theorem lintegral_comp_fst_prod' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.1 ∂(μ.prod ν) = ∫⁻ x, g x ∂μ := by
  rw [← lintegral_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private theorem lintegral_comp_snd_prod' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν] {g : Y → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, g p.2 ∂(μ.prod ν) = ∫⁻ y, g y ∂ν := by
  rw [← lintegral_map hg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- **Exact `ℓ¹` product variance.** For probability measures, the independent-pair variance of
product measures on the `ℓ¹` product is `Var₁ + Var₂ + 2 E₁ E₂`, with `E_i` the independent mean
distances. Infinite values are included. -/
theorem metricVariance_prod_withLp_one {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    metricVariance ((μ₁.prod μ₂).map (MeasurableEquiv.toLp 1 (X × Y)))
        ((ν₁.prod ν₂).map (MeasurableEquiv.toLp 1 (X × Y))) =
      metricVariance μ₁ ν₁ + metricVariance μ₂ ν₂ +
        2 * (metricMeanDistance μ₁ ν₁ * metricMeanDistance μ₂ ν₂) := by
  have he := (MeasurableEquiv.toLp 1 (X × Y)).measurable
  have hV₁ : Measurable fun x : X => ∫⁻ y, edist x y ^ 2 ∂ν₁ :=
    (measurable_edist.pow_const 2).lintegral_prod_right'
      (f := fun p : X × X => edist p.1 p.2 ^ 2)
  have hV₂ : Measurable fun x : Y => ∫⁻ y, edist x y ^ 2 ∂ν₂ :=
    (measurable_edist.pow_const 2).lintegral_prod_right'
      (f := fun p : Y × Y => edist p.1 p.2 ^ 2)
  have hM₁ : Measurable fun x : X => ∫⁻ y, edist x y ∂ν₁ :=
    measurable_edist.lintegral_prod_right' (f := fun p : X × X => edist p.1 p.2)
  have hM₂ : Measurable fun x : Y => ∫⁻ y, edist x y ∂ν₂ :=
    measurable_edist.lintegral_prod_right' (f := fun p : Y × Y => edist p.1 p.2)
  unfold metricVariance metricMeanDistance
  rw [lintegral_map (by
    exact (measurable_edist.pow_const 2).lintegral_prod_right'
      (f := fun p : WithLp 1 (X × Y) × WithLp 1 (X × Y) => edist p.1 p.2 ^ 2)) he]
  have hinner (a : X × Y) :
      ∫⁻ w, edist (MeasurableEquiv.toLp 1 (X × Y) a) w ^ 2
          ∂(ν₁.prod ν₂).map (MeasurableEquiv.toLp 1 (X × Y)) =
        (∫⁻ y, edist a.1 y ^ 2 ∂ν₁) + (∫⁻ y, edist a.2 y ^ 2 ∂ν₂) +
          2 * ((∫⁻ y, edist a.1 y ∂ν₁) * ∫⁻ y, edist a.2 y ∂ν₂) := by
    rw [lintegral_map (by fun_prop) he]
    simp only [WithLp.edist_prod_one]
    have hexp (b : X × Y) :
        (edist (MeasurableEquiv.toLp 1 (X × Y) a).fst (MeasurableEquiv.toLp 1 (X × Y) b).fst +
            edist (MeasurableEquiv.toLp 1 (X × Y) a).snd
              (MeasurableEquiv.toLp 1 (X × Y) b).snd) ^ 2 =
          (edist a.1 b.1 ^ 2 + edist a.2 b.2 ^ 2) + 2 * (edist a.1 b.1 * edist a.2 b.2) := by
      change (edist a.1 b.1 + edist a.2 b.2) ^ 2 = _
      ring
    simp only [hexp]
    rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
    change ∫⁻ b, (fun y => edist a.1 y ^ 2) b.1 ∂(ν₁.prod ν₂) +
      ∫⁻ b, (fun y => edist a.2 y ^ 2) b.2 ∂(ν₁.prod ν₂) +
      2 * ∫⁻ b, (fun y => edist a.1 y) b.1 * (fun y => edist a.2 y) b.2 ∂(ν₁.prod ν₂) = _
    rw [lintegral_comp_fst_prod' ν₁ ν₂ (g := fun y => edist a.1 y ^ 2) (by fun_prop),
      lintegral_comp_snd_prod' ν₁ ν₂ (g := fun y => edist a.2 y ^ 2) (by fun_prop),
      lintegral_prod_mul (by fun_prop) (by fun_prop)]
  simp only [hinner]
  have h₁ : Measurable fun a : X × Y => ∫⁻ y, edist a.1 y ^ 2 ∂ν₁ := hV₁.comp measurable_fst
  have h₃ : Measurable fun a : X × Y => (∫⁻ y, edist a.1 y ∂ν₁) * ∫⁻ y, edist a.2 y ∂ν₂ :=
    (hM₁.comp measurable_fst).mul (hM₂.comp measurable_snd)
  rw [lintegral_add_right _ (h₃.const_mul 2), lintegral_add_left h₁, lintegral_const_mul _ h₃]
  change ∫⁻ a, (fun x => ∫⁻ y, edist x y ^ 2 ∂ν₁) a.1 ∂(μ₁.prod μ₂) +
    ∫⁻ a, (fun x => ∫⁻ y, edist x y ^ 2 ∂ν₂) a.2 ∂(μ₁.prod μ₂) +
    2 * ∫⁻ a, (fun x => ∫⁻ y, edist x y ∂ν₁) a.1 * (fun x => ∫⁻ y, edist x y ∂ν₂) a.2
      ∂(μ₁.prod μ₂) = _
  rw [lintegral_comp_fst_prod' μ₁ μ₂ hV₁, lintegral_comp_snd_prod' μ₁ μ₂ hV₂,
    lintegral_prod_mul hM₁.aemeasurable hM₂.aemeasurable]

end MeasureTheory

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **What is true for the `ℓ¹` product.** If `𝒳¹` is `H₁`-concentrated and `𝒳²` is
`H₂`-concentrated, then with `A_i = d_i(x_i, y_i)² + H_i (t - s)` the `ℓ¹` product kernels satisfy
`Var(ν_{x;s}, ν_{y;s}) ≤ (√A₁ + √A₂)²`. -/
theorem metricVariance_productKernelL1_le {F G : MetricFlow.{u} I} {H₁ H₂ : NNReal}
    (hF : F.IsHConcentrated H₁) (hG : G.IsHConcentrated H₂) {s t : I} (hst : s ≤ t)
    (x y : ProductSliceL1 F G t) :
    metricVariance (productKernelL1 F G s t hst x) (productKernelL1 F G s t hst y) ≤
      ((edist x.fst y.fst ^ 2 + ENNReal.ofReal ((H₁ : ℝ) * ((t : ℝ) - s))) ^ (1 / (2 : ℝ)) +
        (edist x.snd y.snd ^ 2 + ENNReal.ofReal ((H₂ : ℝ) * ((t : ℝ) - s))) ^ (1 / (2 : ℝ))) ^ 2 :=
    by
  set A₁ := edist x.fst y.fst ^ 2 + ENNReal.ofReal ((H₁ : ℝ) * ((t : ℝ) - s))
  set A₂ := edist x.snd y.snd ^ 2 + ENNReal.ofReal ((H₂ : ℝ) * ((t : ℝ) - s))
  have hV₁ := hF s t hst x.fst y.fst
  have hV₂ := hG s t hst x.snd y.snd
  have hM₁ := (metricMeanDistance_le_sqrt_metricVariance (F.kernel s t hst x.fst)
    (F.kernel s t hst y.fst)).trans (ENNReal.rpow_le_rpow hV₁ (by norm_num))
  have hM₂ := (metricMeanDistance_le_sqrt_metricVariance (G.kernel s t hst x.snd)
    (G.kernel s t hst y.snd)).trans (ENNReal.rpow_le_rpow hV₂ (by norm_num))
  have hsq (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [productKernelL1_apply, productKernelL1_apply, metricVariance_prod_withLp_one]
  calc _ ≤ A₁ + A₂ + 2 * (A₁ ^ (1 / (2 : ℝ)) * A₂ ^ (1 / (2 : ℝ))) := by
        gcongr
    _ = (A₁ ^ (1 / (2 : ℝ)) + A₂ ^ (1 / (2 : ℝ))) ^ 2 := by
        rw [add_sq, hsq, hsq]
        ring

/-- **The `ℓ¹` product is 2-quasi-concentrated.** Under the same hypotheses,
`Var(ν_{x;s}, ν_{y;s}) ≤ 2 d_{ℓ¹}(x, y)² + 2 (H₁ + H₂)(t - s)`. -/
theorem metricVariance_productKernelL1_le_two_mul {F G : MetricFlow.{u} I} {H₁ H₂ : NNReal}
    (hF : F.IsHConcentrated H₁) (hG : G.IsHConcentrated H₂) {s t : I} (hst : s ≤ t)
    (x y : ProductSliceL1 F G t) :
    metricVariance (productKernelL1 F G s t hst x) (productKernelL1 F G s t hst y) ≤
      2 * (edist x y ^ 2 + ENNReal.ofReal (((H₁ + H₂ : NNReal) : ℝ) * ((t : ℝ) - s))) := by
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  refine (metricVariance_productKernelL1_le hF hG hst x y).trans ?_
  set A₁ := edist x.fst y.fst ^ 2 + ENNReal.ofReal ((H₁ : ℝ) * ((t : ℝ) - s))
  set A₂ := edist x.snd y.snd ^ 2 + ENNReal.ofReal ((H₂ : ℝ) * ((t : ℝ) - s))
  have hsq (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have hab : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
      rcases eq_or_ne a ⊤ with ha | ha
      · simp [ha, ENNReal.top_pow]
      rcases eq_or_ne b ⊤ with hb | hb
      · simp [hb, ENNReal.top_pow]
      lift a to NNReal using ha
      lift b to NNReal using hb
      exact_mod_cast two_mul_le_add_sq a b
    calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := add_sq a b
      _ ≤ a ^ 2 + (a ^ 2 + b ^ 2) + b ^ 2 := by gcongr
      _ = 2 * (a ^ 2 + b ^ 2) := by ring
  have hd : edist x.fst y.fst ^ 2 + edist x.snd y.snd ^ 2 ≤ edist x y ^ 2 := by
    rw [WithLp.edist_prod_one, add_sq, add_assoc]
    exact add_le_add le_rfl le_add_self
  calc (A₁ ^ (1 / (2 : ℝ)) + A₂ ^ (1 / (2 : ℝ))) ^ 2 ≤ 2 * (A₁ + A₂) := by
        simpa only [hsq] using h2 (A₁ ^ (1 / (2 : ℝ))) (A₂ ^ (1 / (2 : ℝ)))
    _ ≤ 2 * (edist x y ^ 2 + ENNReal.ofReal (((H₁ + H₂ : NNReal) : ℝ) * ((t : ℝ) - s))) := by
        refine mul_le_mul_right ?_ 2
        rw [NNReal.coe_add, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        calc A₁ + A₂ = (edist x.fst y.fst ^ 2 + edist x.snd y.snd ^ 2) +
            (ENNReal.ofReal ((H₁ : ℝ) * ((t : ℝ) - s)) +
              ENNReal.ofReal ((H₂ : ℝ) * ((t : ℝ) - s))) := by ring
          _ ≤ _ := add_le_add hd le_rfl

end Bamler.MetricFlow

namespace Bamler.MetricFlow.ProductCounterexample

/-! ### The `(H₁ + H₂)` bound fails for the `ℓ¹` product -/

/-- The uniform row `(δ₀ + δ_c)/2` on `{0, c}`. -/
def uniformRow (c : ℝ) : Measure (TwoPointSlice c) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (TwoPointSlice.zero c) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (TwoPointSlice.top c)

private theorem edist_zero_top {c : ℝ} (hc : 0 ≤ c) :
    edist (TwoPointSlice.zero c) (TwoPointSlice.top c) = ENNReal.ofReal c := by
  rw [edist_dist, TwoPointSlice.dist_zero_top hc]

/-- The uniform row has independent variance `c²/2`. -/
theorem metricVariance_uniformRow {c : ℝ} (hc : 0 ≤ c) :
    metricVariance (uniformRow c) (uniformRow c) = ENNReal.ofReal (c ^ 2 / 2) := by
  have he' : edist (TwoPointSlice.top c) (TwoPointSlice.zero c) = ENNReal.ofReal c := by
    rw [edist_comm, edist_zero_top hc]
  unfold metricVariance uniformRow
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, edist_self,
    edist_zero_top hc, he', smul_eq_mul]
  rw [← ENNReal.ofReal_pow hc]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    add_zero]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The uniform row has independent mean distance `c/2`. -/
theorem metricMeanDistance_uniformRow {c : ℝ} (hc : 0 ≤ c) :
    metricMeanDistance (uniformRow c) (uniformRow c) = ENNReal.ofReal (c / 2) := by
  have he' : edist (TwoPointSlice.top c) (TwoPointSlice.zero c) = ENNReal.ofReal c := by
    rw [edist_comm, edist_zero_top hc]
  unfold metricMeanDistance uniformRow
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, edist_self,
    edist_zero_top hc, he', smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The two-point flow on `{0, 1}` whose two backward rows are both uniform. It is a metric flow
by `twoPointFlow` with `p = 1/2`. -/
def uniformFlow : MetricFlow.{0} twoTimes :=
  twoPointFlow (r := 1) (D := 1) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (G := 0) (by norm_num) (by norm_num)

/-- The slices of `uniformFlow` have scale `1`. -/
theorem twoPointScale_one_one (t : twoTimes) : twoPointScale 1 1 t = 1 := by
  simp [twoPointScale]

/-- Positive-time two-point rows with weight `1/2` are uniform. -/
theorem twoPointKernel_half_of_lt {s t : twoTimes} (hst : s < t)
    (x : TwoPointSlice (twoPointScale 1 1 t)) :
    twoPointKernel (c := twoPointScale 1 1 s) (twoPointWeight 1 1 (1 / 2) s t) x =
      uniformRow (twoPointScale 1 1 s) := by
  have hst' : (s : ℝ) < t := hst
  rw [twoPointKernel_apply, uniformRow]
  have hw : twoPointWeight 1 1 (1 / 2) s t x = 1 / 2 := by
    unfold twoPointWeight
    split_ifs <;> norm_num
  rw [hw]
  norm_num

/-- Positive-time rows of `uniformFlow` have independent variance `1/2`. -/
theorem metricVariance_uniformFlow_of_lt {s t : twoTimes} (hst : s < t)
    (x y : uniformFlow.Slice t) :
    metricVariance (uniformFlow.kernel s t hst.le x) (uniformFlow.kernel s t hst.le y) =
      ENNReal.ofReal (1 / 2) := by
  change @metricVariance (TwoPointSlice (twoPointScale 1 1 s)) inferInstance inferInstance
    (twoPointKernel (twoPointWeight 1 1 (1 / 2) s t) x)
    (twoPointKernel (twoPointWeight 1 1 (1 / 2) s t) y) = _
  rw [twoPointKernel_half_of_lt hst x, twoPointKernel_half_of_lt hst y,
    metricVariance_uniformRow (by rw [twoPointScale_one_one]; norm_num), twoPointScale_one_one]
  norm_num

/-- Positive-time rows of `uniformFlow` have independent mean distance `1/2`. -/
theorem metricMeanDistance_uniformFlow_of_lt {s t : twoTimes} (hst : s < t)
    (x y : uniformFlow.Slice t) :
    metricMeanDistance (uniformFlow.kernel s t hst.le x) (uniformFlow.kernel s t hst.le y) =
      ENNReal.ofReal (1 / 2) := by
  change @metricMeanDistance (TwoPointSlice (twoPointScale 1 1 s)) inferInstance inferInstance
    (twoPointKernel (twoPointWeight 1 1 (1 / 2) s t) x)
    (twoPointKernel (twoPointWeight 1 1 (1 / 2) s t) y) = _
  rw [twoPointKernel_half_of_lt hst x, twoPointKernel_half_of_lt hst y,
    metricMeanDistance_uniformRow (by rw [twoPointScale_one_one]; norm_num),
    twoPointScale_one_one]

/-- `uniformFlow` is `1/2`-concentrated. -/
theorem isHConcentrated_uniformFlow : uniformFlow.IsHConcentrated (1 / 2) := by
  intro s t hst x y
  rcases eq_or_lt_of_le hst with rfl | hst'
  · rw [uniformFlow.kernel_refl, Kernel.id_apply, Kernel.id_apply, metricVariance_dirac_dirac]
    exact le_self_add
  · have ht : (t : ℝ) - s = 1 := by
      have h1 : (s : ℝ) < t := hst'
      rcases mem_twoTimes s with hs | hs <;> rcases mem_twoTimes t with ht | ht
      · linarith
      · rw [hs, ht]
        norm_num
      · linarith
      · linarith
    rw [metricVariance_uniformFlow_of_lt hst' x y, ht]
    norm_num

/-- **Refutation of journal Proposition 3.39(c) for the `ℓ¹` product.** `uniformFlow` is
`1/2`-concentrated (`isHConcentrated_uniformFlow`), but its `ℓ¹` square is not
`(1/2 + 1/2)`-concentrated: at a diagonal pair the variance is
`1/2 + 1/2 + 2 · (1/2)(1/2) = 3/2`. -/
theorem not_isHConcentrated_productL1 :
    ¬ (productL1 uniformFlow uniformFlow).IsHConcentrated (1 / 2 + 1 / 2) := by
  intro h
  have hlt : time0 < time1 := by
    change (0 : ℝ) < 1
    norm_num
  let z : ProductSliceL1 uniformFlow uniformFlow time1 :=
    WithLp.toLp 1 ((TwoPointSlice.zero (twoPointScale 1 1 time1) : uniformFlow.Slice time1),
      (TwoPointSlice.zero (twoPointScale 1 1 time1) : uniformFlow.Slice time1))
  have hz := h time0 time1 time0_le_time1 z z
  change metricVariance (productKernelL1 uniformFlow uniformFlow time0 time1 time0_le_time1 z)
    (productKernelL1 uniformFlow uniformFlow time0 time1 time0_le_time1 z) ≤
      edist z z ^ 2 + ENNReal.ofReal (((1 / 2 + 1 / 2 : NNReal) : ℝ) *
        ((time1 : ℝ) - (time0 : ℝ))) at hz
  rw [productKernelL1_apply, metricVariance_prod_withLp_one,
    metricVariance_uniformFlow_of_lt hlt, metricVariance_uniformFlow_of_lt hlt,
    metricMeanDistance_uniformFlow_of_lt hlt, metricMeanDistance_uniformFlow_of_lt hlt,
    edist_self] at hz
  have h01 : ((time1 : ℝ) - (time0 : ℝ)) = 1 := by
    change (1 : ℝ) - 0 = 1
    norm_num
  rw [h01] at hz
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hz
  norm_num at hz

end Bamler.MetricFlow.ProductCounterexample
