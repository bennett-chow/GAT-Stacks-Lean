/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Couplings and the Wasserstein distance `W₁`: first properties

Source: Differential Geometry Stacks, *metric-measure-spaces/transport* (sections
`#triangle` and `#dual`) and the transport paragraph of the metric-measure index.

Let `X` be a metric space with a σ-algebra (in the source, a Polish space with its Borel
σ-algebra). For measures `μ` and `ν` on `X`, a **coupling** of `μ` and `ν` is a measure `π` on
`X × X` whose first marginal is `μ` and whose second marginal is `ν`:
`π.map Prod.fst = μ` and `π.map Prod.snd = ν`. The **transport cost** of `π` is
`∫⁻ d(x, y) dπ(x, y)`, and the **Wasserstein distance** is the infimum of the cost over all
couplings,
`W₁(μ, ν) = inf { ∫ d(x, y) dπ(x, y) : π a coupling of μ and ν }`.
We take the cost as a lower Lebesgue integral with values in `[0, ∞]`, so `W₁` is defined for all
pairs of measures, with no first-moment hypothesis; the infimum over an empty set is `∞`.

We prove:

* `isCoupling_prod`: for probability measures, the product `μ ⊗ ν` is a coupling, so the
  infimum is over a nonempty set;
* `W1_self`: `W₁(μ, μ) = 0`, by transporting along the diagonal `x ↦ (x, x)`;
* `W1_comm`: `W₁(μ, ν) = W₁(ν, μ)`, by swapping the two factors of a coupling;
* `sub_integral_le_W1` (the easy half of Kantorovich–Rubinstein duality): if `f` is
  `1`-Lipschitz and integrable for `μ` and for `ν`, then `∫ f dμ - ∫ f dν ≤ W₁(μ, ν)`;
* `W1_example`: on `ℝ`, `W₁(½ δ₀ + ½ δ₁, δ_{1/2}) = 1/2`. The product coupling gives `≤`, and
  the test function `f(x) = |x - 1/2|` in the duality bound gives `≥`.

The triangle inequality (which needs gluing of couplings) and attainment of the infimum are not
treated here.
-/

open MeasureTheory
open scoped ENNReal

namespace RicciFlow.MeasureTheory.W1Coupling

variable {X : Type*} [MeasurableSpace X]

/-- A measure `π` on `X × X` is a **coupling** of `μ` and `ν` when its first marginal
`π.map Prod.fst` is `μ` and its second marginal `π.map Prod.snd` is `ν`. -/
def IsCoupling (μ ν : Measure X) (π : Measure (X × X)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The **transport cost** `∫⁻ d(x, y) dπ(x, y) ∈ [0, ∞]` of a measure `π` on `X × X`, the
average distance a unit of mass travels under the plan `π`. -/
noncomputable def transportCost [PseudoEMetricSpace X] (π : Measure (X × X)) : ℝ≥0∞ :=
  ∫⁻ p, edist p.1 p.2 ∂π

/-- The **Wasserstein distance** `W₁(μ, ν) ∈ [0, ∞]`: the infimum of the transport cost
`∫⁻ d(x, y) dπ` over all couplings `π` of `μ` and `ν`. It is `∞` when there is no coupling
(for instance when `μ` and `ν` have different total masses). -/
noncomputable def W1 [PseudoEMetricSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling μ ν π), transportCost π

/-- Every coupling gives an upper bound: `W₁(μ, ν) ≤ ∫⁻ d(x, y) dπ` for each coupling `π`. -/
theorem W1_le_transportCost [PseudoEMetricSpace X] {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling μ ν π) : W1 μ ν ≤ transportCost π :=
  iInf₂_le π hπ

/-- For probability measures `μ` and `ν`, the product measure `μ ⊗ ν` is a coupling of `μ`
and `ν`. The marginals of `μ ⊗ ν` are `ν(X) • μ` and `μ(X) • ν`; the hypothesis
`μ(X) = ν(X) = 1` makes them `μ` and `ν`. -/
-- BEGIN READER isCoupling_prod
theorem isCoupling_prod (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling μ ν (μ.prod ν) := by
  constructor <;> simp
-- END READER isCoupling_prod

/-- `W₁(μ, μ) = 0` for every measure `μ`. The diagonal plan `π = (x ↦ (x, x))_* μ` is a
coupling of `μ` with itself, and it moves no mass: its cost is `∫⁻ d(x, x) dμ = 0`. -/
-- BEGIN READER W1_self
theorem W1_self [PseudoEMetricSpace X] (μ : Measure X) : W1 μ μ = 0 := by
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  have hc : IsCoupling μ μ (μ.map fun x => (x, x)) := by
    constructor
    · rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
  refine le_antisymm ((W1_le_transportCost hc).trans ?_) bot_le
  refine (lintegral_map_le _ hd.aemeasurable).trans ?_
  simp
-- END READER W1_self

/-- Swapping the factors of a coupling of `μ` and `ν` gives a coupling of `ν` and `μ`. -/
theorem isCoupling_swap {μ ν : Measure X} {π : Measure (X × X)} (hπ : IsCoupling μ ν π) :
    IsCoupling ν μ (π.map Prod.swap) := by
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.2
  · rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.1

/-- Swapping the factors does not change the transport cost, since `d(y, x) = d(x, y)`. -/
theorem transportCost_swap [PseudoEMetricSpace X] (π : Measure (X × X)) :
    transportCost (π.map Prod.swap) = transportCost π := by
  unfold transportCost
  rw [show (Prod.swap : X × X → X × X) = MeasurableEquiv.prodComm from rfl,
    lintegral_map_equiv]
  exact lintegral_congr fun p => edist_comm _ _

/-- One half of the symmetry of `W₁`: each coupling of `μ, ν` swaps to a coupling of `ν, μ`
with the same cost. -/
theorem W1_le_W1_swap [PseudoEMetricSpace X] (μ ν : Measure X) : W1 ν μ ≤ W1 μ ν :=
  le_iInf₂ fun π hπ => (W1_le_transportCost (isCoupling_swap hπ)).trans_eq (transportCost_swap π)

/-- `W₁` is symmetric: `W₁(μ, ν) = W₁(ν, μ)`, by swapping the factors of couplings. -/
-- BEGIN READER W1_comm
theorem W1_comm [PseudoEMetricSpace X] (μ ν : Measure X) : W1 μ ν = W1 ν μ :=
  le_antisymm (W1_le_W1_swap ν μ) (W1_le_W1_swap μ ν)
-- END READER W1_comm

/-- The duality bound for one coupling. If `π` couples `μ` and `ν`, `f` is `1`-Lipschitz and
`f` is integrable for `μ` and for `ν`, then `∫ f dμ - ∫ f dν ≤ ∫⁻ d(x, y) dπ`.

The marginal conditions rewrite `∫ f dμ - ∫ f dν` as `∫ (f(x) - f(y)) dπ(x, y)`; the
integrability hypotheses justify that rewriting and the splitting of the integral. Then
`f(x) - f(y) ≤ |f(x) - f(y)| ≤ d(x, y)` by the Lipschitz bound. -/
theorem sub_integral_le_transportCost [PseudoMetricSpace X] {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : IsCoupling μ ν π) {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) ≤ transportCost π := by
  obtain ⟨h1, h2⟩ := hπ
  subst h1 h2
  have i1 : Integrable (fun p : X × X => f p.1) π :=
    (integrable_map_measure hμ.1 measurable_fst.aemeasurable).1 hμ
  have i2 : Integrable (fun p : X × X => f p.2) π :=
    (integrable_map_measure hν.1 measurable_snd.aemeasurable).1 hν
  rw [integral_map measurable_fst.aemeasurable hμ.1, integral_map measurable_snd.aemeasurable hν.1,
    ← integral_sub i1 i2]
  calc ENNReal.ofReal (∫ p, f p.1 - f p.2 ∂π)
      ≤ ‖∫ p, f p.1 - f p.2 ∂π‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ p, ‖f p.1 - f p.2‖ₑ ∂π := enorm_integral_le_lintegral_enorm _
    _ ≤ transportCost π := by
        refine lintegral_mono fun p => ?_
        rw [← edist_eq_enorm_sub]
        simpa using hf.edist_le_mul p.1 p.2

/-- **Weak Kantorovich–Rubinstein duality.** If `f : X → ℝ` is `1`-Lipschitz and integrable
for `μ` and for `ν`, then `∫ f dμ - ∫ f dν ≤ W₁(μ, ν)`. The left side is a real number and is
compared in `[0, ∞]` through `ENNReal.ofReal`, which sends negative numbers to `0`.

The Lipschitz constant `1` matches the cost `d(x, y)`; the integrability hypotheses make both
integrals meaningful and are used to split `∫ (f(x) - f(y)) dπ` for each coupling `π`
(`sub_integral_le_transportCost`). Taking the infimum over couplings gives the bound. -/
-- BEGIN READER sub_integral_le_W1
theorem sub_integral_le_W1 [PseudoMetricSpace X] (μ ν : Measure X) (f : X → ℝ)
    (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) ≤ W1 μ ν :=
  le_iInf₂ fun _ hπ => sub_integral_le_transportCost hπ hf hμ hν
-- END READER sub_integral_le_W1

/-- **Example on the line.** `W₁(½ δ₀ + ½ δ₁, δ_{1/2}) = 1/2`.

Upper bound: the plan `x ↦ (x, 1/2)` sends all the mass to `1/2`; it is a coupling because
the first measure has total mass `½ + ½ = 1`, and its cost is `½ · ½ + ½ · ½ = ½`.
Lower bound: the `1`-Lipschitz test function `f(x) = |x - 1/2|` has
`∫ f d(½ δ₀ + ½ δ₁) - ∫ f dδ_{1/2} = ½ - 0`, so weak duality gives `W₁ ≥ ½`. -/
-- BEGIN READER W1_example
theorem W1_example :
    W1 ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      (Measure.dirac (2⁻¹ : ℝ)) = 2⁻¹ := by
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have e0 : edist (0 : ℝ) 2⁻¹ = 2⁻¹ := by
    rw [edist_dist, Real.dist_eq]
    norm_num [h2]
  have e1 : edist (1 : ℝ) 2⁻¹ = 2⁻¹ := by
    rw [edist_dist, Real.dist_eq]
    norm_num [h2]
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) with hμdef
  have hm : Measurable (fun x : ℝ => (x, (2⁻¹ : ℝ))) := measurable_id.prodMk measurable_const
  have hint : ∀ g : ℝ → ℝ, Integrable g μ := fun g => by
    simp [μ, integrable_add_measure, integrable_dirac, Integrable.smul_measure]
  apply le_antisymm
  · have hc : IsCoupling μ (Measure.dirac (2⁻¹ : ℝ)) (μ.map fun x => (x, (2⁻¹ : ℝ))) := by
      constructor
      · rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
      · rw [Measure.map_map measurable_snd hm]
        simp only [Function.comp_def, measurable_const, Measure.map_add, aemeasurable_const,
          Measure.map_smul, Measure.map_dirac', μ]
        rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
    refine (W1_le_transportCost hc).trans ((lintegral_map_le _ hm.aemeasurable).trans ?_)
    rw [hμdef, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, e0, e1, smul_eq_mul, ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  · have hf : LipschitzWith 1 (fun x : ℝ => |x - 2⁻¹|) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by congr 1; ring)
    refine le_trans (le_of_eq ?_)
      (sub_integral_le_W1 μ _ _ hf (hint _) (integrable_dirac (by simp)))
    rw [integral_dirac, integral_add_measure]
    · simp only [integral_smul_measure, integral_dirac]
      norm_num [h2]
    all_goals exact (integrable_dirac (by simp)).smul_measure (by simp)
-- END READER W1_example

end RicciFlow.MeasureTheory.W1Coupling
