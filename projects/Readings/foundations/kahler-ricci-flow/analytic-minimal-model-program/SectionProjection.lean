/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DensityProjection
import RicciFlow.Analysis.Elliptic.KltExponent

/-! # Mixed powers of squared section norms

The analytic input is the integrability of the monomials in the actual
squared norms. Peng Lu's resolved density theorem supplies this input
for reduced distinct primes with simultaneous normal crossing charts.
The two volume comparisons and the identification with the intended
geometric measures are separate matters.
-/

open Filter

namespace Real

/-- Here r is already a squared norm, so there is no further factor of two. -/
theorem jacobian_section_bound {ι : Type*} [Fintype ι] {r : ι → ℝ} {a b : ι → ℝ}
    {p f J A B : ℝ} (hp : 1 < p) (hr : ∀ i, 0 < r i)
    (hf : 0 ≤ f) (hA : 0 ≤ A) (hB : 0 < B)
    (adapted : f ≤ A * ∏ i, r i ^ a i)
    (ambient : B * ∏ i, r i ^ b i ≤ J) :
    J * (f / J) ^ p ≤ A ^ p * B ^ (1 - p) *
      ∏ i, r i ^ (p * a i + (1 - p) * b i) := by
  have pos (u : ι → ℝ) : 0 < ∏ i, r i ^ u i :=
    Finset.prod_pos fun i _ => rpow_pos_of_pos (hr i) _
  have hb := mul_pos hB (pos b)
  rw [jacobian_ratio_power hf (hb.trans_le ambient)]
  refine (mul_le_mul (rpow_le_rpow hf adapted (zero_lt_one.trans hp).le)
    (rpow_le_rpow_of_nonpos hb ambient (sub_nonpos.mpr hp.le))
    (rpow_nonneg (hb.le.trans ambient) _) (rpow_nonneg (hf.trans adapted) _)).trans ?_
  rw [mul_rpow hA (pos a).le, mul_rpow hB.le (pos b).le, mul_mul_mul_comm,
    ← finsetProd_rpow _ _ (fun i _ => rpow_nonneg (hr i).le _),
    ← finsetProd_rpow _ _ (fun i _ => rpow_nonneg (hr i).le _),
    ← Finset.prod_mul_distrib]
  apply le_of_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← rpow_mul (hr i).le, ← rpow_mul (hr i).le, ← rpow_add (hr i)]
  ring_nf

end Real

namespace MeasureTheory

variable {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [Fintype ι] {V : Measure X} {q : X → Y} {r : ι → X → ℝ} {a b : ι → ℝ}
  {f J : X → ℝ} {A B : ℝ}

/-- Use all admissible section monomials to estimate the quotient of two
volumes. Pushing both measures forward loses no exponent. -/
theorem project_section_volumes (η : Measure Z) [IsFiniteMeasure η] (mq : Measurable q)
    (mf : Measurable f) (mj : Measurable J) (mass : Integrable J V)
    (hA : 0 ≤ A) (hB : 0 < B) (ha : ∀ i, -1 < a i)
    (hr : ∀ᵐ x ∂V, ∀ i, 0 < r i x)
    (int : ∀ c : ι → ℝ, (∀ i, -1 < c i) → Integrable (fun x => ∏ i, r i x ^ c i) V)
    (hf : ∀ᵐ x ∂V, 0 ≤ f x ∧ f x ≤ A * ∏ i, r i x ^ a i)
    (hj : ∀ᵐ x ∂V, B * ∏ i, r i x ^ b i ≤ J x) :
    let σ := (V.withDensity (fun x => ENNReal.ofReal (f x))).map q
    let θ := (V.withDensity (fun x => ENNReal.ofReal (J x))).map q
    HasHigherDensity σ θ ∧ HasHigherDensity (σ.prod η) (θ.prod η) := by
  obtain ⟨p, hp, hc⟩ := Real.exists_klt_exponent b ha
  have pos : ∀ᵐ x ∂V, 0 < J x := by
    filter_upwards [hr, hj] with x hx h
    exact (mul_pos hB (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _)).trans_le h
  let W := V.withDensity (fun x => ENNReal.ofReal (J x))
  have : IsFiniteMeasure W := isFiniteMeasure_withDensity_ofReal mass.hasFiniteIntegral
  have nonneg : ∀ᵐ x ∂W, 0 ≤ f x / J x := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hf, pos] with x h h'
    exact div_nonneg h.1 h'.le
  have moment : Integrable (fun x => (f x / J x) ^ p) W := by
    unfold W
    rw [integrable_withDensity_iff_integrable_smul' mj.ennreal_ofReal
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine ((int (fun i => p * a i + (1 - p) * b i) hc).const_mul
      (A ^ p * B ^ (1 - p))).mono' ?_ ?_
    · exact (mj.ennreal_ofReal.ennreal_toReal.mul ((mf.div mj).pow_const _)).aestronglyMeasurable
    filter_upwards [hr, hf, hj, pos] with x hx h h' hjx
    rw [smul_eq_mul, ENNReal.toReal_ofReal hjx.le, Real.norm_of_nonneg
      (mul_nonneg hjx.le (Real.rpow_nonneg (div_nonneg h.1 hjx.le) _))]
    exact Real.jacobian_section_bound (r := fun i => r i x) hp hx h.1 hA hB h.2 h'
  have eq : V.withDensity (fun x => ENNReal.ofReal (f x)) =
      W.withDensity (fun x => ENNReal.ofReal (f x / J x)) := by
    simpa only [W, Measure.map_id, Pi.div_apply] using weighted_ratio_map (f := f)
      measurable_id mj (mf.div mj) pos (Eventually.of_forall fun x => rfl)
  dsimp only
  rw [eq]
  exact project_density_prod η mq (mf.div mj) nonneg hp moment

end MeasureTheory
