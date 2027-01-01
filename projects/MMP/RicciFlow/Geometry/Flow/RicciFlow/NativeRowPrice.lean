/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEndpointCost

/-! # Integrate the signed price under one base probability -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Each capped test uses its own comparison probability. The common
threshold for the scalar tests has already absorbed one unit of error. -/
def nativeRowPriceContract : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (μ : ℕ → Measure Ω),
    IsProbabilityMeasure ν → ∀ (L : ℕ) (R c C A N D P : ℝ),
    0 < R → 0 ≤ c → 0 ≤ C → (L : ℝ) ≤ A → 0 ≤ N → IsProbabilityMeasure (μ L) →
    ∀ X F χ θ τ Q : Ω → ℝ, Measurable X → Measurable F → Measurable τ →
    (∀ x, F x ∈ Icc 0 A) → (∀ x, 0 ≤ τ x ∧ 6 + A + τ x ≤ N) →
    Integrable F ν → Integrable (fun x => A - F x) (μ L) →
    (∫ x, F x ∂ν) ≤ D → (∫ x, A - F x ∂μ L) ≤ D →
    Integrable τ ν → (∫ x, τ x ∂ν) ≤ P →
    (∀ j ≤ L, Integrable τ (μ j) ∧ (∫ x, τ x ∂μ j) ≤ P) →
    Integrable (fun x => 1 - χ x) ν → Integrable (fun x => 1 - θ x) ν →
    (A - L) * ((∫ x, 1 - χ x ∂ν) + (∫ x, 1 - θ x ∂ν)) ≤ 2 →
    Integrable Q ν → 1 / 2 ≤ (∫ x, Q x ∂ν) →
    (∀ j ≤ L, ∀ Z : Ω → ℝ, Measurable Z → (∀ x, Z x ∈ Icc 0 N) →
      (∫ x, nativeCappedShift L j (X x) * Z x ∂ν) ≤ 2 * (∫ x, Z x ∂μ j) + 1) →
    let J := fun x => nativeProfileMajorant L R c C A (X x) (F x) (χ x) (θ x) (τ x) (Q x)
    Integrable J ν ∧ (∫ x, J x ∂ν) ≤
      C * (3 * (6 + D + P) + 1) + c * (2 * P + 1) * ((L : ℝ) + 1) / R + 1 - (A - L) / 4

private lemma capped_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (L j : ℕ) (X Z : Ω → ℝ) (N : ℝ)
    (hx : Measurable X) (hz : Measurable Z) (hb : ∀ x, Z x ∈ Icc 0 N) :
    Integrable (fun x => nativeCappedShift L j (X x) * Z x) ν := by
  have hm : Measurable (fun x => nativeCappedShift L j (X x) * Z x) := by
    unfold nativeCappedShift
    fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable
    (Real.exp ((L : ℝ) ^ 2 / 4 + 3 * L) * N)
  filter_upwards with x
  have ht : 0 ≤ nativeCappedShift L j (X x) := le_min (Real.exp_pos _).le (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg ht (hb x).1)]
  exact mul_le_mul (min_le_right _ _) (hb x).2 (hb x).1 (Real.exp_pos _).le

private lemma base_price {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (F τ : Ω → ℝ) (D P : ℝ)
    (hf : Integrable F ν) (ht : Integrable τ ν)
    (hd : (∫ x, F x ∂ν) ≤ D) (hp : (∫ x, τ x ∂ν) ≤ P) :
    Integrable (fun x => 6 + F x + τ x) ν ∧ (∫ x, 6 + F x + τ x ∂ν) ≤ 6 + D + P := by
  have hi : Integrable (fun x => 6 + F x) ν := (integrable_const _).add hf
  refine ⟨hi.add ht, ?_⟩
  rw [integral_add hi ht, integral_add (integrable_const _) hf, integral_const,
    probReal_univ, one_smul]
  exact add_le_add (add_le_add le_rfl hd) hp

private lemma interior_price {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (L : ℕ) (V : ℕ → Ω → ℝ) (P : ℝ)
    (h : ∀ j ≤ L, Integrable (V j) ν ∧ (∫ x, V j x ∂ν) ≤ 2 * P + 1) :
    let S := fun x => ∑ j ∈ Finset.range (L + 1), V j x
    Integrable S ν ∧ (∫ x, S x ∂ν) ≤ ((L : ℝ) + 1) * (2 * P + 1) := by
  intro S
  have hi (j) (hj : j ∈ Finset.range (L + 1)) := h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨integrable_finsetSum _ (fun j hj => (hi j hj).1), ?_⟩
  unfold S
  rw [integral_finsetSum _ (fun j hj => (hi j hj).1)]
  refine (Finset.sum_le_sum (fun j hj => (hi j hj).2)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    le_refl]

/-- The final shift sees the complementary clipped moment. The interior
sum incurs the same potential budget at each of its L+1 centers. -/
theorem native_row_price : nativeRowPriceContract := by
  intro Ω _ ν μ hν L R c C A N D P hr hc hC hA _ hμ X F χ θ τ Q hx hf ht
    hb hτ hi hj hd hd' hit hp hpt hχ hθ hl hq hmass hshift J
  let Z := fun x => 6 + (A - F x) + τ x
  have hz : Measurable Z := by unfold Z; fun_prop
  have hz' (x) : Z x ∈ Icc 0 N := by
    unfold Z
    constructor <;> linarith only [(hb x).1, (hb x).2, (hτ x).1, (hτ x).2]
  have ht' (x) : τ x ∈ Icc 0 N :=
    ⟨(hτ x).1, by linarith only [(hτ x).2, (hb x).1, (hb x).2]⟩
  obtain ⟨hi₁, hu₁⟩ := base_price ν F τ D P hi hit hd hp
  have hu₂ := (base_price (μ L) (fun x => A - F x) τ D P hj
    (hpt L le_rfl).1 hd' (hpt L le_rfl).2).2
  let W := fun x => nativeCappedShift L L (X x) * Z x
  have hi₂ : Integrable W ν := capped_integrable ν L L X Z N hx hz hz'
  have hW : (∫ x, W x ∂ν) ≤ 2 * (6 + D + P) + 1 :=
    (hshift L le_rfl Z hz hz').trans
      (add_le_add (mul_le_mul_of_nonneg_left hu₂ (by norm_num)) le_rfl)
  let V := fun (j : ℕ) x => nativeCappedShift L j (X x) * τ x
  obtain ⟨hi₃, hu₃⟩ := interior_price ν L V P (fun j h => ⟨capped_integrable ν L j X τ N hx ht ht',
    (hshift j h τ ht ht').trans
      (add_le_add (mul_le_mul_of_nonneg_left (hpt j h).2 (by norm_num)) le_rfl)⟩)
  have h12 : Integrable (fun x => C * (6 + F x + τ x) + C * W x) ν :=
    (hi₁.const_mul C).add (hi₂.const_mul C)
  have h3 := hi₃.const_mul (c / R)
  have h123 : Integrable (fun x => C * (6 + F x + τ x) + C * W x +
      c / R * ∑ j ∈ Finset.range (L + 1), V j x) ν := h12.add h3
  have hχθ : Integrable (fun x => (1 - χ x) + (1 - θ x)) ν := hχ.add hθ
  have h4 : Integrable (fun x => (A - L) / 2 * ((1 - χ x) + (1 - θ x) - Q x)) ν :=
    (hχθ.sub hq).const_mul ((A - L) / 2)
  refine ⟨h123.add h4, ?_⟩
  change (∫ x, C * (6 + F x + τ x) + C * W x +
    c / R * (∑ j ∈ Finset.range (L + 1), V j x) +
    (A - L) / 2 * ((1 - χ x) + (1 - θ x) - Q x) ∂ν) ≤ _
  rw [integral_add h123 h4, integral_add h12 h3,
    integral_add (hi₁.const_mul C) (hi₂.const_mul C), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_sub hχθ hq,
    integral_add hχ hθ]
  have hmid := mul_le_mul_of_nonneg_left hu₃ (div_nonneg hc hr.le)
  rw [show c / R * (((L : ℝ) + 1) * (2 * P + 1)) =
    c * (2 * P + 1) * ((L : ℝ) + 1) / R by ring] at hmid
  linarith only [hl, mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hA),
    mul_le_mul_of_nonneg_left hu₁ hC, mul_le_mul_of_nonneg_left hW hC, hmid]

end DifferentialGeometry.PDE.RicciFlow
end
