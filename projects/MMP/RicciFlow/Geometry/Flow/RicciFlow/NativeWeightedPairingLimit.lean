/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBianchiTest

/-! # Removing compact tests against a changing density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Weighted compact tests may depend on the slice. C is the fixed
square weight, E and e control the approximating and limiting scalars. -/
def nativeWeightedSlice (B : ℝ) (C : X → ℝ) (E : ℕ → X → ℝ) (e : X → ℝ)
    (F : ℕ → X → ℝ) (f : X → ℝ) (K : ℕ → X → ℝ) (k : X → ℝ) : Prop :=
  (∀ j, AEStronglyMeasurable (F j) μ ∧ (∀ᵐ x ∂μ, (F j x) ^ 2 ≤ C x * E j x)) ∧
  AEStronglyMeasurable f μ ∧ (∀ᵐ x ∂μ, (f x) ^ 2 ≤ C x * e x) ∧
  (∀ j, AEStronglyMeasurable (K j) μ ∧ (∀ᵐ x ∂μ, |K j x| ≤ B)) ∧
  AEStronglyMeasurable k μ ∧ (∀ᵐ x ∂μ, |k x| ≤ B) ∧ TendstoInMeasure μ K atTop k ∧
  ∃ P : ℕ → X → ℝ,
    (∀ n, AEStronglyMeasurable (P n) μ ∧ (∀ᵐ x ∂μ, |P n x| ≤ B)) ∧
    (∀ᵐ x ∂μ, Tendsto (fun n => P n x) atTop (𝓝 (k x))) ∧
    ∀ n, Tendsto (fun j => ∫ x, P n x * F j x ∂μ) atTop (𝓝 (∫ x, P n x * f x ∂μ))

/-- No derivative of the varying density or of a cutoff enters the bound. -/
def nativeWeightedPairingLimitContract : Prop :=
  ∀ (B : ℝ) (C : X → ℝ) (E : ℕ → X → ℝ) (e : X → ℝ)
    (F : ℕ → X → ℝ) (f : X → ℝ) (K : ℕ → X → ℝ) (k : X → ℝ),
    0 ≤ B → Integrable C μ → (∀ᵐ x ∂μ, 0 ≤ C x) →
    (∀ j, Integrable (E j) μ ∧ (∀ᵐ x ∂μ, 0 ≤ E j x)) →
    Integrable e μ → (∀ᵐ x ∂μ, 0 ≤ e x) → nativeWeightedSlice μ B C E e F f K k →
    let d := fun j => |(∫ x, K j x * F j x ∂μ) - ∫ x, k x * f x ∂μ|
    let w := fun j => (∫ x, E j x ∂μ) + ∫ x, e x ∂μ
    Integrable (fun x => k x * f x) μ ∧
    |∫ x, k x * f x ∂μ| ≤ (∫ x, e x ∂μ) + B ^ 2 * (∫ x, C x ∂μ) ∧
    (∀ j, Integrable (fun x => K j x * F j x) μ) ∧
    ∀ δ : ℝ, 0 < δ →
      (∀ j, d j ≤ δ * w j + 2 * B ^ 2 * (∫ x, C x ∂μ) / δ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, d j ≤ δ * w j + ε

private lemma cost_ineq {a f e m δ : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m)
    (hf : (a * f) ^ 2 ≤ m * e) (hd : 0 < δ) :
    |a * f| ≤ δ * e + m / δ := by
  let p := δ * e
  let q := m / δ
  have hp : 0 ≤ p := mul_nonneg hd.le he
  have hq : 0 ≤ q := div_nonneg hm hd.le
  have h : p * q = m * e := by unfold p q; field_simp
  apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg hp hq)).mp
  rw [sq_abs]
  apply hf.trans
  rw [← h]
  nlinarith only [sq_nonneg p, sq_nonneg q, mul_nonneg hp hq]

private lemma weighted_cost {a f e M : X → ℝ} {δ : ℝ} (hd : 0 < δ)
    (ha : AEStronglyMeasurable a μ) (hf : AEStronglyMeasurable f μ)
    (he : Integrable e μ) (hn : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hi : Integrable M μ) (hp : ∀ᵐ x ∂μ, 0 ≤ M x)
    (hb : ∀ᵐ x ∂μ, (a x * f x) ^ 2 ≤ M x * e x) :
    Integrable (fun x => a x * f x) μ ∧
      |∫ x, a x * f x ∂μ| ≤ δ * (∫ x, e x ∂μ) + (∫ x, M x ∂μ) / δ := by
  have h : ∀ᵐ x ∂μ, ‖a x * f x‖ ≤ δ * e x + M x / δ := by
    filter_upwards [hn, hp, hb] with x hx hy hz
    rw [Real.norm_eq_abs]
    exact cost_ineq hx hy hz hd
  have hI := (he.const_mul δ).add (hi.div_const δ)
  have hF : Integrable (fun x => a x * f x) μ := hI.mono' (ha.mul hf) h
  refine ⟨hF, ?_⟩
  rw [← Real.norm_eq_abs, ← integral_const_mul, ← integral_div,
    ← integral_add (he.const_mul δ) (hi.div_const δ)]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hF.norm hI h)

private lemma capped_cost {a f e C : X → ℝ} {δ B : ℝ} (hd : 0 < δ)
    (hi : Integrable C μ) (hp : ∀ᵐ x ∂μ, 0 ≤ C x)
    (he : Integrable e μ) (hn : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, f x ^ 2 ≤ C x * e x)
    (ha : AEStronglyMeasurable a μ ∧ ∀ᵐ x ∂μ, |a x| ≤ B) :
    Integrable (fun x => a x * f x) μ ∧
      |∫ x, a x * f x ∂μ| ≤ δ * (∫ x, e x ∂μ) + B ^ 2 * (∫ x, C x ∂μ) / δ := by
  rw [← integral_const_mul (B ^ 2)]
  refine weighted_cost μ hd ha.1 hf he hn (hi.const_mul (B ^ 2))
    (hp.mono fun _ h => mul_nonneg (sq_nonneg _) h) ?_
  filter_upwards [hb, ha.2] with x hx hy
  rw [mul_pow, mul_assoc]
  exact mul_le_mul (sq_le_sq.mpr (hy.trans (le_abs_self _))) hx (sq_nonneg _) (sq_nonneg _)

private lemma diff_dom {B : ℝ} {C a p : X → ℝ} (hp : ∀ᵐ x ∂μ, 0 ≤ C x)
    (ha : ∀ᵐ x ∂μ, |a x| ≤ B) (hb : ∀ᵐ x ∂μ, |p x| ≤ B) :
    ∀ᵐ x ∂μ, ‖(a x - p x) ^ 2 * C x‖ ≤ (B + B) ^ 2 * C x := by
  filter_upwards [hp, ha, hb] with x hc hx hy
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hc)]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    (((abs_sub _ _).trans (add_le_add hx hy)).trans (le_abs_self _))) hc

private lemma test_difference {a p f e C : X → ℝ} {δ B : ℝ} (hd : 0 < δ)
    (hi : Integrable C μ) (hp : ∀ᵐ x ∂μ, 0 ≤ C x)
    (he : Integrable e μ) (hn : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, f x ^ 2 ≤ C x * e x)
    (ha : AEStronglyMeasurable a μ ∧ ∀ᵐ x ∂μ, |a x| ≤ B)
    (ht : AEStronglyMeasurable p μ ∧ ∀ᵐ x ∂μ, |p x| ≤ B) :
    |(∫ x, a x * f x ∂μ) - ∫ x, p x * f x ∂μ| ≤
      δ * (∫ x, e x ∂μ) + (∫ x, (a x - p x) ^ 2 * C x ∂μ) / δ := by
  have hM : Integrable (fun x => (a x - p x) ^ 2 * C x) μ :=
    (hi.const_mul _).mono' (((ha.1.sub ht.1).pow 2).mul hi.1) (diff_dom μ hp ha.2 ht.2)
  rw [← integral_sub (capped_cost μ hd hi hp he hn hf hb ha).1
    (capped_cost μ hd hi hp he hn hf hb ht).1]
  simp only [← sub_mul]
  refine (weighted_cost μ hd (ha.1.sub ht.1) hf he hn hM
    (hp.mono fun _ h => mul_nonneg (sq_nonneg _) h) ?_).2
  filter_upwards [hb] with x hx
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

private lemma weight_limit {B : ℝ} {C k p : X → ℝ} {K : ℕ → X → ℝ}
    (hi : Integrable C μ) (hp : ∀ᵐ x ∂μ, 0 ≤ C x)
    (hK : ∀ j, AEStronglyMeasurable (K j) μ ∧ ∀ᵐ x ∂μ, |K j x| ≤ B)
    (hk : TendstoInMeasure μ K atTop k)
    (ht : AEStronglyMeasurable p μ ∧ ∀ᵐ x ∂μ, |p x| ≤ B) :
    Tendsto (fun j => ∫ x, (K j x - p x) ^ 2 * C x ∂μ)
      atTop (𝓝 (∫ x, (k x - p x) ^ 2 * C x ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, _, hτ⟩ := (hk.comp hσ).exists_seq_tendsto_ae
  refine ⟨τ, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun x => (B + B) ^ 2 * C x)
    (fun n => (((hK (σ (τ n))).1.sub ht.1).pow 2).mul hi.1) (hi.const_mul _)
  · exact fun n => diff_dom μ hp (hK (σ (τ n))).2 ht.2
  filter_upwards [hτ] with x hx
  exact ((hx.sub_const (p x)).pow 2).mul_const (C x)

private lemma test_cost_limit {B : ℝ} {C k : X → ℝ} {P : ℕ → X → ℝ}
    (hi : Integrable C μ) (hp : ∀ᵐ x ∂μ, 0 ≤ C x)
    (hk : AEStronglyMeasurable k μ ∧ ∀ᵐ x ∂μ, |k x| ≤ B)
    (ht : ∀ n, AEStronglyMeasurable (P n) μ ∧ ∀ᵐ x ∂μ, |P n x| ≤ B)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => P n x) atTop (𝓝 (k x))) :
    Tendsto (fun n => ∫ x, (k x - P n x) ^ 2 * C x ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero X ℝ (μ := μ)]
  apply tendsto_integral_of_dominated_convergence (fun x => (B + B) ^ 2 * C x)
    (fun n => ((hk.1.sub (ht n).1).pow 2).mul hi.1) (hi.const_mul _)
  · exact fun n => diff_dom μ hp hk.2 (ht n).2
  filter_upwards [hl] with x hx
  simpa only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, sub_self,
    zero_pow (by decide : 2 ≠ 0), zero_mul] using
    ((hx.const_sub (k x)).pow 2).mul_const (C x)

/-- Choose one compact test index per slice after fixing the desired
residual. Then let the domain vary, keeping the test fixed. -/
theorem native_weighted_pairing_limit : nativeWeightedPairingLimitContract μ := by
  intro B C E e F f K k _ hi hp hE he hn hs d w
  obtain ⟨hF, hf, hb, hK, hm, hc, ht, P, hP, hl, htest⟩ := hs
  have hk := And.intro hm hc
  have h₁ := capped_cost μ one_pos hi hp he hn hf hb hk
  have h₂ (δ : ℝ) (hd : 0 < δ) (j : ℕ) :=
    capped_cost μ hd hi hp (hE j).1 (hE j).2 (hF j).1 (hF j).2 (hK j)
  refine ⟨h₁.1, by simpa only [one_mul, div_one] using h₁.2, fun j => (h₂ 1 one_pos j).1, ?_⟩
  intro δ hd
  constructor
  · intro j
    apply (abs_sub _ _).trans
    refine (add_le_add (h₂ δ hd j).2 (capped_cost μ hd hi hp he hn hf hb hk).2).trans ?_
    unfold w
    exact le_of_eq (by ring)
  intro ε hε
  let D := fun n => (∫ x, (k x - P n x) ^ 2 * C x ∂μ) / δ
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [zero_div] using (test_cost_limit μ hi hp hk hP hl).div_const δ
  obtain ⟨n, hn'⟩ := (hD.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  have hL : Tendsto (fun j => (∫ x, (K j x - P n x) ^ 2 * C x ∂μ) / δ)
      atTop (𝓝 (D n)) := (weight_limit μ hi hp hK ht (hP n)).div_const δ
  have hsmall : D n < ε / 2 := by linarith only [hn', hε]
  filter_upwards [hL.eventually (gt_mem_nhds hsmall),
    (Metric.tendsto_nhds.mp (htest n)) (ε / 4) (by positivity)] with j hj hj'
  have ha := test_difference μ hd hi hp (hE j).1 (hE j).2 (hF j).1 (hF j).2 (hK j) (hP n)
  have hz := test_difference μ hd hi hp he hn hf hb hk (hP n)
  rw [Real.dist_eq] at hj'
  let a := ∫ x, K j x * F j x ∂μ
  let b := ∫ x, k x * f x ∂μ
  let s := ∫ x, P n x * F j x ∂μ
  let t := ∫ x, P n x * f x ∂μ
  have hu : |a - b| ≤ |a - s| + |s - t| + |b - t| := by
    rw [abs_sub_comm b t]
    exact (abs_sub_le a t b).trans (add_le_add_left (abs_sub_le a s t) _)
  apply hu.trans
  unfold w
  dsimp only [a, b, s, t, D] at *
  linarith only [ha, hz, hj, hj', hn']

end DifferentialGeometry.PDE.RicciFlow
end
