/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedOverlap
import OriginalBallAtlasSources

/-! # Oscillation from local comparisons in different measures -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Set v = sup u - u and W = sup u - inf u. Each chart may use
its own pushforward of Euclidean volume, on a slightly larger set.
Only the chart containing the minimum of u needs exponential mass. -/
def nativeFixedOscillationContract : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] [MeasurableSpace M] {N : ℕ}
    (U : Fin N → Set M) (μ : Fin N → Measure M) [∀ i, IsFiniteMeasure (μ i)],
    (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) → (∀ i, MeasurableSet (U i)) →
    (∀ x, ∃ i, x ∈ U i) → (∀ i j, (U i ∩ U j).Nonempty → 0 < (μ i).real (U j)) →
    ∀ P c D : ℝ, 0 < P → 0 < c → 0 ≤ D →
    ∃ C : ℝ, ∀ (v : M → ℝ) (W : ℝ), (∀ x, 0 ≤ v x ∧ v x ≤ W) →
      (∃ x, v x = 0) → (∃ y, v y = W) →
      (∀ i, Integrable v (μ i)) →
      (∀ i, ∀ x ∈ U i, (∫ z, v z ∂μ i) ≤ D * (1 + v x)) →
      (∀ i, ∀ y ∈ U i, v y = W →
        c ≤ ∫ z, Real.exp (-P * (W - v z)) ∂μ i) →
      W ≤ C

private theorem overlap_factor {m D a b : ℝ} (hm : 0 < m) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (h : m * b ≤ D * (m + a)) : 1 + b ≤ (1 + D + D / m) * (1 + a) := by
  have hb : b ≤ D + D / m * a := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hm.ne']
    linarith only [h]
  linarith only [hb, ha, mul_nonneg hd ha, div_nonneg hd hm.le]

private theorem exponential_cost {P v W : ℝ} (hp : 0 < P) (hv : 0 ≤ v) (hw : v ≤ W) :
    W * Real.exp (-P * (W - v)) ≤ v + P⁻¹ := by
  let s := W - v
  have hs : 0 ≤ s := sub_nonneg.mpr hw
  have ht : Real.exp (-P * s) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hs)
  have hu : s * Real.exp (-P * s) ≤ P⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    linarith only [Real.add_one_le_exp (P * s)]
  change W * Real.exp (-P * s) ≤ _
  linarith only [hu, mul_le_mul_of_nonneg_left ht hv,
    congrArg (· * Real.exp (-P * s)) (show W = v + s by unfold s; ring)]

/-- Compare first moments in different measures by integrating a
pointwise anchor estimate on an overlap, then test at the other extremum. -/
theorem native_fixed_oscillation : nativeFixedOscillationContract := by
  intro M _ _ _ N U μ _ hu hn hs hc ho P c D hp hpos hd
  let R (a : Fin N → ℝ) := ∃ v : M → ℝ, (∀ x, 0 ≤ v x) ∧ (∀ i, Integrable v (μ i)) ∧
    (∀ i, ∀ x ∈ U i, (∫ z, v z ∂μ i) ≤ D * (1 + v x)) ∧
    ∀ i, a i = 1 + ∫ z, v z ∂μ i
  have hnon (a) (ha : R a) (i) : 0 ≤ a i := by
    obtain ⟨v, hv, _, _, he⟩ := ha
    rw [he]
    exact add_nonneg zero_le_one (integral_nonneg hv)
  have hlocal (i j) (hij : (U i ∩ U j).Nonempty) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a, R a → a j ≤ C * a i := by
    have hm := ho i j hij
    refine ⟨1 + D + D / (μ i).real (U j), by positivity, ?_⟩
    intro a ha
    obtain ⟨v, hv, hi, hb, he⟩ := ha
    rw [he, he]
    apply overlap_factor hm hd (integral_nonneg hv)
    have h₁ : Integrable (fun z => 1 + v z) (μ i) :=
      (integrable_const (1 : ℝ)).add (hi i)
    have h₂ : (∫ _ in U j, (∫ z, v z ∂μ j) ∂μ i) ≤
        ∫ z in U j, D * (1 + v z) ∂μ i :=
      setIntegral_mono_on (integrable_const _) (h₁.const_mul D).integrableOn (hs j) (hb j)
    rw [setIntegral_const, smul_eq_mul, integral_const_mul,
      integral_add (integrable_const _) (hi i).integrableOn, setIntegral_const, smul_eq_mul,
      mul_one] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (setIntegral_le_integral (hi i) (Eventually.of_forall hv))) hd)
  obtain ⟨K, hk, ht⟩ := native_fixed_overlap U hu hn hc R hnon hlocal
  obtain ⟨L, hl⟩ := (Set.finite_range (fun i => (μ i).real univ)).bddAbove
  refine ⟨(K * (1 + D) + L * P⁻¹) / c, ?_⟩
  rintro v W hv ⟨x, hx⟩ ⟨y, hy⟩ hi hb hm
  obtain ⟨i, hxi⟩ := hc x
  obtain ⟨j, hyj⟩ := hc y
  let a (l : Fin N) := 1 + ∫ z, v z ∂μ l
  have ha : R a := ⟨v, fun z => (hv z).1, hi, hb, fun _ => rfl⟩
  have h₁ := hb i x hxi
  rw [hx, add_zero, mul_one] at h₁
  have h₂ : (∫ z, v z ∂μ j) ≤ K * (1 + D) := by
    have h₃ := (ht a ha i j).trans (mul_le_mul_of_nonneg_left
      (show a i ≤ 1 + D from add_le_add le_rfl h₁) hk)
    unfold a at h₃
    linarith only [h₃]
  have hw := (hv y).1.trans_eq hy
  apply (le_div_iff₀ hpos).mpr
  refine (mul_le_mul_of_nonneg_left (hm j y hyj hy) hw).trans ?_
  rw [← integral_const_mul]
  have h₃ : (∫ z, W * Real.exp (-P * (W - v z)) ∂μ j) ≤ ∫ z, v z + P⁻¹ ∂μ j :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg hw (Real.exp_pos _).le)
      ((hi j).add (integrable_const P⁻¹))
      (Eventually.of_forall fun z => exponential_cost hp (hv z).1 (hv z).2)
  rw [integral_add (hi j) (integrable_const P⁻¹), integral_const, smul_eq_mul] at h₃
  exact h₃.trans (add_le_add h₂
    (mul_le_mul_of_nonneg_right (hl (mem_range_self j)) (inv_nonneg.mpr hp.le)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fixed_oscillation))

end DifferentialGeometry.PDE.RicciFlow
end
