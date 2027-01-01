/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockMaximum

/-! # Finite affine clocks and a strict pole -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The scalar trial uses only proper bounds for the potential.
The speed may be unbounded near the omitted set. -/
def nativeDiscClockTrialContract : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    (f v : ℝ → X → ℝ) (L : X → ℝ) (s a l : ι → ℝ) (T r b K η d : ℝ),
    ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (v t x) t) →
    (∀ p q : ℝ, 0 < p → p ≤ q → q < T →
      ∃ C : ℝ, ∀ t ∈ Icc p q, ∀ x, |f t x| ≤ C) →
    Continuous L → (∀ x, L x ≤ 0) → 0 < η → 0 ≤ b → 0 < r → r + b < T →
    (∀ i, 0 ≤ a i) → (∀ i, 0 < l i) → (∀ i, 0 < s i) →
    (∀ i, s i + l i * b < T) → (∀ x, (∑ i, a i * f (s i) x) ≤ f r x + K) →
    let D := ∑ i, a i * l i * (d * Real.log (l i))
    let W := fun t x => (∑ i, a i * f (s i + l i * t) x) + η * L x - f (r + t) x -
      (K + t * (D + η))
    ContinuousOn (fun p : ℝ × X => W p.1 p.2) (Icc 0 b ×ˢ univ) ∧
    (∃ B : ℝ, ∀ t ∈ Icc 0 b, ∀ x, W t x ≤ B + η * L x) ∧ (∀ x, W 0 x ≤ 0) ∧
    ∀ t ∈ Ioc 0 b, ∀ x, HasDerivAt (fun u => W u x)
      ((∑ i, a i * l i * (v (s i + l i * t) x - d * Real.log (l i))) - v (r + t) x - η) t

variable {X : Type*} [TopologicalSpace X]

private lemma clock_range {T p l b t : ℝ} (hp : 0 < p) (hl : 0 < l)
    (hb : p + l * b < T) (ht : t ∈ Icc 0 b) :
    p + l * t ∈ Ioo 0 T :=
  ⟨add_pos_of_pos_of_nonneg hp (mul_nonneg hl.le ht.1),
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hl.le) _) hb⟩

private lemma clock_cont {T p l b : ℝ} {f : ℝ → X → ℝ}
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hp : 0 < p) (hl : 0 < l) (hb : p + l * b < T) :
    ContinuousOn (fun z : ℝ × X => f (p + l * z.1) z.2) (Icc 0 b ×ˢ univ) := by
  exact hf.comp (f := fun z : ℝ × X => (p + l * z.1, z.2))
    (by fun_prop) (fun _ h => ⟨clock_range hp hl hb h.1, mem_univ _⟩)

private lemma clock_chain (f : ℝ → ℝ) (p l t a v : ℝ)
    (h : HasDerivAt f v (p + l * t)) :
    HasDerivAt (fun u => a * f (p + l * u)) (a * l * v) t := by
  have hl : HasDerivAt (fun u => p + l * u) l t := by
    simpa using (((hasDerivAt_id' t).const_mul l).const_add p)
  rw [mul_assoc, mul_comm l v]
  exact (h.comp t hl).const_mul a

/-- Build the entire comparison function on a closed proper
window. Each input is bounded on its own time range. -/
theorem native_disc_clock_trial : nativeDiscClockTrialContract := by
  intro X _ ι _ f v L s a l T r b K η d hf hd hu hc hn hη hb hr ht ha hl hs he hi D W
  have hr' : r + 1 * b < T := by simpa using ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₁ := clock_cont hf hr one_pos hr'
    simp only [one_mul] at h₁
    apply ContinuousOn.sub _ (by fun_prop)
    refine ContinuousOn.sub (ContinuousOn.add ?_ (by fun_prop)) h₁
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (clock_cont hf (hs i) (hl i) (he i))
  · choose C hC using fun i => hu (s i) (s i + l i * b) (hs i)
      (le_add_of_nonneg_right (mul_nonneg (hl i).le hb)) (he i)
    obtain ⟨B, hB⟩ := hu r (r + b) hr (le_add_of_nonneg_right hb) ht
    refine ⟨(∑ i, a i * C i) + B - K + b * |D + η|, ?_⟩
    intro t h x
    have hw : (∑ i, a i * f (s i + l i * t) x) ≤ ∑ i, a i * C i := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hC i _ ?_ x)) (ha i)
      exact ⟨le_add_of_nonneg_right (mul_nonneg (hl i).le h.1),
        add_le_add_right (mul_le_mul_of_nonneg_left h.2 (hl i).le) _⟩
    have hq := (neg_le_abs _).trans (hB (r + t)
      ⟨le_add_of_nonneg_right h.1, add_le_add_right h.2 _⟩ x)
    have hz := (mul_le_mul_of_nonneg_left (neg_le_abs (D + η)) h.1).trans
      (mul_le_mul_of_nonneg_right h.2 (abs_nonneg _))
    dsimp only [W]
    linarith only [hw, hq, hz]
  · intro x
    simp only [W, mul_zero, add_zero, zero_mul]
    linarith only [hi x, mul_nonpos_of_nonneg_of_nonpos hη.le (hn x)]
  · intro t h x
    have hi' : t ∈ Icc 0 b := Ioc_subset_Icc_self h
    have h₁ : HasDerivAt (fun u => ∑ i, a i * f (s i + l i * u) x)
        (∑ i, a i * l i * v (s i + l i * t) x) t := by
      apply HasDerivAt.fun_sum
      exact fun i _ => clock_chain (fun z => f z x) _ _ _ _ _
        (hd _ (clock_range (hs i) (hl i) (he i) hi') x)
    have h₂ : HasDerivAt (fun u => f (r + u) x) (v (r + t) x) t := by
      have hrt := clock_range hr one_pos hr' hi'
      simpa only [one_mul] using
        clock_chain (fun z => f z x) r 1 t 1 _ (hd _ hrt x)
    have h₃ : HasDerivAt (fun u => K + u * (D + η)) (D + η) t := by
      simpa using (((hasDerivAt_id' t).mul_const (D + η)).const_add K)
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hdiff := (((h₁.add_const (η * L x)).sub h₂).sub h₃)
    convert hdiff using 1
    dsimp only [D]
    ring

end DifferentialGeometry.PDE.RicciFlow
end
