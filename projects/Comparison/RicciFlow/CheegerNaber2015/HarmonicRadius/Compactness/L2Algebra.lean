/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.StrongL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Linear combinations and bounded products of strongly convergent L² fields -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : ℕ → X → ℝ} {g k : X → ℝ}

theorem StrongL2.add (H : StrongL2 μ f g) (J : StrongL2 μ h k) :
    StrongL2 μ (fun i => f i + h i) (g + k) := by
  apply StrongL2.of_toLp (fun i => (H.source i).add (J.source i)) (H.limit.add J.limit)
  exact H.toLp.add J.toLp

theorem StrongL2.sub (H : StrongL2 μ f g) (J : StrongL2 μ h k) :
    StrongL2 μ (fun i => f i - h i) (g - k) := by
  apply StrongL2.of_toLp (fun i => (H.source i).sub (J.source i)) (H.limit.sub J.limit)
  exact H.toLp.sub J.toLp

theorem StrongL2.const_mul (c : ℝ) (H : StrongL2 μ f g) :
    StrongL2 μ (fun i x => c * f i x) (fun x => c * g x) := by
  apply StrongL2.of_toLp (fun i => (H.source i).const_smul c) (H.limit.const_smul c)
  exact H.toLp.const_smul c

theorem StrongL2.finsetSum {ι : Type*} (s : Finset ι) {F : ι → ℕ → X → ℝ} {G : ι → X → ℝ}
    (hF : ∀ a ∈ s, StrongL2 μ (F a) (G a)) :
    StrongL2 μ (fun i x => ∑ a ∈ s, F a i x) (fun x => ∑ a ∈ s, G a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (StrongL2.const (μ := μ) (MemLp.zero' (α := X) (ε := ℝ) (p := 2)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)))

theorem StrongL2.bound_limit (H : StrongL2 μ f g) {B : ℝ} (hB : ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ B) :
    ∀ᵐ x ∂μ, |g x| ≤ B := by
  obtain ⟨σ, _, hc⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) H.tendsto)
  filter_upwards [ae_all_iff.2 hB, hc] with x hx hh
  exact le_of_tendsto hh.abs (Eventually.of_forall fun i => hx (σ i))

theorem StrongL2.mul_bounded (H : StrongL2 μ f g) (J : StrongL2 μ h k) {B D : ℝ}
    (hB : ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ B) (hD : ∀ᵐ x ∂μ, |k x| ≤ D) :
    StrongL2 μ (fun i => f i * h i) (g * k) := by
  have hb' := H.bound_limit hB
  have mul_bound (a b : X → ℝ) {C : ℝ} (hb : ∀ᵐ x ∂μ, |a x| ≤ C) :
      ∀ᵐ x ∂μ, ‖(a * b) x‖ ≤ C * ‖b x‖ := hb.mono fun x hx =>
    (abs_mul (a x) (b x)).le.trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have mul_bound' (a b : X → ℝ) {C : ℝ} (hb : ∀ᵐ x ∂μ, |b x| ≤ C) :
      ∀ᵐ x ∂μ, ‖(a * b) x‖ ≤ C * ‖a x‖ := by simpa only [mul_comm a b] using mul_bound b a hb
  refine ⟨fun i => (J.source i).of_le_mul
    ((H.source i).aestronglyMeasurable.mul (J.source i).aestronglyMeasurable)
    (mul_bound _ _ (hB i)), J.limit.of_le_mul
      (H.limit.aestronglyMeasurable.mul J.limit.aestronglyMeasurable)
      (mul_bound _ _ hb'), ?_⟩
  let E (i) := eLpNorm (h i - k) 2 μ
  let F (i) := eLpNorm (f i - g) 2 μ
  have hlim : Tendsto (fun i => ENNReal.ofReal B * E i + ENNReal.ofReal D * F i) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) J.tendsto (Or.inr ENNReal.ofReal_ne_top))
        |>.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal D) H.tendsto
          (Or.inr ENNReal.ofReal_ne_top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
  intro i
  have heq : f i * h i - g * k = f i * (h i - k) + (f i - g) * k := by ring
  change eLpNorm (f i * h i - g * k) 2 μ ≤ _
  rw [heq]
  apply (eLpNorm_add_le (by norm_num)).trans
  apply add_le_add
  · apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((H.source i).aestronglyMeasurable.mul
      ((J.source i).aestronglyMeasurable.sub J.limit.aestronglyMeasurable))
    exact mul_bound _ _ (hB i)
  · apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((H.source i).aestronglyMeasurable.sub
      H.limit.aestronglyMeasurable).mul J.limit.aestronglyMeasurable)
    exact mul_bound' _ _ hD

theorem StrongL2.fixed_mul (H : StrongL2 μ f g) {w : X → ℝ} {B : ℝ}
    (hw : AEStronglyMeasurable w μ) (hB : ∀ᵐ x ∂μ, |w x| ≤ B) :
    StrongL2 μ (fun i => w * f i) (w * g) := by
  have hm (v : X → ℝ) : ∀ᵐ x ∂μ, ‖(w * v) x‖ ≤ B * ‖v x‖ := hB.mono fun x hx =>
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  refine ⟨fun i => (H.source i).of_le_mul (hw.mul (H.source i).aestronglyMeasurable) (hm _),
    H.limit.of_le_mul (hw.mul H.limit.aestronglyMeasurable) (hm _), ?_⟩
  have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) H.tendsto
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
  intro i
  change eLpNorm (w * f i - w * g) 2 μ ≤ _
  rw [← mul_sub]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hw.mul ((H.source i).aestronglyMeasurable.sub H.limit.aestronglyMeasurable)) (hm _) 2

end DifferentialGeometry.HarmonicRadius
