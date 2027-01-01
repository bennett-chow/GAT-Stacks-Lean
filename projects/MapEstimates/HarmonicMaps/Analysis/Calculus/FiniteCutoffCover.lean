/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.FiniteSubpartition
import HarmonicMaps.Analysis.Calculus.ScaledCutoff
import HarmonicMaps.Analysis.Normed.UniformPacking
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Finite smooth cutoff covers with uniform scaled derivative bounds

Separated centers and one fixed bump profile produce actual finite subpartitions.
The derivative constants are chosen before the set, the scale, and the cover.
-/
open Set Metric ContinuousLinearMap
open scoped NNReal Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def profile : ContDiffBump (0 : E) := ⟨3, 4, by norm_num, by norm_num⟩

private def rawCutoff (a : E) (r : ℝ) (x : E) : ℝ :=
  (profile : ContDiffBump (0 : E)) (r⁻¹ • (x - a))

private theorem rawCutoff_contDiff (a : E) (r : ℝ) :
    ContDiff ℝ ∞ (rawCutoff a r) :=
  ContDiff.comp (ContDiffBump.contDiff profile)
    ((contDiff_id.sub contDiff_const).const_smul _)

private theorem rawCutoff_mem_Icc (a : E) (r : ℝ) (x : E) :
    rawCutoff a r x ∈ Icc (0 : ℝ) 1 :=
  ⟨ContDiffBump.nonneg profile, ContDiffBump.le_one profile⟩

private theorem rawCutoff_eq_one {a x : E} {r : ℝ} (hr : 0 < r)
    (hx : dist x a ≤ 3 * r) : rawCutoff a r x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  change dist (r⁻¹ • (x - a)) 0 ≤ 3
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm]
  exact (inv_mul_le_iff₀ hr).mpr (by linarith)

private theorem rawCutoff_tsupport {a : E} {r : ℝ} (hr : 0 < r) :
    tsupport (rawCutoff a r) ⊆ closedBall a (4 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hmem : r⁻¹ • (x - a) ∈ Function.support (profile : ContDiffBump (0 : E)) := hx
  rw [ContDiffBump.support_eq, mem_ball, dist_zero_right] at hmem
  change ‖r⁻¹ • (x - a)‖ < 4 at hmem
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm] at hmem
  exact ((inv_mul_lt_iff₀ hr).mp hmem).le.trans_eq (mul_comm _ _)

private theorem rawCutoff_zero_jets {a x : E} {r : ℝ} (hr : 0 < r)
    (hx : ¬dist a x ≤ 4 * r) :
    rawCutoff a r x = 0 ∧ fderiv ℝ (rawCutoff a r) x = 0 ∧
      fderiv ℝ (fderiv ℝ (rawCutoff a r)) x = 0 := by
  have hn : x ∉ tsupport (rawCutoff a r) := by
    intro h
    exact hx (by simpa only [mem_closedBall, dist_comm] using rawCutoff_tsupport hr h)
  refine ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn, ?_⟩
  exact fderiv_of_notMem_tsupport ℝ (fun h => hn (tsupport_fderiv_subset ℝ h))

private theorem sum_le_overlap_bound {ι : Type*} (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] (v : ι → ℝ) {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hcard : (s.filter p).card ≤ N) (hzero : ∀ i ∈ s, ¬p i → v i = 0)
    (hv : ∀ i ∈ s, v i ≤ B) : ∑ i ∈ s, v i ≤ N * B := by
  have heq : ∑ i ∈ s, v i = ∑ i ∈ s.filter p, v i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset p s)
    intro i hi hnot
    exact hzero i hi (fun hp => hnot (Finset.mem_filter.mpr ⟨hi, hp⟩))
  rw [heq]
  calc
    _ ≤ ∑ _i ∈ s.filter p, B := Finset.sum_le_sum fun i hi => hv i (Finset.mem_filter.mp hi).1
    _ = ((s.filter p).card : ℝ) * B := by simp
    _ ≤ N * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

private theorem raw_family_bounds {s : Finset E} {N : ℕ} {r : ℝ} (hr : 0 < r)
    {A B : ℝ≥0}
    (hjets : ∀ a x : E, r * ‖fderiv ℝ (rawCutoff a r) x‖ ≤ (A : ℝ) ∧
      r ^ 2 * ‖fderiv ℝ (fderiv ℝ (rawCutoff a r)) x‖ ≤ (B : ℝ))
    (hover : ∀ x, (s.filter (fun a => dist a x ≤ 4 * r)).card ≤ N) (x : E) :
    (∑ a ∈ s, rawCutoff a r x) ≤ N ∧
      r * (∑ a ∈ s, ‖fderiv ℝ (rawCutoff a r) x‖) ≤ N * (A : ℝ) ∧
      r ^ 2 * (∑ a ∈ s, ‖fderiv ℝ (fderiv ℝ (rawCutoff a r)) x‖) ≤ N * (B : ℝ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simpa using sum_le_overlap_bound s (fun a => dist a x ≤ 4 * r)
      (fun a => rawCutoff a r x) (B := 1) (by norm_num) (hover x)
      (fun a _ ha => (rawCutoff_zero_jets hr ha).1) (fun a _ => (rawCutoff_mem_Icc a r x).2)
  · rw [Finset.mul_sum]
    exact sum_le_overlap_bound s (fun a => dist a x ≤ 4 * r)
      (fun a => r * ‖fderiv ℝ (rawCutoff a r) x‖) A.coe_nonneg (hover x)
      (fun a _ ha => by rw [(rawCutoff_zero_jets hr ha).2.1, norm_zero, mul_zero])
      (fun a _ => (hjets a x).1)
  · rw [Finset.mul_sum]
    exact sum_le_overlap_bound s (fun a => dist a x ≤ 4 * r)
      (fun a => r ^ 2 * ‖fderiv ℝ (fderiv ℝ (rawCutoff a r)) x‖) B.coe_nonneg (hover x)
      (fun a _ ha => by rw [(rawCutoff_zero_jets hr ha).2.2, opNorm_zero, mul_zero])
      (fun a _ => (hjets a x).2)

/-- Totally bounded sets admit finite smooth cutoff covers with uniform overlap
and scaled first/second derivative budgets. The weights sum to one on the union
of the open threefold balls, providing a neighborhood margin for nested covers. -/
theorem exists_finite_smooth_cutoff_cover :
    ∃ (N : ℕ) (M₁ M₂ : ℝ≥0), ∀ (A : Set E), TotallyBounded A → ∀ (r : ℝ), 0 < r →
      ∃ (s : Finset E) (φ : E → E → ℝ),
        (∀ a ∈ s, a ∈ A) ∧
        (∀ x ∈ A, ∃ a ∈ s, dist x a ≤ r / 5) ∧
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r / 5 < dist a b) ∧
        (∀ x, (s.filter (fun a => dist a x ≤ 4 * r)).card ≤ N) ∧
        (∀ a ∈ s, ContDiff ℝ ∞ (φ a) ∧ tsupport (φ a) ⊆ closedBall a (4 * r) ∧
          ∀ x, 0 ≤ φ a x) ∧
        (∀ x, (∑ a ∈ s, φ a x) ≤ 1) ∧
        (∀ x, (∃ a ∈ s, dist x a < 3 * r) → (∑ a ∈ s, φ a x) = 1) ∧
        ∀ x, r * (∑ a ∈ s, ‖fderiv ℝ (φ a) x‖) ≤ (M₁ : ℝ) ∧
          r ^ 2 * (∑ a ∈ s, ‖fderiv ℝ (fderiv ℝ (φ a)) x‖) ≤ (M₂ : ℝ) := by
  classical
  obtain ⟨N, hN⟩ := exists_finite_separated_cover_bounded_overlap (E := E)
  obtain ⟨D, H, hDH⟩ := HasCompactSupport.exists_scaled_fderiv_bounds
    (ContDiffBump.hasCompactSupport (profile : ContDiffBump (0 : E)))
    (ContDiffBump.contDiff profile)
  obtain ⟨C₁, C₂, hC⟩ := exists_smoothNormalize_derivative_constants (E := E) (ι := E)
    (ε := 1 / 1000) (a := 1 / 100) (N := N) (by norm_num) (by norm_num) (by positivity)
  let M₁ : ℝ≥0 := C₁ * N * D
  let M₂ : ℝ≥0 := C₁ * N * H + C₂ * (N * D) ^ 2
  refine ⟨N, M₁, M₂, ?_⟩
  intro A hA r hr
  obtain ⟨s, hsA, hcover, hsep, hover⟩ := hN A hA r hr
  let f : E → E → ℝ := fun a => rawCutoff a r
  let φ := smoothNormalize s f (1 / 1000) (1 / 100)
  have hb (x : E) := raw_family_bounds hr (fun a x => hDH a r hr x) hover x
  have hnonneg (a x : E) : 0 ≤ f a x := (rawCutoff_mem_Icc a r x).1
  have hf (a : E) : ContDiff ℝ ∞ (f a) := rawCutoff_contDiff a r
  refine ⟨s, φ, hsA, hcover, hsep, hover, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨contDiff_smoothNormalize s f (by norm_num) (by norm_num) (fun i _ => hf i) ha,
      ?_, fun x => smoothNormalize_nonneg s f (by norm_num) (by norm_num) (hnonneg a x)⟩
    change closure (Function.support (smoothNormalize s f (1 / 1000) (1 / 100) a)) ⊆ _
    rw [support_smoothNormalize s f (by norm_num) (by norm_num)]
    exact rawCutoff_tsupport hr
  · intro x
    have habs := sum_abs_smoothNormalize_le_one s f (ε := 1 / 1000) (a := 1 / 100)
      (by norm_num) (by norm_num) x (fun a _ => hnonneg a x)
    exact (Finset.sum_le_sum fun a _ => le_abs_self (φ a x)).trans habs
  · rintro x ⟨a, ha, hdist⟩
    apply sum_smoothNormalize_eq_one s f (by norm_num) (by norm_num)
    have hsum := Finset.single_le_sum (fun i (_hi : i ∈ s) => hnonneg i x) ha
    have hone : f a x = 1 := rawCutoff_eq_one hr hdist.le
    rw [hone] at hsum
    linarith
  · intro x
    have hn := hC s f (fun a _ => (hf a).of_le (by norm_num)) x
      (fun a _ => hnonneg a x) (hb x).1
    constructor
    · calc
        _ ≤ r * ((C₁ : ℝ) * (∑ a ∈ s, ‖fderiv ℝ (f a) x‖)) :=
          mul_le_mul_of_nonneg_left hn.1 hr.le
        _ = (C₁ : ℝ) * (r * (∑ a ∈ s, ‖fderiv ℝ (f a) x‖)) := by ring
        _ ≤ (C₁ : ℝ) * (N * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (hb x).2.1 C₁.coe_nonneg
        _ = (M₁ : ℝ) := by simp only [M₁, NNReal.coe_mul, NNReal.coe_natCast]; ring
    · calc
        _ ≤ r ^ 2 * ((C₁ : ℝ) * (∑ a ∈ s, ‖fderiv ℝ (fderiv ℝ (f a)) x‖) +
            (C₂ : ℝ) * (∑ a ∈ s, ‖fderiv ℝ (f a) x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hn.2 (sq_nonneg r)
        _ = (C₁ : ℝ) * (r ^ 2 * (∑ a ∈ s, ‖fderiv ℝ (fderiv ℝ (f a)) x‖)) +
            (C₂ : ℝ) * (r * (∑ a ∈ s, ‖fderiv ℝ (f a) x‖)) ^ 2 := by ring
        _ ≤ (C₁ : ℝ) * (N * (H : ℝ)) + (C₂ : ℝ) * (N * (D : ℝ)) ^ 2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hb x).2.2 C₁.coe_nonneg
          · apply mul_le_mul_of_nonneg_left _ C₂.coe_nonneg
            apply pow_le_pow_left₀ _ (hb x).2.1
            exact mul_nonneg hr.le (Finset.sum_nonneg fun a _ => norm_nonneg _)
        _ = (M₂ : ℝ) := by
          simp only [M₂, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
          ring
