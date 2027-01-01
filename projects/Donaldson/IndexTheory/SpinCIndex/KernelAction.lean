import IndexTheory.SpinCIndex.SectionKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration against the original spectral section kernel

The output fiber is fixed while the input point varies. Polynomial bounds and
an integrable section norm justify integration of the actual kernel action.
The result is the spectral series with the original integrated inner-product
coefficients; no kernel-operator identity is assumed as a premise.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, CompleteSpace (E x)]

/-- Applying the original two-fiber kernel gives its convergent section series.
The Hermitian inner product is conjugate-linear in the eigenvector argument. -/
theorem spectralSectionKernel_apply_hasSum
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (u : ∀ y, E y) (x y : X) :
    HasSum (fun j => Real.exp (-t * rate j) • (inner ℂ (ψ j y) (u y) • ψ j x))
      (spectralSectionKernel ψ rate t x y (u y)) := by
  have hh := (hasSum_spectralSectionKernel ψ rate hrate C hC m hψ ht hs x y).mapL
    (ContinuousLinearMap.apply ℂ (E x) (u y))
  simpa only [ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply] using hh

/-- Absolute summation and the original measure justify both integrability of
kernel action and its exact integral series. No finite-volume assumption is
needed here: integrability of the test section's norm is explicit. -/
theorem integrable_and_integral_spectralSectionKernel_apply
    [MeasurableSpace X] (μ : Measure X)
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (u : ∀ y, E y) (hu : Integrable (fun y => ‖u y‖) μ)
    (hi : ∀ j, Integrable (fun y => inner ℂ (ψ j y) (u y)) μ) (x : X) :
    Integrable (fun y => spectralSectionKernel ψ rate t x y (u y)) μ ∧
      (∫ y, spectralSectionKernel ψ rate t x y (u y) ∂μ) =
        ∑' j, Real.exp (-t * rate j) • ((∫ y, inner ℂ (ψ j y) (u y) ∂μ) • ψ j x) := by
  classical
  have : Countable ι := Set.countable_univ_iff.mp (by
    simpa only [Function.support, Real.exp_ne_zero, ne_eq, not_false_eq_true, Set.ofPred_true]
      using hs.countable_support)
  let a (j : ι) : ℝ := C ^ 2 * ((rate j + 1) ^ (m + m) * Real.exp (-t * rate j))
  let F (j : ι) (y : X) : E x :=
    Real.exp (-t * rate j) • (inner ℂ (ψ j y) (u y) • ψ j x)
  have ha : Summable a :=
    (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs (m + m)).mul_left _
  have hF (j : ι) : Integrable (F j) μ := ((hi j).smul_const (ψ j x)).smul _
  have hb (j : ι) (y : X) : ‖F j y‖ ≤ a j * ‖u y‖ := by
    have hmap := ContinuousLinearMap.le_opNorm
      (Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)) (u y)
    simp only [smul_apply, InnerProductSpace.rankOne_apply] at hmap
    apply hmap.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-t * rate j) * (C ^ 2 * (rate j + 1) ^ (m + m)) :=
        mul_le_mul_of_nonneg_left (norm_rankOne_section_le ψ rate hrate C hC m hψ j x y)
          (Real.exp_pos _).le
      _ = a j := by dsimp [a]; ring
  have hnorm (y : X) : Summable (fun j => ‖F j y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j y) (ha.mul_right _)
  have hpoint (y : X) : HasSum (fun j => F j y)
      (spectralSectionKernel ψ rate t x y (u y)) :=
    spectralSectionKernel_apply_hasSum ψ rate hrate C hC m hψ ht hs u x y
  have hm : AEStronglyMeasurable (fun y => spectralSectionKernel ψ rate t x y (u y)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun s y => ∑ j ∈ s, F j y)
    · intro s
      convert Finset.aestronglyMeasurable_sum s
        (fun j _ => (hF j).aestronglyMeasurable) using 1
      ext y
      simp
    · exact ae_of_all μ hpoint
  have hbound (y : X) : ‖spectralSectionKernel ψ rate t x y (u y)‖ ≤
      (∑' j, a j) * ‖u y‖ := by
    rw [← (hpoint y).tsum_eq]
    calc
      _ ≤ ∑' j, ‖F j y‖ := norm_tsum_le_tsum_norm (hnorm y)
      _ ≤ ∑' j, a j * ‖u y‖ :=
        Summable.tsum_le_tsum (fun j => hb j y) (hnorm y) (ha.mul_right _)
      _ = _ := tsum_mul_right
  have hint : Integrable (fun y => spectralSectionKernel ψ rate t x y (u y)) μ :=
    (hu.const_mul _).mono' hm (ae_of_all μ hbound)
  have hsum : Summable (fun j => ∫ y, ‖F j y‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun j => integral_nonneg (fun y => norm_nonneg (F j y)))
      (f := fun j => a j * ∫ y, ‖u y‖ ∂μ)
    · intro j
      rw [← integral_const_mul]
      exact integral_mono (hF j).norm (hu.const_mul _) (hb j)
    · exact ha.mul_right _
  refine ⟨hint, ?_⟩
  have hh := hasSum_integral_of_summable_integral_norm hF hsum
  have heq : (fun y => ∑' j, F j y) = (fun y => spectralSectionKernel ψ rate t x y (u y)) :=
    funext (fun y => (hpoint y).tsum_eq)
  rw [heq] at hh
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro j
  simp only [F, integral_smul, integral_smul_const]

end IndexTheory.SpinCIndex
