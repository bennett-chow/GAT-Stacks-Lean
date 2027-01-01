import Continuation.DiracH1GraphMollifier.FirstOrderWeakPartials

/-! The actual weak product rule for a smooth operator coefficient and an
original L2 value with a supplied first weak partial. Compact coefficients
give actual L2 products and their actual L2 weak partials. -/

noncomputable section
namespace IndexTheory.Index.WeakCoefficientProduct
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderWeakPartials FirstOrderGraphMollification

variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Compact smooth operator coefficients preserve L2, including both terms
in the actual first-partial product rule. -/
theorem memLp_coefficient_product_and_partial
    (i : Fin d) (U Ui : Lp V 2 (volume : Measure E))
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    MemLp (fun x => a x (U x)) 2 volume ∧
      MemLp (fun x => (fderiv ℝ a x (EuclideanSpace.single i 1)) (U x) + a x (Ui x))
        2 volume := by
  refine ⟨memLp_compact_coefficient_apply ha.continuous hc (Lp.memLp U), ?_⟩
  exact (memLp_compact_coefficient_apply
    ((ha.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)) (Lp.memLp U)).add
      (memLp_compact_coefficient_apply ha.continuous hc (Lp.memLp Ui))

/-- The derivative-first weak product rule, tested by every real continuous
linear functional of the target. Compactness of the coefficient is unnecessary
for this test identity; the scalar tests themselves have compact support. -/
theorem hasWeakPartialDeriv_coefficient_product
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (i : Fin d) (U Ui : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui x)) (fun x => L (U x)) Set.univ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ ∞ a) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((fderiv ℝ a x (EuclideanSpace.single i 1)) (U x) + a x (Ui x)))
      (fun x => L (a x (U x))) Set.univ := by
  intro L φ hφ hc _
  have h₀ : Integrable (fun x => φ x • a x (Ui x)) volume :=
    integrable_scalar_coefficient volume hφ.continuous hc ha.continuous (Lp.memLp Ui)
  have h₁ : Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) • a x (U x))
      volume :=
    integrable_scalar_coefficient volume
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)) ha.continuous (Lp.memLp U)
  have h₂ : Integrable (fun x => φ x •
      (fderiv ℝ a x (EuclideanSpace.single i 1)) (U x)) volume :=
    integrable_scalar_coefficient volume hφ.continuous hc
      ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (Lp.memLp U)
  have hsum : (∫ x, φ x •
      ((fderiv ℝ a x (EuclideanSpace.single i 1)) (U x) + a x (Ui x))) =
      -(∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • a x (U x)) := by
    simp only [smul_add]
    rw [integral_add h₂ h₀, integral_coefficient_weak_partial i U Ui hweak ha hφ hc]
    abel
  have hsumInt : Integrable (fun x => φ x •
      ((fderiv ℝ a x (EuclideanSpace.single i 1)) (U x) + a x (Ui x))) volume := by
    convert h₂.add h₀ using 1
    ext x
    exact smul_add _ _ _
  have hreal := congrArg L hsum
  rw [map_neg, ← L.integral_comp_comm hsumInt, ← L.integral_comp_comm h₁] at hreal
  simp only [map_smul, smul_eq_mul] at hreal
  simp only [Measure.restrict_univ]
  simpa only [mul_comm, neg_neg] using congrArg Neg.neg hreal.symm

/-- Actual L2 products realizing the raw operator product and product partial
AE, with the weak identity for their actual Lp representatives. -/
theorem exists_coefficient_product_Lp
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (i : Fin d) (U Ui : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui x)) (fun x => L (U x)) Set.univ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ P Q : Lp W 2 (volume : Measure E),
      (fun x => P x) =ᵐ[volume] (fun x => a x (U x)) ∧
      (fun x => Q x) =ᵐ[volume]
        (fun x => (fderiv ℝ a x (EuclideanSpace.single i 1)) (U x) + a x (Ui x)) ∧
      ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
        (fun x => L (Q x)) (fun x => L (P x)) Set.univ := by
  obtain ⟨hp, hq⟩ := memLp_coefficient_product_and_partial i U Ui ha hc
  refine ⟨hp.toLp _, hq.toLp _, hp.coeFn_toLp, hq.coeFn_toLp, ?_⟩
  intro L φ hφ hφc hφs
  have h := hasWeakPartialDeriv_coefficient_product i U Ui hweak ha L φ hφ hφc hφs
  simp only [Measure.restrict_univ] at h ⊢
  calc
    _ = ∫ x, L (a x (U x)) * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [hp.coeFn_toLp] with x hx
      rw [hx]
    _ = -(∫ x, L ((fderiv ℝ a x (EuclideanSpace.single i 1)) (U x) + a x (Ui x)) *
        φ x) := h
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hq.coeFn_toLp] with x hx
      rw [hx]

end IndexTheory.Index.WeakCoefficientProduct
