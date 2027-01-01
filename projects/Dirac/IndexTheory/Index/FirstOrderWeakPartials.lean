import IndexTheory.Index.MatrixWeakDerivative
import IndexTheory.Index.FirstOrderClassicalDistribution

/-! Actual first weak partials recover the genuine finite first-order weak
operator. No classical derivative of an arbitrary Lp representative is used. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.FirstOrderWeakPartials
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open MatrixWeakDerivative FirstOrderGraphMollification
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- A genuine continuous compact operator field sends every actual L2 input
into L2; its uniform bound is derived internally from compact support. -/
theorem memLp_compact_coefficient_apply
    {a : E → V →L[ℝ] W} (ha : Continuous a) (hc : HasCompactSupport a)
    {u : E → V} (hu : MemLp u 2 volume) :
    MemLp (fun x => a x (u x)) 2 volume := by
  obtain ⟨C,hC⟩ := ha.bounded_above_of_compact_support hc
  apply hu.of_le_mul
    ((ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂
      hu.aestronglyMeasurable ha.aestronglyMeasurable)
  exact Eventually.of_forall fun x => ((a x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- The actual coefficient product rule in weak integration by parts. -/
theorem integral_coefficient_weak_partial
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G x)) (fun x => L (U x)) Set.univ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ ∞ a)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • a x (G x)) =
      -(∫ x, fderiv ℝ φ x (dirs i) • a x (U x)) -
        ∫ x, φ x • (fderiv ℝ a x (dirs i)) (U x) := by
  have h := integral_matrix_weak_partial i U G hweak (hφ.smul ha) hc.smul_right
  have hd (x : E) : fderiv ℝ (fun y => φ y • a y) x (dirs i) =
      fderiv ℝ φ x (dirs i) • a x + φ x • fderiv ℝ a x (dirs i) := by
    rw [fderiv_fun_smul (hφ.differentiable (by simp) x) (ha.differentiable (by simp) x)]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, add_comm]
  have h₁ : Integrable (fun x => fderiv ℝ φ x (dirs i) • a x (U x)) volume :=
    integrable_scalar_coefficient volume
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ (dirs i)) ha.continuous (Lp.memLp U)
  have h₂ : Integrable (fun x => φ x • (fderiv ℝ a x (dirs i)) (U x)) volume :=
    integrable_scalar_coefficient volume hφ.continuous hc
      ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (Lp.memLp U)
  change (∫ x, φ x • a x (G x)) =
    -∫ x, (fderiv ℝ (fun y => φ y • a y) x (dirs i)) (U x) at h
  simp_rw [hd, _root_.add_apply, _root_.smul_apply] at h
  rw [integral_add h₁ h₂, neg_add, ← sub_eq_add_neg] at h
  exact h

/-- All finite first weak partials give the canonical vector-valued distribution
identity for their ACTUAL coefficient sum. -/
theorem weakEquation_first_partials
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (U : Lp V 2 (volume : Measure E)) (G : Fin d → Lp V 2 (volume : Measure E))
    (hweak : ∀ i, ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G i x)) (fun x => L (U x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    {b : E → V →L[ℝ] W} (hb : Continuous b) :
    WeakEquation volume a b dirs U (fun x => (∑ j, a j x (G j x)) + b x (U x)) := by
  intro φ hφ hc
  have hj (j : Fin d) : Integrable (fun x => φ x • a j x (G j x)) volume :=
    integrable_scalar_coefficient volume hφ.continuous hc (ha j).continuous (Lp.memLp (G j))
  have hz : Integrable (fun x => φ x • b x (U x)) volume :=
    integrable_scalar_coefficient volume hφ.continuous hc hb (Lp.memLp U)
  simp_rw [smul_add, Finset.smul_sum]
  rw [integral_add (integrable_finsetSum _ (fun j _ => hj j)) hz,
    integral_finsetSum _ (fun j _ => hj j)]
  simp_rw [integral_coefficient_weak_partial _ _ _ (hweak _) (ha _) hφ hc]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- The independently supplied weak equation equals the sum of the actual
first weak partials almost everywhere. No second weak derivative is assumed. -/
theorem ae_eq_first_partials_of_weakEquation
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (U : Lp V 2 (volume : Measure E)) (G : Fin d → Lp V 2 (volume : Measure E))
    (hweak : ∀ i, ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G i x)) (fun x => L (U x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : Continuous b) (hbc : HasCompactSupport b)
    {f : E → W} (hf : LocallyIntegrable f volume)
    (hw : WeakEquation volume a b dirs U f) :
    f =ᵐ[volume] fun x => (∑ j, a j x (G j x)) + b x (U x) := by
  have hm : MemLp (fun x => (∑ j, a j x (G j x)) + b x (U x)) 2 volume := by
    exact (memLp_finsetSum _ (fun j _ => memLp_compact_coefficient_apply
      (ha j).continuous (hac j) (Lp.memLp (G j)))).add
        (memLp_compact_coefficient_apply hb hbc (Lp.memLp U))
  apply ae_eq_of_integral_contDiff_smul_eq hf (hm.locallyIntegrable (by norm_num))
  intro φ hφ hc
  exact (hw φ hφ hc).trans (weakEquation_first_partials U G hweak ha hb φ hφ hc).symm

end IndexTheory.Index.FirstOrderWeakPartials
