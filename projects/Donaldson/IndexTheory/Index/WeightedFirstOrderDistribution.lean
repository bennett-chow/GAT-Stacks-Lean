import IndexTheory.Index.FirstOrderGraphMollification
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import IndexTheory.Index.SpinorChartCoefficients4
import IndexTheory.Index.SpinorCliffordCurrent4

/-! Real Hilbert formal transposition of a genuinely weighted test equation.
The input coefficients act on the test fiber; the resulting equation acts on
its opposite fiber. No derivative of the completed input is assumed. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ContDiff Topology ENNReal
namespace IndexTheory.Index.WeightedFirstOrderDistribution
open FirstOrderGraphMollification
section LocalWeakEquation
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] (μ : Measure E)
/-- The existing scalar-test weak equation restricted only in the support of
its test. Integrals still use the same whole Haar measure. -/
def WeakEquationOn (Ω : Set E) (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) (u : E → V) (f : E → W) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, φ x • f x ∂μ) =
      -(∑ j, ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ) -
        (∑ j, ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ) +
          ∫ x, φ x • b x (u x) ∂μ

end LocalWeakEquation

variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype ι] (μ : Measure E) [IsAddHaarMeasure μ]

/-- The principal coefficient of the formal transpose, with its minus sign. -/
def transposePrincipal (a : ι → E → W →L[ℝ] V) (j : ι) (x : E) : V →L[ℝ] W :=
  -ContinuousLinearMap.adjoint (a j x)

/-- The derivative-coefficient correction is retained in the nondivergence expression. -/
def transposeZero (a : ι → E → W →L[ℝ] V) (b : E → W →L[ℝ] V)
    (v : ι → E) (x : E) : V →L[ℝ] W :=
  ContinuousLinearMap.adjoint (b x) + ∑ j, fderiv ℝ (transposePrincipal a j) x (v j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem contDiff_transposePrincipal {a : ι → E → W →L[ℝ] V}
    {n : ℕ∞ω} (ha : ∀ j, ContDiff ℝ n (a j)) (j : ι) :
    ContDiff ℝ n (transposePrincipal a j) := by
  exact ((ContinuousLinearMap.adjoint.toContinuousLinearEquiv :
    (W →L[ℝ] V) ≃L[ℝ] V →L[ℝ] W).contDiff.comp (ha j)).neg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_transposeZero {a : ι → E → W →L[ℝ] V}
    (ha : ∀ j, ContDiff ℝ 1 (a j)) {b : E → W →L[ℝ] V} (hb : Continuous b)
    (v : ι → E) : Continuous (transposeZero a b v) := by
  apply (ContinuousLinearMap.adjoint.continuous.comp hb).add
  apply continuous_finsetSum
  intro j _
  exact ((contDiff_transposePrincipal ha j).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Smooth test coefficients give a smooth actual formal-transpose zero-order coefficient. -/
theorem contDiff_transposeZero {a : ι → E → W →L[ℝ] V}
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) {b : E → W →L[ℝ] V} (hb : ContDiff ℝ ∞ b)
    (v : ι → E) : ContDiff ℝ ∞ (transposeZero a b v) := by
  apply ((ContinuousLinearMap.adjoint.toContinuousLinearEquiv :
    (W →L[ℝ] V) ≃L[ℝ] V →L[ℝ] W).contDiff.comp hb).add
  apply ContDiff.sum
  intro j _
  exact ((contDiff_transposePrincipal ha j).fderiv_right (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [NormedSpace ℝ E] in
theorem hasCompactSupport_transposePrincipal {a : ι → E → W →L[ℝ] V}
    (ha : ∀ j, HasCompactSupport (a j)) (j : ι) :
    HasCompactSupport (transposePrincipal a j) := by
  exact ((ha j).comp_left (map_zero ContinuousLinearMap.adjoint)).neg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_transposeZero {a : ι → E → W →L[ℝ] V}
    (ha : ∀ j, HasCompactSupport (a j)) {b : E → W →L[ℝ] V} (hb : HasCompactSupport b)
    (v : ι → E) : HasCompactSupport (transposeZero a b v) := by
  have hs := HasCompactSupport.finset_sum (s := Finset.univ)
    (fun j _ => (hasCompactSupport_transposePrincipal ha j).fderiv_apply ℝ (v j))
  have he : (fun x => ∑ j, fderiv ℝ (transposePrincipal a j) x (v j)) =
      ∑ j, fun x => fderiv ℝ (transposePrincipal a j) x (v j) := by
    funext x
    simp only [Finset.sum_apply]
  rw [← he] at hs
  exact (hb.comp_left (map_zero ContinuousLinearMap.adjoint)).add hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace V] [CompleteSpace W] in
theorem firstOrder_scalar_test (a : ι → E → W →L[ℝ] V) (b : E → W →L[ℝ] V)
    (v : ι → E) {φ : E → ℝ} (hφ : Differentiable ℝ φ) (z : W) (x : E) :
    firstOrder a b v (fun y => φ y • z) x =
      (∑ j, fderiv ℝ φ x (v j) • a j x z) + φ x • b x z := by
  simp only [firstOrder, fderiv_smul_const (hφ x) z,
    ContinuousLinearMap.smulRight_apply, map_smul]

/-- The divergence-form vector identity is derived by testing against every
constant target vector. The weight is absorbed into the original unknowns. -/
theorem vector_equation_of_weighted_tests
    {a : ι → E → W →L[ℝ] V} (ha : ∀ j, Continuous (a j))
    {b : E → W →L[ℝ] V} (hb : Continuous b) (v : ι → E)
    (w : E → ℝ) (u : E → V) (f : E → W)
    (hu : MemLp (fun x => w x • u x) 2 μ)
    (hf : MemLp (fun x => w x • f x) 2 μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ht : ∀ z : W,
      (∫ x, w x * inner ℝ (firstOrder a b v (fun y => φ y • z) x) (u x) ∂μ) =
        ∫ x, w x * inner ℝ (φ x • z) (f x) ∂μ) :
    (∫ x, φ x • (w x • f x) ∂μ) =
      (∑ j, ∫ x, fderiv ℝ φ x (v j) •
        ContinuousLinearMap.adjoint (a j x) (w x • u x) ∂μ) +
        ∫ x, φ x • ContinuousLinearMap.adjoint (b x) (w x • u x) ∂μ := by
  have hA (j : ι) : Integrable (fun x => fderiv ℝ φ x (v j) •
      ContinuousLinearMap.adjoint (a j x) (w x • u x)) μ :=
    integrable_scalar_coefficient μ
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ (v j)) (ContinuousLinearMap.adjoint.continuous.comp (ha j)) hu
  have hB : Integrable (fun x => φ x •
      ContinuousLinearMap.adjoint (b x) (w x • u x)) μ :=
    integrable_scalar_coefficient μ hφ.continuous hc
      (ContinuousLinearMap.adjoint.continuous.comp hb) hu
  have hF : Integrable (fun x => φ x • (w x • f x)) μ :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
  apply ext_inner_left ℝ
  intro z
  have hi (G : E → W) (hG : Integrable G μ) :
      (∫ x, inner ℝ z (G x) ∂μ) = inner ℝ z (∫ x, G x ∂μ) := by
    exact (innerSL ℝ z).integral_comp_comm hG
  rw [← hi _ hF]
  simp only [inner_add_right, inner_sum]
  simp_rw [← hi _ (hA _), ← hi _ hB]
  have hscalar (j : ι) : Integrable (fun x => inner ℝ z
      (fderiv ℝ φ x (v j) • ContinuousLinearMap.adjoint (a j x) (w x • u x))) μ :=
    (innerSL ℝ z).integrable_comp (hA j)
  have hscalarB : Integrable (fun x => inner ℝ z (φ x •
      ContinuousLinearMap.adjoint (b x) (w x • u x))) μ :=
    (innerSL ℝ z).integrable_comp hB
  rw [← integral_finsetSum Finset.univ (fun j _ => hscalar j),
    ← integral_add (integrable_finsetSum Finset.univ (fun j _ => hscalar j)) hscalarB]
  calc
    _ = ∫ x, w x * inner ℝ (φ x • z) (f x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        simp only [real_inner_smul_right, real_inner_smul_left]
        ring
    _ = ∫ x, w x * inner ℝ (firstOrder a b v (fun y => φ y • z) x) (u x) ∂μ := (ht z).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [firstOrder_scalar_test a b v (hφ.differentiable (by simp))]
        simp only [inner_add_left, sum_inner, real_inner_smul_left,
          real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
          Finset.mul_sum, mul_add]
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          ring
        · ring

/-- The same derived vector equation in precisely the nondivergence weak form
consumed by first-order mollification. No weak derivative of u is introduced. -/
theorem weak_equation_of_weighted_tests
    {a : ι → E → W →L[ℝ] V} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {b : E → W →L[ℝ] V} (hb : Continuous b) (v : ι → E)
    (w : E → ℝ) (u : E → V) (f : E → W)
    (hu : MemLp (fun x => w x • u x) 2 μ)
    (hf : MemLp (fun x => w x • f x) 2 μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ht : ∀ z : W,
      (∫ x, w x * inner ℝ (firstOrder a b v (fun y => φ y • z) x) (u x) ∂μ) =
        ∫ x, w x * inner ℝ (φ x • z) (f x) ∂μ) :
    (∫ x, φ x • (w x • f x) ∂μ) =
      -(∑ j, ∫ x, fderiv ℝ φ x (v j) • transposePrincipal a j x (w x • u x) ∂μ) -
        (∑ j, ∫ x, φ x • (fderiv ℝ (transposePrincipal a j) x (v j)) (w x • u x) ∂μ) +
          ∫ x, φ x • transposeZero a b v x (w x • u x) ∂μ := by
  have hB : Integrable (fun x => φ x •
      ContinuousLinearMap.adjoint (b x) (w x • u x)) μ :=
    integrable_scalar_coefficient μ hφ.continuous hc
    (ContinuousLinearMap.adjoint.continuous.comp hb) hu
  have hD (j : ι) : Integrable (fun x => φ x •
      (fderiv ℝ (transposePrincipal a j) x (v j)) (w x • u x)) μ :=
    integrable_scalar_coefficient μ hφ.continuous hc
    (((contDiff_transposePrincipal ha j).continuous_fderiv (by norm_num)).clm_apply
      continuous_const) hu
  have hz : (∫ x, φ x • transposeZero a b v x (w x • u x) ∂μ) =
      (∫ x, φ x • ContinuousLinearMap.adjoint (b x) (w x • u x) ∂μ) +
      ∑ j, ∫ x, φ x • (fderiv ℝ (transposePrincipal a j) x (v j)) (w x • u x) ∂μ := by
    simp only [transposeZero, _root_.add_apply, _root_.sum_apply, smul_add, Finset.smul_sum]
    rw [integral_add hB (integrable_finsetSum Finset.univ (fun j _ => hD j)),
      integral_finsetSum Finset.univ (fun j _ => hD j)]
  rw [hz, vector_equation_of_weighted_tests μ (fun j => (ha j).continuous) hb v w u f hu hf hφ hc ht]
  simp only [transposePrincipal, _root_.neg_apply, smul_neg, integral_neg, Finset.sum_neg_distrib]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace V] [CompleteSpace W] in
/-- Scalar-times-constant test vectors give actual continuous first-order test images. -/
theorem continuous_firstOrder_scalar_test
    {a : ι → E → W →L[ℝ] V} (ha : ∀ j, Continuous (a j))
    {b : E → W →L[ℝ] V} (hb : Continuous b) (v : ι → E)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : W) :
    Continuous (firstOrder a b v (fun y => φ y • z)) := by
  have he : firstOrder a b v (fun y => φ y • z) = fun x =>
      (∑ j, fderiv ℝ φ x (v j) • a j x z) + φ x • b x z :=
    funext (firstOrder_scalar_test a b v (hφ.differentiable (by simp)) z)
  rw [he]
  apply Continuous.add _ (hφ.continuous.smul (hb.clm_apply continuous_const))
  apply continuous_finsetSum
  intro j _
  exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
    ((ha j).clm_apply continuous_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace V] [CompleteSpace W] in
/-- The actual first-order image of a scalar-times-constant test retains its compact support. -/
theorem hasCompactSupport_firstOrder_scalar_test
    (a : ι → E → W →L[ℝ] V) (b : E → W →L[ℝ] V) (v : ι → E)
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) (hc : HasCompactSupport φ) (z : W) :
    HasCompactSupport (firstOrder a b v (fun y => φ y • z)) := by
  apply hc.mono'
  intro x hx
  by_contra hn
  apply hx
  rw [firstOrder_scalar_test a b v hφ]
  simp only [fderiv_of_notMem_tsupport ℝ hn, zero_apply,
    image_eq_zero_of_notMem_tsupport hn, zero_smul, Finset.sum_const_zero, zero_add]

end IndexTheory.Index.WeightedFirstOrderDistribution

namespace IndexTheory.Index.WeightedFirstOrderDistribution
open FirstOrderGraphMollification
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [Fintype ι] (μ : Measure E) [IsAddHaarMeasure μ]
private local instance realV : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
private local instance realW : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

omit [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace V] in
/-- Complex test pairings are integrable from genuine compact continuous tests and L2 inputs. -/
theorem integrable_inner_compact_test {t : E → V} (ht : Continuous t)
    (hc : HasCompactSupport t) {u : E → V} (hu : MemLp u 2 μ) :
    Integrable (fun x => inner ℂ (t x) (u x)) μ := by
  have hm : MemLp t 2 μ := ht.memLp_of_hasCompactSupport hc
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hm.toLp t) (hu.toLp u)
  refine hi.congr ?_
  filter_upwards [hm.coeFn_toLp, hu.coeFn_toLp] with x hx hy
  rw [hx,hy]

omit [FiniteDimensional ℝ E] [CompleteSpace V] [CompleteSpace W] in
/-- The actual complex weighted equation yields its real Hilbert equation.
Separate integrability is derived, so taking real parts is justified. -/
theorem real_test_of_complex_weighted_test
    {a : ι → E → W →L[ℝ] V} (ha : ∀ j, Continuous (a j))
    {b : E → W →L[ℝ] V} (hb : Continuous b) (v : ι → E)
    (w : E → ℝ) (u : E → V) (f : E → W)
    (hu : MemLp (fun x => w x • u x) 2 μ)
    (hf : MemLp (fun x => w x • f x) 2 μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : W)
    (ht : (∫ x, (w x : ℂ) * inner ℂ (firstOrder a b v (fun y => φ y • z) x) (u x) ∂μ) =
      ∫ x, (w x : ℂ) * inner ℂ (φ x • z) (f x) ∂μ) :
    (∫ x, w x * inner ℝ (firstOrder a b v (fun y => φ y • z) x) (u x) ∂μ) =
      ∫ x, w x * inner ℝ (φ x • z) (f x) ∂μ := by
  have hiL := integrable_inner_compact_test μ
    (continuous_firstOrder_scalar_test ha hb v hφ z)
    (hasCompactSupport_firstOrder_scalar_test a b v (hφ.differentiable (by simp)) hc z) hu
  have hiR := integrable_inner_compact_test μ (hφ.continuous.smul continuous_const)
    (hc.smul_right (f' := fun _ => z)) hf
  have hwL : (fun x => inner ℂ (firstOrder a b v (fun y => φ y • z) x) (w x • u x)) =
      fun x => (w x : ℂ) * inner ℂ (firstOrder a b v (fun y => φ y • z) x) (u x) := by
    funext x
    rw [inner_smul_right_eq_smul]
    rfl
  have hwR : (fun x => inner ℂ (φ x • z) (w x • f x)) =
      fun x => (w x : ℂ) * inner ℂ (φ x • z) (f x) := by
    funext x
    rw [inner_smul_right_eq_smul]
    rfl
  change Integrable (fun x => inner ℂ (φ x • z) (w x • f x)) μ at hiR
  rw [hwL] at hiL
  rw [hwR] at hiR
  have hre := congrArg (RCLike.re : ℂ → ℝ) ht
  rw [← integral_re hiL, ← integral_re hiR] at hre
  change (∫ x, ((w x : ℂ) * inner ℂ (firstOrder a b v (fun y => φ y • z) x) (u x)).re ∂μ) =
    ∫ x, ((w x : ℂ) * inner ℂ (φ x • z) (f x)).re ∂μ at hre
  change (∫ x, w x * (inner ℂ (firstOrder a b v (fun y => φ y • z) x) (u x)).re ∂μ) =
    ∫ x, w x * (inner ℂ (φ x • z) (f x)).re ∂μ
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre

/-- A full genuine weighted complex test equation supplies exactly the existing
vector weak equation for the density-weighted unknowns. -/
theorem weakEquation_of_complex_weighted_tests
    {a : ι → E → W →L[ℝ] V} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {b : E → W →L[ℝ] V} (hb : Continuous b) (v : ι → E)
    (w : E → ℝ) (u : E → V) (f : E → W)
    (hu : MemLp (fun x => w x • u x) 2 μ)
    (hf : MemLp (fun x => w x • f x) 2 μ)
    (ht : ∀ ψ : E → W, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, (w x : ℂ) * inner ℂ (firstOrder a b v ψ x) (u x) ∂μ) =
        ∫ x, (w x : ℂ) * inner ℂ (ψ x) (f x) ∂μ) :
    WeakEquation μ (transposePrincipal a) (transposeZero a b v) v
      (fun x => w x • u x) (fun x => w x • f x) := by
  intro φ hφ hc
  apply weak_equation_of_weighted_tests μ ha hb v w u f hu hf hφ hc
  intro z
  apply real_test_of_complex_weighted_test μ (fun j => (ha j).continuous) hb v w u f hu hf hφ hc z
  exact ht (fun x => φ x • z) (hφ.smul contDiff_const) hc.smul_right

/-- Local genuine weighted complex tests give the vector equation for tests
whose support is contained in the same specified open-chart region. -/
theorem weakEquationOn_of_complex_weighted_tests
    (Ω : Set E)
    {a : ι → E → W →L[ℝ] V} (ha : ∀ j, ContDiff ℝ 1 (a j))
    {b : E → W →L[ℝ] V} (hb : Continuous b) (v : ι → E)
    (w : E → ℝ) (u : E → V) (f : E → W)
    (hu : MemLp (fun x => w x • u x) 2 μ)
    (hf : MemLp (fun x => w x • f x) 2 μ)
    (ht : ∀ ψ : E → W, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x, (w x : ℂ) * inner ℂ (firstOrder a b v ψ x) (u x) ∂μ) =
        ∫ x, (w x : ℂ) * inner ℂ (ψ x) (f x) ∂μ) :
    WeakEquationOn μ Ω (transposePrincipal a) (transposeZero a b v) v
      (fun x => w x • u x) (fun x => w x • f x) := by
  intro φ hφ hc hs
  apply weak_equation_of_weighted_tests μ ha hb v w u f hu hf hφ hc
  intro z
  apply real_test_of_complex_weighted_test μ (fun j => (ha j).continuous) hb v w u f hu hf hφ hc z
  exact ht (fun x => φ x • z) (hφ.smul contDiff_const) hc.smul_right
    ((tsupport_smul_subset_left φ (fun _ => z)).trans hs)

end IndexTheory.Index.WeightedFirstOrderDistribution


namespace IndexTheory.Index.Spin4.WeightedChartTranspose4
open ChartCoefficients4 CliffordCurrent4 DifferentialGeometry Manifold
open scoped Manifold
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance realPositive : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance realNegative : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)

/-- The formal-transpose principal coefficient is exactly the actual positive
Dirac principal coefficient, with the original scalar and Clifford signs. -/
theorem transpose_negativePrincipalCoefficient (a b : M)
    (j : Fin (Module.finrank ℝ E4)) (y : EuStd) :
    -ContinuousLinearMap.adjoint (negativePrincipalCoefficient (C := C) g q a b j y) =
      positivePrincipalCoefficient (C := C) g q a b j y := by
  apply ContinuousLinearMap.ext
  intro s
  apply ext_inner_left ℝ
  intro t
  change inner ℝ t (-(ContinuousLinearMap.adjoint
    (negativePrincipalCoefficient (C := C) g q a b j y)) s) = _
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  unfold negativePrincipalCoefficient positivePrincipalCoefficient
    ChartCoefficientAlgebra.principalCoefficient
  simp only [_root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h := congrArg Complex.re (chiralSymbolMinus_inner (EuclideanSpace.single r 1) t s)
  change (inner ℂ (chiralSymbolMinus (EuclideanSpace.single r 1) t) s).re =
    (-inner ℂ t (chiralSymbolPlus (EuclideanSpace.single r 1) s)).re at h
  simp only [Complex.neg_re] at h
  change -(pushedFrameDirection (C := C) g q a b r y j *
      (inner ℂ (chiralSymbolMinus (EuclideanSpace.single r 1) t) s).re) =
    pushedFrameDirection (C := C) g q a b r y j *
      (inner ℂ t (chiralSymbolPlus (EuclideanSpace.single r 1) s)).re
  rw [h]
  ring

/-- The reverse chirality has the identical transpose sign convention. -/
theorem transpose_positivePrincipalCoefficient (a b : M)
    (j : Fin (Module.finrank ℝ E4)) (y : EuStd) :
    -ContinuousLinearMap.adjoint (positivePrincipalCoefficient (C := C) g q a b j y) =
      negativePrincipalCoefficient (C := C) g q a b j y := by
  apply ContinuousLinearMap.ext
  intro s
  apply ext_inner_left ℝ
  intro t
  change inner ℝ t (-(ContinuousLinearMap.adjoint
    (positivePrincipalCoefficient (C := C) g q a b j y)) s) = _
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  unfold positivePrincipalCoefficient negativePrincipalCoefficient
    ChartCoefficientAlgebra.principalCoefficient
  simp only [_root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h := congrArg Complex.re (chiralSymbolPlus_inner (EuclideanSpace.single r 1) t s)
  change (inner ℂ (chiralSymbolPlus (EuclideanSpace.single r 1) t) s).re =
    (-inner ℂ t (chiralSymbolMinus (EuclideanSpace.single r 1) s)).re at h
  simp only [Complex.neg_re] at h
  change -(pushedFrameDirection (C := C) g q a b r y j *
      (inner ℂ (chiralSymbolPlus (EuclideanSpace.single r 1) t) s).re) =
    pushedFrameDirection (C := C) g q a b r y j *
      (inner ℂ t (chiralSymbolMinus (EuclideanSpace.single r 1) s)).re
  rw [h]
  ring

end IndexTheory.Index.Spin4.WeightedChartTranspose4
