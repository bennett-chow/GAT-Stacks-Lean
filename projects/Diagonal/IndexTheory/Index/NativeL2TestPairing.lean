import IndexTheory.Index.ActualNativeScalarRegularity4
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.NativeL2TestPairing
open MeasureTheory Set Filter
open scoped Topology ContDiff
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
/-- A genuine scalar test function in Euclidean L2. -/
def testL2 (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Lp ℝ 2 (volume : Measure E) :=
  (hφ.continuous.memLp_of_hasCompactSupport hφc).toLp φ
/-- Its actual AE representative. -/
theorem testL2_ae (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    testL2 φ hφ hφc =ᵐ[volume] φ :=
  (hφ.continuous.memLp_of_hasCompactSupport hφc).coeFn_toLp
/-- The genuine first partial of the test function as an L2 value. -/
def partialTestL2 (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (i : Fin d) : Lp ℝ 2 (volume : Measure E) :=
  testL2 (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
    ((hφ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hφc.fderiv_apply ℝ (EuclideanSpace.single i 1))
/-- Exact classical partial representative of the actual L2 test derivative. -/
theorem partialTestL2_ae (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (i : Fin d) :
    partialTestL2 φ hφ hφc i =ᵐ[volume]
      (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) :=
  testL2_ae _ _ _
/-- Actual scalar L2 inner product equals the distribution pairing of any
honest AE representative. -/
theorem inner_eq_integral_of_ae (u v : Lp ℝ 2 (volume : Measure E))
    (f g : E → ℝ) (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    Inner.inner ℝ u v = ∫ y, f y * g y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with y hy hz
  rw [Real.inner_apply,hy,hz]
/-- Products of genuine L2 representatives are integrable; this justifies
combining the three actual exterior and cutoff pairings. -/
theorem integrable_mul_of_ae (u v : Lp ℝ 2 (volume : Measure E))
    (f g : E → ℝ) (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    Integrable (fun y => f y * g y) := by
  apply (L2.integrable_inner (𝕜 := ℝ) u v).congr
  filter_upwards [hu,hv] with y hy hz
  rw [Real.inner_apply,hy,hz]
/-- An actual L2 limit can be paired continuously with either fixed test. -/
theorem continuous_test_pair (v : Lp ℝ 2 (volume : Measure E)) :
    Continuous (fun u : Lp ℝ 2 (volume : Measure E) => Inner.inner ℝ u v) := by
  fun_prop
end IndexTheory.Index.NativeL2TestPairing
#print axioms IndexTheory.Index.NativeL2TestPairing.inner_eq_integral_of_ae
#lint- only unusedArguments simpNF synTaut
