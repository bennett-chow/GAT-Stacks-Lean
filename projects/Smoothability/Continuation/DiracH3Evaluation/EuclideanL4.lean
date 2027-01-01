import Continuation.SpinCCompatibility.Donor.DiracFiniteEstimates
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! The actual finite-dimensional vector-valued four-dimensional Sobolev
inequality, with the derivative controlled by its genuine coordinate partials. -/
noncomputable section
namespace IndexTheory.Index.EuclideanSobolevFour
open MeasureTheory
open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun i : Fin n => EuclideanSpace.single i (1 : ℝ))

/-- The full operator norm is bounded by the sum of its actual coordinate values. -/
theorem norm_le_sum_coordinate (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (dirs i)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  exact (Spin4.DiracChartEstimate4.norm_apply_le_norm_mul_sum_coordinate L v).trans_eq
    (mul_comm _ _)

/-- A single genuine Sobolev constant controls all compact smooth vector functions.
Both L4 membership and all coordinate L2 derivative memberships are produced. -/
theorem exists_uniform_L4_le_coordinate_L2 [FiniteDimensional ℝ F] (hn : n = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∃ hu4 : MemLp u 4 volume,
      ∃ hd2 : ∀ i : Fin n, MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume,
        ‖hu4.toLp u‖ ≤ C * ∑ i : Fin n, ‖(hd2 i).toLp _‖ := by
  classical
  let C : ℝ≥0 := SNormLESNormFDerivOfEqConst F (volume : Measure E) 2
  refine ⟨C,C.coe_nonneg,?_⟩
  intro u hu hc
  have hu4 : MemLp u 4 volume := hu.continuous.memLp_of_hasCompactSupport hc
  have hd2 : MemLp (fderiv ℝ u) 2 volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hdi (i : Fin n) : MemLp (fun x => fderiv ℝ u x (dirs i)) 2 volume :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (dirs i))
  have hdim : Module.finrank ℝ E = 4 := by simpa using hn
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E)
    (hu.of_le (by simp) : ContDiff ℝ 1 u) hc
    (p := (2 : ℝ≥0)) (p' := (4 : ℝ≥0)) (by norm_num)
    (by rw [hdim]; norm_num) (by rw [hdim]; norm_num)
  have hreal : ‖hu4.toLp u‖ ≤ (C : ℝ) * ‖hd2.toLp (fderiv ℝ u)‖ := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hd2.ne) hGNS
    simpa [Lp.norm_toLp, ENNReal.toReal_mul, C] using h
  have hcoord : ‖hd2.toLp (fderiv ℝ u)‖ ≤ ∑ i : Fin n, ‖(hdi i).toLp _‖ := by
    have hzero : MemLp (fun _ : E => (0 : F)) 2 volume := MemLp.zero
    have h := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum
      (B := 1) (by norm_num) hd2 hzero hdi (fun x => by
        simpa only [norm_zero, zero_add, one_mul] using norm_le_sum_coordinate (fderiv ℝ u x))
    simpa [Lp.norm_toLp] using h
  exact ⟨hu4,hdi,hreal.trans (mul_le_mul_of_nonneg_left hcoord C.coe_nonneg)⟩

end IndexTheory.Index.EuclideanSobolevFour
