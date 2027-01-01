import IndexTheory.Index.NativeL2TestPairing
import Mathlib.Analysis.Normed.Lp.SmoothApprox
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.NativeL2TestSeparation
open MeasureTheory Set Filter NativeL2TestPairing
open scoped Topology ContDiff
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
/-- Genuine compact smooth test pairings separate the original Euclidean L2
carrier, by pinned smooth Lp density. No representative regularity is assumed. -/
theorem eq_zero_iff_all_test_pairings (u : Lp ℝ 2 (volume : Measure E)) :
    u=0 ↔ ∀ (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ),
      Inner.inner ℝ u (testL2 φ hφ hφc)=0 := by
  constructor
  · intro hu φ hφ hφc
    rw [hu,inner_zero_left]
  · intro hu
    have hd : Dense {v : Lp ℝ 2 (volume : Measure E) | ∃ f : E → ℝ,
        v =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f} :=
      Lp.dense_hasCompactSupport_contDiff (by norm_num)
    have hc : IsClosed {v : Lp ℝ 2 (volume : Measure E) | Inner.inner ℝ u v=0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hall : closure {v : Lp ℝ 2 (volume : Measure E) | ∃ f : E → ℝ,
        v =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f} ⊆
        {v | Inner.inner ℝ u v=0} := by
      apply closure_minimal _ hc
      rintro v ⟨f,hvf,hfc,hf⟩
      have he : v = testL2 f hf hfc := Lp.ext (hvf.trans (testL2_ae f hf hfc).symm)
      rw [he]
      exact hu f hf hfc
    exact (inner_self_eq_zero).mp (hall (hd u))

/-- Equality of all genuine compact smooth pairings identifies the actual L2
values, not merely chosen pointwise representatives. -/
theorem eq_iff_all_test_pairings (u v : Lp ℝ 2 (volume : Measure E)) :
    u=v ↔ ∀ (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ),
      Inner.inner ℝ u (testL2 φ hφ hφc)=Inner.inner ℝ v (testL2 φ hφ hφc) := by
  rw [← sub_eq_zero,eq_zero_iff_all_test_pairings]
  simp only [inner_sub_left,sub_eq_zero]
end IndexTheory.Index.NativeL2TestSeparation
#print axioms IndexTheory.Index.NativeL2TestSeparation.eq_zero_iff_all_test_pairings
#lint- only unusedArguments simpNF synTaut
