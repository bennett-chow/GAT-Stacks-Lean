import Continuation.DiracHeatSummability.FiniteFiberSummability
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-! Squared spectral weights detected by finitely many bounded scalar evaluations. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace BigOperators

namespace IndexTheory.Analysis
variable {ι κ H X : Type*} [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Finite continuous scalar observations of an orthonormal family bound the sum of its
squared weights if their integrated squared values detect each individual weight. -/
theorem summable_sq_of_finite_scalar_evaluations (μ : Measure X) [IsFiniteMeasure μ]
    (e : ι → H) (he : Orthonormal ℝ e) (T : κ → H →L[ℝ] C(X, ℝ)) (w : ι → ℝ)
    (hweight : ∀ i, w i ^ 2 ≤ ∫ x, ∑ j, ‖T j (e i) x‖ ^ 2 ∂μ) :
    Summable (fun i => w i ^ 2) ∧
      ∑' i, w i ^ 2 ≤ (∑ j, ‖T j‖ ^ 2) * μ.real univ := by
  classical
  let L := fun (j : κ) (x : X) => (ContinuousMap.evalCLM ℝ x).comp (T j)
  have hL (j : κ) (x : X) : ‖L j x‖ ≤ ‖T j‖ := by
    apply (L j x).opNorm_le_bound (norm_nonneg (T j))
    intro u
    exact ((T j u).norm_coe_le_norm x).trans ((T j).le_opNorm u)
  have hInt (i : ι) : Integrable (fun x => ∑ j, ‖T j (e i) x‖ ^ 2) μ := by
    apply integrable_finsetSum
    intro j _
    exact ((T j (e i)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (s : Finset ι) : ∑ i ∈ s, w i ^ 2 ≤ (∑ j, ‖T j‖ ^ 2) * μ.real univ := by
    calc
      _ ≤ ∑ i ∈ s, ∫ x, ∑ j, ‖T j (e i) x‖ ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ => hweight i
      _ = ∫ x, ∑ i ∈ s, ∑ j, ‖T j (e i) x‖ ^ 2 ∂μ :=
        (integral_finsetSum _ fun i _ => hInt i).symm
      _ ≤ ∫ _ : X, ∑ j, ‖T j‖ ^ 2 ∂μ := by
        apply integral_mono (integrable_finsetSum _ fun i _ => hInt i) (integrable_const _)
        intro x
        change (∑ i ∈ s, ∑ j, ‖T j (e i) x‖ ^ 2) ≤ ∑ j, ‖T j‖ ^ 2
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j _
        have h := IndexTheory.SpinCIndex.finite_sum_norm_sq_apply_le_rank e he (L j x) s
        change ∑ i ∈ s, ‖T j (e i) x‖ ^ 2 ≤ (Module.finrank ℝ ℝ : ℝ) * ‖L j x‖ ^ 2 at h
        simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
          h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL j x) 2)
            (Nat.cast_nonneg (Module.finrank ℝ ℝ)))
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  exact ⟨summable_of_sum_le (fun i => sq_nonneg _) hbound,
    Real.tsum_le_of_sum_le (fun i => sq_nonneg _) hbound⟩

end IndexTheory.Analysis
