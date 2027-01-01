/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Finite smooth decomposition of compactly supported Euclidean tests -/
noncomputable section
open Set Function Manifold Topology
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth functions with compact support decompose into a finite sum of
smooth functions compactly supported inside a given open cover of that support.
The proof uses a smooth partition of unity on the support itself. -/
theorem exists_finite_smooth_decomposition {ι : Type*} (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hcover : tsupport f ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∃ i : Fin n → ι, ∃ g : Fin n → E → ℝ,
      (∀ k, ContDiff ℝ ∞ (g k) ∧ HasCompactSupport (g k) ∧ tsupport (g k) ⊆ U (i k)) ∧
      ∀ x, ∑ k, g k x = f x := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_tsupport f) U hU hcover
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hfc
  let T := hfin.toFinset
  let e := Fintype.equivFin T
  let g (i : ι) : E → ℝ := fun x => ρ i x * f x
  refine ⟨_, fun k => (e.symm k).val, fun k => g (e.symm k).val, ?_, ?_⟩
  · intro k
    exact ⟨((ρ _).contMDiff.contDiff).mul hf, hfc.mul_left,
      tsupport_mul_subset_left.trans (hρ _)⟩
  · intro x
    by_cases hx : x ∈ tsupport f
    · have hsum : ∑ i ∈ T, ρ i x = 1 := by
        rw [← ρ.sum_eq_one hx]
        refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
        exact hfin.mem_toFinset.mpr ⟨x, hi, hx⟩
      calc
        _ = ∑ i : T, g i.val x := e.symm.sum_comp (fun i : T => g i.val x)
        _ = ∑ i ∈ T, ρ i x * f x := by
          exact T.sum_attach (fun j => ρ j x * f x)
        _ = f x := by rw [← Finset.sum_mul, hsum, one_mul]
    · simp only [g, image_eq_zero_of_notMem_tsupport hx, mul_zero, Finset.sum_const_zero]

end RicciFlow.Geometry.Manifold
