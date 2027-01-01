import IndexTheory.Index.StabilizedKernelAtlas
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.SplitFiniteKernelBundle
open Set Topology Bundle
variable {X F B : Type*} [TopologicalSpace B]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous genuine split family with finite constant-rank actual
kernels has the existing literal total-space bundle. No extra stabilization,
continuous choice of inverse or continuous choice of basis is assumed. -/
theorem of_family (A : B → X →L[ℝ] F) (hA : Continuous A)
    (hs : ∀ b, ∃ R : F →L[ℝ] X, (A b).comp R = ContinuousLinearMap.id ℝ F)
    (hf : ∀ b, FiniteDimensional ℝ (A b).ker)
    (rank : ℤ) (hd : ∀ b, (Module.finrank ℝ (A b).ker : ℤ) = rank) :
    ∃ n : ℕ, ∃ V : VectorBundleCore ℝ B (Fin n → ℝ) B,
      ∃ H : V.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A,
      ∃ φ : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker,
        (∀ b v, (H ⟨b,v⟩).val.2 = (φ b v : X)) ∧
        (∀ z, (H z).val.1 = z.1) ∧
        (∀ b : B, (n : ℤ) = (Module.finrank ℝ (A b).ker : ℤ) ∧ (n : ℤ) = rank) := by
  classical
  let R : B → F →L[ℝ] X := fun b => (hs b).choose
  have hR (b : B) : (A b).comp (R b) = ContinuousLinearMap.id ℝ F := (hs b).choose_spec
  let : ∀ b, FiniteDimensional ℝ (A b).ker := hf
  let n := rank.toNat
  have hn (b : B) : n = Module.finrank ℝ (A b).ker := by
    dsimp [n]
    rw [← hd b]
    exact Int.toNat_natCast _
  let e : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker := fun b =>
    ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℝ).trans (hn b))
  refine ⟨n,StabilizedKernelAtlas.core A hA R hR e,
    StabilizedKernelAtlas.totalHomeomorph A hA R hR e,e,?_,?_,?_⟩
  · exact StabilizedKernelAtlas.totalHomeomorph_fiber A hA R hR e
  · exact StabilizedKernelAtlas.totalHomeomorph_base A hA R hR e
  · intro b
    rw [hn b]
    exact ⟨rfl,hd b⟩
end IndexTheory.Index.SplitFiniteKernelBundle
#lint- only unusedArguments simpNF synTaut
