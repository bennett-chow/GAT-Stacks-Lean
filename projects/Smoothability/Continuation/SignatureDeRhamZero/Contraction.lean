import Continuation.SignatureSmoothContractible.PointComparison
import Continuation.SignatureSmoothContractible.PrismOperator

/-! Point evaluation on original smooth singular cohomology in degree zero. -/
noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : ℝ × M → M} {c : M}

theorem homCochainPullback_slice_of_eq_id (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h1 : ∀ x, F (1, x) = x) (k : ℕ) (α : SmoothCochain I M k) :
    homCochainPullback (fun x => F (1, x)) (contMDiff_slice hF 1) k α = α := by
  funext σ
  exact congrArg α (SmoothSimplex.ext fun y => h1 (σ.1 y))

theorem homCochainPullback_slice_of_eq_const (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c) (k : ℕ) (α : SmoothCochain I M k) :
    homCochainPullback (fun x => F (0, x)) (contMDiff_slice hF 0) k α =
      fun _ => α (SmoothSimplex.const c k) := by
  funext σ
  exact congrArg α (SmoothSimplex.ext fun y => h0 (σ.1 y))

/-- On a smoothly contractible manifold a zero-cocycle is its value at the contraction point. -/
theorem smoothCocycle_zero_eq_const_of_contraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c) (h1 : ∀ x, F (1, x) = x) (α : SmoothCochain I M 0)
    (hα : smoothCoboundary 0 α = 0) : α = fun _ => α (SmoothSimplex.const c 0) := by
  have h := prismOperator_smoothCoboundary_zero hF α
  rw [hα, map_zero, homCochainPullback_slice_of_eq_id hF h1,
    homCochainPullback_slice_of_eq_const hF h0] at h
  exact sub_eq_zero.mp h.symm

/-- On a smoothly contractible manifold Kronecker evaluation on its unit point class
is bijective in degree zero. -/
theorem smoothPointEvaluation_bijective_of_contraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c) (h1 : ∀ x, F (1, x) = x) :
    Function.Bijective (fun x : smoothSingularCohomology I M 0 =>
      kroneckerPairing I M 0 x (smoothPointClass c)) := by
  constructor
  · intro x y hxy
    obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective 0 x
    obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective 0 y
    change kroneckerPairing I M 0 (smoothCocycleClass 0 α) (smoothPointClass c) =
      kroneckerPairing I M 0 (smoothCocycleClass 0 β) (smoothPointClass c) at hxy
    rw [kroneckerPairing_smoothPointClass, kroneckerPairing_smoothPointClass] at hxy
    apply congrArg (smoothCocycleClass 0)
    apply Subtype.ext
    exact (smoothCocycle_zero_eq_const_of_contraction hF h0 h1 α.1 α.2).trans
      ((funext fun _ => hxy).trans
        (smoothCocycle_zero_eq_const_of_contraction hF h0 h1 β.1 β.2).symm)
  · intro b
    let α : (smoothCoboundary (I := I) (M := M) 0).ker :=
      ⟨fun _ => b, LinearMap.mem_ker.2 (smoothCoboundary_zero_const b)⟩
    exact ⟨smoothCocycleClass 0 α, kroneckerPairing_smoothPointClass α c⟩

end IndexTheory.DeRham
