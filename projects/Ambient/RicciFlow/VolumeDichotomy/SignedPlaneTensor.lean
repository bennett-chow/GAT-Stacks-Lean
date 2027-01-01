import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceZeroExtension
import DifferentialGeometry.Tensor.RSTensor.Algebra.Contraction

/-! # The actual horizontal Hodge tensor, extended by zero

The construction is polynomial in the actual metric, curvature and a smooth
normal representative. It therefore defines a smooth tensor even away from
the neighborhood where that representative is unit. On a regular potential
level take any smooth representative of the genuine potential unit normal.
-/
noncomputable section
open Bundle Manifold Filter IsManifold ContinuousLinearMap DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Insert a smooth vector in the first slot of a genuine smooth tensor. -/
def smoothTensorInsertFirst {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    (ν : SmoothTangentField (I := I) (M := M)) :
    Tensor0SField (I := I) (M := M) ∞ s := by
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (s + 1)
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
  refine ⟨contractTensor0SFieldFun s (fun x => A x) (fun x => ν x), ?_⟩
  intro x₀
  rw [contMDiffAt_section]
  have hA := A.contMDiff x₀
  rw [contMDiffAt_section] at hA
  have hν := ν.contMDiff x₀
  rw [contMDiffAt_section] at hν
  have h_combine :
      ContMDiffAt I 𝓘(ℝ, Tensor0SModel s ℝ E) ∞
        (fun x => modelInteriorBilinear ℝ E s
          ((trivializationAt E (TangentSpace I) x₀ ⟨x, ν x⟩).2)
          ((trivializationAt (Tensor0SModel (s + 1) ℝ E)
            (fun x => Tensor0SSpace (s + 1) I x) x₀ ⟨x, A x⟩).2)) x₀ :=
    ((contMDiffAt_const (c := modelInteriorBilinear ℝ E s)).clm_apply hν).clm_apply hA
  refine h_combine.congr_of_eventuallyEq ?_
  have hbase := (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ x₀)
  filter_upwards [hbase] with x hx
  ext v
  set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ x with hsymmL
  set gtilde : E := (trivializationAt E (TangentSpace I) x₀ ⟨x, ν x⟩).2 with hgtilde
  rw [Tensor0SSpace.trivializationAt_apply (𝕜 := ℝ) (I := I)
    (x₀ := x₀) (x := x) s]
  change interiorProduct s x (ν x) (A x) (fun i => symmL (v i)) = _
  rw [interior_product_apply]
  change (A x) (Fin.cons (ν x) (fun i => symmL (v i))) =
    (trivializationAt (Tensor0SModel (s + 1) ℝ E)
      (fun x => Tensor0SSpace (s + 1) I x) x₀ ⟨x, A x⟩).2 (Fin.cons gtilde v)
  rw [Tensor0SSpace.trivializationAt_apply (𝕜 := ℝ) (I := I)
    (x₀ := x₀) (x := x) (s + 1)]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i
  · change (ν x : E) = symmL gtilde
    have h := (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt
      (R := ℝ) hx (ν x)
    have hcl : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x (ν x) =
      gtilde := by
      change (trivializationAt E (TangentSpace I) x₀).linearMapAt ℝ x (ν x) = _
      rw [(trivializationAt E (TangentSpace I) x₀).coe_linearMapAt_of_mem (R := ℝ) hx]
    rw [hcl] at h
    exact h.symm
  · intro j
    rfl

@[simp] theorem smoothTensorInsertFirst_apply {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (v : Fin s → TangentSpace I x) :
    smoothTensorInsertFirst A ν x v = A x (Fin.cons (ν x) v) := rfl

end RicciFlow.VolumeDichotomy
