import Continuation.SignatureCurvaturePotential.Freeze
import Continuation.SignatureCurvaturePotential.EvaluationCriterion

/-! Smoothness of the original tail-freezing tensor operation and field. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMultilinear
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

theorem contMDiffAt_freezeFirstTwo0S {m : WithTop ℕ∞} [ENat.LEInfty m] {s : ℕ} {x₀ : M}
    (A : ∀ x : M, Tensor0SSpace (s + 2) I x)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel (s + 2) ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel (s + 2) ℝ E) x (A x)) x₀)
    (Y : Fin s → ∀ x : M, TangentSpace I x)
    (hY : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) m
      (fun x => TotalSpace.mk' E x (Y i x)) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel 2 ℝ E) x
        (freezeFirstTwo0S (A x) (fun i => Y i x))) x₀ := by
  have hm : m ≤ ∞ := ENat.LEInfty.out
  have : IsManifold I (m + 1) M := IsManifold.of_le (n := ∞)
    (calc m + 1 ≤ ∞ + 1 := add_le_add hm le_rfl
          _ = ∞ := ENat.coe_top_add_one)
  apply (contMDiffAt_section_iff_apply _).mpr
  intro v hv
  let w : Fin (s + 2) → ∀ x : M, TangentSpace I x :=
    Fin.cases (v 0) (Fin.cases (v 1) Y)
  have hw : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) m
      (fun x => TotalSpace.mk' E x (w i x)) x₀ := by
    intro i
    exact Fin.cases (hv 0) (Fin.cases (hv 1) hY) i
  have hsmooth := contMDiffAt_section_apply A hA w hw
  refine hsmooth.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  have hvec : (fun i => v i x) = vec2 (v 0 x) (v 1 x) := by
    funext i
    fin_cases i <;> rfl
  change freezeFirstTwo0S (A x) (fun i => Y i x) (fun i => v i x) =
    A x (fun i => w i x)
  rw [hvec, freezeFirstTwo0S_apply]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i

end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def freezeTailField {s : ℕ}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (Y : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  ⟨fun x => freezeFirstTwo0S (A x) (fun i => Y i x), fun x =>
    contMDiffAt_freezeFirstTwo0S A (A.contMDiff x)
      (fun i => Y i) (fun i => (Y i).contMDiff x)⟩

@[simp] theorem freezeTailField_apply {s : ℕ}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (Y : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    freezeTailField (I := I) (M := M) A Y x =
      freezeFirstTwo0S (I := I) (A x) (fun b : Fin s => Y b x) := rfl

end DifferentialGeometry.Tensor.RSTensor
