import Continuation.SignatureFormCalculus.Wedge
import Continuation.SignatureExteriorCovariant.ExteriorComparison
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-! The graded product rule for the original exterior derivative and exterior product. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {k l : ℕ}

/-- The graded Leibniz rule on the original ordered tangent slots. -/
theorem exteriorDerivative_wedge_apply (α : DifferentialForm I M k) (β : DifferentialForm I M l)
    (x : M) (v : Fin (k + l + 1) → TangentSpace I x) :
    exteriorDerivative (wedge α β) x v =
      wedge (exteriorDerivative α) β x (v ∘ Fin.cast (by omega)) +
      (-1 : ℝ) ^ k • wedge α (exteriorDerivative β) x (v ∘ Fin.cast (by omega)) := by
  have hd {s : ℕ} (η : DifferentialForm I M s) :
      TauCeti.mextDeriv (fun y => η y) = fun y => exteriorDerivative η y :=
    (funext (exteriorDerivative_eq_mextDeriv η)).symm
  have h := TauCeti.SmoothForm.mextDeriv_wedge_apply (differentialFormEquivSmoothForm I M k α)
    (differentialFormEquivSmoothForm I M l β) x v
  change TauCeti.mextDeriv (TauCeti.RoughForm.wedge (I := I) (fun y => α y) (fun y => β y)) x v =
    TauCeti.RoughForm.wedge (TauCeti.mextDeriv (fun y => α y)) (fun y => β y) x
      (v ∘ Fin.cast (by omega)) +
    (-1 : ℝ) ^ k • TauCeti.RoughForm.wedge (fun y => α y) (TauCeti.mextDeriv (fun y => β y)) x
      (v ∘ Fin.cast (by omega)) at h
  rw [← coe_wedge_eq_roughForm_wedge α β, hd (wedge α β), hd α, hd β,
    ← coe_wedge_eq_roughForm_wedge (exteriorDerivative α) β,
    ← coe_wedge_eq_roughForm_wedge α (exteriorDerivative β)] at h
  exact h

end DifferentialGeometry.DifferentialForm
