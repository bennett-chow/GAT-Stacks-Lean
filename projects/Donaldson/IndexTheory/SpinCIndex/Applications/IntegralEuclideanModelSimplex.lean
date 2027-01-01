import IndexTheory.SpinCIndex.Applications.IntegralModelSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The same coefficient-one model simplex in Euclidean coordinates

The model conversion is the standard PiLp continuous linear equivalence,
not an arbitrary isomorphism with the integers. Its inverse transports
the original simplex class, and its action on standard basis orientations
is proved explicitly.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set Module
open DifferentialGeometry.Topology
namespace IndexTheory.SpinCIndex.IntegralEuclideanModelSimplex
open IntegralModelSimplex

def integralEuclideanModelIso (m : ℕ) :
    integralLocalHomology (m + 1) (0 : EuclideanSpace ℝ (Fin (m + 1))) ≅
      integralLocalHomology (m + 1) (0 : Fin (m + 1) → ℝ) :=
  integralRelativeHomologyHomeomorphIso (m + 1)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toHomeomorph
    ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ({0}ᶜ : Set (Fin (m + 1) → ℝ))
    (fun _ hx h => hx ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).injective
      (h.trans (map_zero _).symm)))
    (fun _ hx h => hx ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm.injective
      (h.trans (map_zero _).symm)))

def integralEuclideanModelSimplex (m : ℕ) :
    integralLocalHomology (m + 1) (0 : EuclideanSpace ℝ (Fin (m + 1))) :=
  (integralEuclideanModelIso m).inv.hom (integralModelSimplex m)

theorem integralEuclideanModelIso_modelSimplex (m : ℕ) :
    (integralEuclideanModelIso m).hom.hom (integralEuclideanModelSimplex m) = integralModelSimplex m :=
  congrArg (fun f => f.hom (integralModelSimplex m)) (integralEuclideanModelIso m).inv_hom_id

theorem euclidean_model_orientation (n : ℕ) :
    Orientation.map _ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toLinearEquiv
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation =
      (Pi.basisFun ℝ (Fin n)).orientation := by
  rw [← Basis.orientation_map]
  rfl

end IndexTheory.SpinCIndex.IntegralEuclideanModelSimplex
