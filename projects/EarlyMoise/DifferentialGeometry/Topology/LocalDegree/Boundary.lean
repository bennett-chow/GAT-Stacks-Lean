import DifferentialGeometry.Topology.LocalDegree.ClosedBall
import DifferentialGeometry.Topology.LocalDegree.SphereDegree

open CategoryTheory Set Metric

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology
open DifferentialGeometry.Topology (sphereAffineHomeomorph)

universe u

section Maps

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E} {r : ℝ}
  (hr : 0 < r) (f : C(closedBall a r, F))
  (hf : ∀ x : closedBall a r, x.val ∈ sphere a r → f x ≠ 0)

noncomputable def normalizedBoundaryMap : C(sphere (0 : E) 1, sphere (0 : F) 1) :=
  (puncturedSpaceSphereHomotopyEquiv F).toFun.comp
    ⟨fun x =>
      ⟨f ⟨sphereAffineHomeomorph a r hr x,
        sphere_subset_closedBall (sphereAffineHomeomorph a r hr x).property⟩,
        hf _ (sphereAffineHomeomorph a r hr x).property⟩, by fun_prop⟩

theorem normalizedBoundaryMap_apply (x : sphere (0 : E) 1) :
    (normalizedBoundaryMap hr f hf x : F) =
      let y := sphereAffineHomeomorph a r hr x
      ‖f ⟨y.val, sphere_subset_closedBall y.property⟩‖⁻¹ •
        f ⟨y.val, sphere_subset_closedBall y.property⟩ :=
  puncturedSpaceSphereHomotopyEquiv_apply F _

variable {k : Type u} [Ring k] (A : ModuleCat.{u} k)

theorem closedBallRelativeHomologyMap_sphere_comparison (n : ℕ) :
    (closedBallBoundaryHomologyIso a r hr A n).inv ≫
      closedBallRelativeHomologyMap A f hf (n + 1) ≫
      (relativeReducedConnectingIso (TopCat.of F) ({0}ᶜ : Set F) A n).hom ≫
      (reducedSingularHomologyIso A (puncturedSpaceSphereHomotopyEquiv F) n).hom =
    reducedSingularHomologyMap A (TopCat.ofHom (normalizedBoundaryMap hr f hf)) n := by
  let _ : ContractibleSpace (closedBall a r) :=
    (convex_closedBall a r).contractibleSpace ⟨a, mem_closedBall_self hr.le⟩
  have hn := relativeReducedConnectingIso_naturality A
    (X := TopCat.of (closedBall a r)) (Y := TopCat.of F)
    (s := {x : closedBall a r | x.val ∈ sphere a r}) (t := ({0}ᶜ : Set F))
    (TopCat.ofHom f) hf n
  dsimp only [closedBallBoundaryHomologyIso, Iso.trans_inv]
  simp only [Category.assoc]
  unfold closedBallRelativeHomologyMap
  have hn' := congrArg (fun g => g ≫
    (reducedSingularHomologyIso A (X := TopCat.of ({0}ᶜ : Set F))
      (Y := TopCat.of (sphere (0 : F) 1)) (puncturedSpaceSphereHomotopyEquiv F) n).hom) hn
  simp only [Category.assoc] at hn'
  rw [← hn', Iso.inv_hom_id_assoc]
  simp only [reducedSingularHomologyIso_inv, reducedSingularHomologyIso_hom]
  rw [← reducedSingularHomologyMap_comp, ← reducedSingularHomologyMap_comp]
  rfl

end Maps

variable {d : ℕ} {a : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ}
  (hr : 0 < r) (f : C(closedBall a r, EuclideanSpace ℝ (Fin (d + 1))))
  (hf : ∀ x : closedBall a r, x.val ∈ sphere a r → f x ≠ 0)

theorem euclideanBallDegree_eq_sphereDegree :
    euclideanBallDegree hr f hf = euclideanSphereDegree (normalizedBoundaryMap hr f hf) := by
  have h := congrArg (fun g => g (euclideanSphereTopGenerator d))
    (closedBallRelativeHomologyMap_sphere_comparison hr f hf (ModuleCat.of ℤ ℤ) d)
  exact congrArg (euclideanSphereTopReducedHomologyEquiv d) h

end DifferentialGeometry.LocalDegree
