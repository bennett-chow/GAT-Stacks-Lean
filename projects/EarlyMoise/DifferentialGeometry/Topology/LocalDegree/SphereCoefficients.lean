import DifferentialGeometry.Topology.Homology.Reduced.MayerVietorisCoefficients
import DifferentialGeometry.Topology.LocalDegree.ZeroSphereCoefficients

open CategoryTheory

noncomputable section

universe u

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology

variable {k : Type u} [Ring k] {R S : ModuleCat.{u} k} (φ : R ⟶ S)
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (v : Metric.sphere (0 : E) 1)

@[reassoc]
theorem sphereEquatorReducedHomologyIso_coefficient_naturality (n : ℕ) :
    reducedSingularHomologyCoefficientMap φ (TopCat.of (Metric.sphere (0 : E) 1)) (n + 1) ≫
        (sphereEquatorReducedHomologyIso S v n).hom =
      (sphereEquatorReducedHomologyIso R v n).hom ≫
        reducedSingularHomologyCoefficientMap φ (TopCat.of (EquatorialSphere v)) n := by
  have hpos := contractibleSpace_poleComplement v
  have hneg := contractibleSpace_poleComplement (-v)
  have hcover : ∀ x : Metric.sphere (0 : E) 1,
      x ∈ (poleComplement v : Set (Metric.sphere (0 : E) 1)) ∨
        x ∈ (poleComplement (-v) : Set (Metric.sphere (0 : E) 1)) := by
    intro x
    change x ∈ (poleComplement v ⊔ poleComplement (-v))
    rw [poleComplement_sup]
    trivial
  have hconnecting := reducedMayerVietorisConnectingIso_coefficient_naturality φ
    (TopCat.of (Metric.sphere (0 : E) 1)) _ _
    (poleComplement v).isOpen (poleComplement (-v)).isOpen hcover n
  have hequator := reducedSingularHomologyCoefficientMap_naturality φ
    (sphereCoverToEquator v) n
  have hleft := congrArg (fun f => f ≫
    reducedSingularHomologyMap S (sphereCoverToEquator v) n) hconnecting
  have hright := congrArg (fun f =>
    (reducedMayerVietorisConnectingIso R (TopCat.of (Metric.sphere (0 : E) 1)) _ _
      (poleComplement v).isOpen (poleComplement (-v)).isOpen hcover n).hom ≫ f) hequator.symm
  exact ((Category.assoc _ _ _).symm.trans hleft).trans
    ((Category.assoc _ _ _).trans (hright.trans (Category.assoc _ _ _).symm))

variable {k : Type} [Ring k] {R S : ModuleCat k} (φ : R ⟶ S)

@[reassoc]
theorem euclideanSphereReducedHomologySuccIso_coefficient_naturality (d n : ℕ) :
    reducedSingularHomologyCoefficientMap φ
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (n + 1) ≫
        (euclideanSphereReducedHomologySuccIso S d n).hom =
      (euclideanSphereReducedHomologySuccIso R d n).hom ≫
        reducedSingularHomologyCoefficientMap φ
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) n := by
  simp only [euclideanSphereReducedHomologySuccIso, Iso.trans_hom,
    reducedSingularHomologyIso_hom]
  rw [← Category.assoc, sphereEquatorReducedHomologyIso_coefficient_naturality,
    Category.assoc, ← reducedSingularHomologyCoefficientMap_naturality, ← Category.assoc]

variable {R : ModuleCat ℤ} (φ : ModuleCat.of ℤ ℤ ⟶ R)

theorem euclideanSphereTopGenerator_coefficient_connecting (d : ℕ) :
    (euclideanSphereReducedHomologySuccIso R (d + 1) d).hom
        (reducedSingularHomologyCoefficientMap φ (TopCat.of (EuclideanSphere (d + 1))) (d + 1)
          (euclideanSphereTopGenerator (d + 1))) =
      reducedSingularHomologyCoefficientMap φ (TopCat.of (EuclideanSphere d)) d
        (euclideanSphereTopGenerator d) := by
  have h := congrArg (fun f => f (euclideanSphereTopGenerator (d + 1)))
    (euclideanSphereReducedHomologySuccIso_coefficient_naturality φ (d + 1) d)
  simpa only [ModuleCat.comp_apply, euclideanSphereTopGenerator_connecting] using h


theorem euclideanSphereTopGenerator_coefficient_ne_zero (hφ : φ 1 ≠ 0) (d : ℕ) :
    reducedSingularHomologyCoefficientMap φ (TopCat.of (EuclideanSphere d)) d
      (euclideanSphereTopGenerator d) ≠ 0 := by
  induction d with
  | zero => exact euclideanSphereTopGenerator_zero_coefficient_ne_zero φ hφ
  | succ d ih =>
    intro h
    apply ih
    rw [← euclideanSphereTopGenerator_coefficient_connecting φ d, h]
    exact map_zero (euclideanSphereReducedHomologySuccIso R (d + 1) d).hom.hom

theorem euclideanSphereTopGenerator_mod_two_ne_zero (d : ℕ) :
    reducedSingularHomologyCoefficientMap
      (ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap)
      (TopCat.of (EuclideanSphere d)) d (euclideanSphereTopGenerator d) ≠ 0 :=
  euclideanSphereTopGenerator_coefficient_ne_zero _ one_ne_zero d

end DifferentialGeometry.LocalDegree
