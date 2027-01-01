import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCertificateSphereFacesApplications

/-!
# End disks on a partitioned face

Ricci Flow Stacks Project, Chapters 19–20.
Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/

open DifferentialGeometry.Topology GC.Endpoint GC.GraphManifold GC.GraphManifold.Assembly

namespace RicciFlowStacksProject

variable {W : CompactCarrier} {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) {f : Fin D.faceCount}

/-- A partitioned sphere face receives two end disks. -/
theorem end_disks_on_sphere (hf : D.faceKind f = .partitioned)
    (φ : D.face f ≃ₜ SphereTwo) : Fintype.card (D.FaceEnd f) = 2 := by
  exact (D.card_faceStratum_eq_one_and_card_faceEnd_eq_two hf φ).2

/-- A partitioned torus face receives no end disks. -/
theorem end_disks_on_torus (hf : D.faceKind f = .partitioned)
    (φ : D.face f ≃ₜ Circle × Circle) : Fintype.card (D.FaceEnd f) = 0 := by
  exact (D.card_faceStratum_eq_one_and_card_faceEnd_eq_zero hf φ).2

end RicciFlowStacksProject

#print axioms RicciFlowStacksProject.end_disks_on_sphere
#print axioms RicciFlowStacksProject.end_disks_on_torus
