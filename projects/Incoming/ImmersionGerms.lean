/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the analytic structure on the regular locus.
-/
import ImmersionPatch
import ScalarExtension
import AmbientHolomorphic

/-! # The immersion criterion for the projective analytic germs -/

noncomputable section
open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {n : ℕ} {F Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]

/-- A continuous immersion with the given projective coordinates induces
exactly the ambient scalar holomorphic germs. Conversely equality of the
germs implies both continuity and the immersion condition. -/
theorem analytic_germs_iff_immersion (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading n)) [IsClosedImmersion i] (hi : i ≫ projectiveBase n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f)
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (p : Z → OverPoint s) :
    AnalyticGerms F (fun y => (f y).rep) p ↔
      Continuous p ∧ nativeDiscPointImmersion (grading n) i MvPolynomial.X
        (MvPolynomial.isHomogeneous_X ℂ) F (fun z => (p z).val (IsLocalRing.closedPoint ℂ))
        (fun z => nativeDiscPointEvaluation (p z).val) := by
  constructor
  · intro hg
    exact ⟨analytic_label_continuous (fun y => (f y).rep_nonzero) hg,
      analytic_immersion s i hi f hf hl p hg⟩
  rintro ⟨hp, hg⟩ z φ
  constructor
  · obtain ⟨b, hb, R, hR, hr, he⟩ := immersion_patch s i hi f hl p hg z
    exact scalar_extension (ratio_patches_of_embedding f hf) hp z b hb R hR hr he φ
  rintro ⟨g, h, he⟩
  have hs := (native_disc_marking_pointcompatible n i F (fun z => (p z).val) hg).1
  exact (ambient_holomorphic s (𝟙 X) i hi f hl (fun z => (p z).val) hs p
    (fun _ => (Category.comp_id _).symm) hp h).congr_of_eventuallyEq he

end MMPCheck.Projective
end
