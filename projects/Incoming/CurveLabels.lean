/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of the regular label argument and Peng Lu's curve charts.
-/
import RegularLabels

/-! # Analytic source labels on a normal curve

The regular locus is the entire curve. Use its prescribed scalar
holomorphic germs to compare the given charts with the ordinary
projective atlas. Select a full-rank patch on the prescribed manifold
before choosing the reference forms or the metric family.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck.Projective

universe uChart
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {n : ℕ}
    {F : Type uChart} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]

local notation "IC" => 𝓘(ℂ, F)

/-- The point labels determine a unique biholomorphism. The patch and
rank conclusions refer to the preferred charts of the supplied source. -/
theorem curve_labels (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (j : X ⟶ Proj (grading n)) [IsClosedImmersion j] (hj : j ≫ projectiveBase n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f)
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    [ChartedSpace F (OverPoint s)] [IsManifold IC ∞ (OverPoint s)]
    (hc : nativeDiscPointCompatible n j F (fun y : OverPoint s => y.val))
    (p : Z → OverPoint s) (hp : Function.Bijective p)
    (hg : AnalyticGerms F (fun y => (f y).rep) p) :
    ∃ a : Z ≃ₜ OverPoint s, (∀ z, a z = p z) ∧
      nativeDiscPointCompatible n j F (fun z => (p z).val) ∧
      (∃! b : Z ≃ₘ⟮IC, IC⟯ OverPoint s, ∀ z, b z = p z) ∧
      let m := fun z => (p z).val (IsLocalRing.closedPoint ℂ)
      let ε := fun z => nativeDiscPointEvaluation (p z).val
      let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
      let hw : ∀ i, w i ∈ grading n 1 := MvPolynomial.isHomogeneous_X ℂ
      ∃ k : Z → Fin (n + 1),
        (∀ z, nativeDiscRegularPatch (grading n) j w hw (m ∘ (chartAt F z).symm)
          (fun t => ε ((chartAt F z).symm t)) (chartAt F z z) (k z)) ∧
        ∀ z, Function.Injective (fderiv ℂ (fun x i =>
          nativeDiscPatchEval (grading n) j (m ∘ (chartAt F z).symm)
            (fun t => ε ((chartAt F z).symm t)) (w (k z))
            (Away.isLocalizationElem (hw (k z)) (hw i)) x) (chartAt F z z)) := by
  have ha := analytic_label_continuous (fun y => (f y).rep_nonzero) hg
  have hi := analytic_immersion s j hj f hf hl p hg
  have hZ := native_disc_marking_pointcompatible n j F (fun z => (p z).val) hi
  have hh := labels_holomorphic j (fun y : OverPoint s => y.val) hc p ha hZ.1
  have ho : IsOpenMap p := by
    apply germ_open (q := id) p hh (w := fun y => (f y).rep) hg
    intro y g h
    exact ambient_holomorphic s (𝟙 X) j hj f hl (fun v : OverPoint s => v.val) hc.1
      id (fun _ => (Category.comp_id _).symm) continuous_id h
  let a := (Equiv.ofBijective p hp).toHomeomorphOfContinuousOpen ha ho
  refine ⟨a, fun _ => rfl, hZ, hc.2.2 a n j hi, ?_⟩
  exact ⟨fun z => Classical.choose (hi z), fun z => (Classical.choose_spec (hi z)).1,
    fun z => (Classical.choose_spec (hi z)).2⟩

end MMPCheck.Projective
end
