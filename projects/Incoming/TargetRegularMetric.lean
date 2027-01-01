/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the metric on the regular target.
-/
import CanonicalDensity

/-! # The metric induced by the projective potentials on the regular target

Apply the projective comparison to the identity morphism. Every point
then lies on its isomorphism locus, so the glued form is positive on
the entire regular manifold.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V]

local notation "II" => 𝓘(ℝ, E)

set_option maxHeartbeats 800000 in
-- Compare the two dependent families of projective patch coordinates.
/-- The prescribed ambient potentials give a form and its associated
Riemannian metric on the same regular target. -/
theorem target_projective_metric {X : Scheme.{0}} [IsIntegral X]
    (n : ℕ) (j : X ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    (s : X ⟶ Sℂ) (hj : j ≫ baseℂ n = s) (r : V → (Sℂ ⟶ X))
    (hin : Function.Injective r) (hr : ∀ x, r x ≫ s = 𝟙 _)
    (hc : nativeDiscPointCompatible n j E r)
    (a : (Sℂ ⟶ X) → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ) :
    let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hv : ∀ l, v l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    let m := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (r y)
    let H := fun x y => P (r x) fun l => nativeDiscPatchEval (gradeℂ n) j m ε
      (v (a (r x))) (Away.isLocalizationElem (hv (a (r x))) (hv l)) y
    nativeDiscPointAtlas (gradeℂ n) s j v hv a P →
      ∃ B : Form E V 2, nativeDiscPointModel H B ∧
        ∃ h : SmoothRiemannianMetric II V, ∀ x v w,
          h.inner x v w = B x ![v, canonicalRealTangentJ x w] := by
  intro v hv m ε H hatlas
  let q := fun x => r x ≫ 𝟙 X
  have hq : q = r := funext fun x => Category.comp_id (r x)
  have hs : ∀ x, q x ≫ s = 𝟙 _ := by rw [hq]; exact hr
  have hg := (native_disc_marking_pointatlas (gradeℂ n) (𝟙 X) s j v hv a P
    hatlas r hs hc.1).1
  obtain ⟨B, hB, _⟩ := native_disc_marking_pointmodel (gradeℂ n) (𝟙 X ≫ j)
    v hv m ε (a ∘ q) (fun x => P (q x)) hc.1 hg
  have hpos := native_disc_marking_pointisopositive n n (𝟙 X) j j s
    (by rw [Category.id_comp, hj]) hj r hin (by rw [Category.id_comp]; exact hr)
    hc a P hatlas B hB
  have hp (x : V) : PosAt B x := hpos x ⟨⊤, trivial, inferInstance⟩
  refine ⟨B, ?_, metricOfPositiveReal11Form canonicalRealTangentJ B
    canonicalRealTangentJ_sq hB.1.2 hp, ?_⟩
  · rw [Category.id_comp, hq] at hB
    exact hB
  · exact metricOfPositiveReal11Form_inner canonicalRealTangentJ B
      canonicalRealTangentJ_sq hB.1.2 hp

end MMPCheck
end
