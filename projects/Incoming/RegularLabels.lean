/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted recovery of the labelled regular atlas.
-/
import AnalyticImmersion
import GermOpen
import AmbientHolomorphic

/-! # The label map identifies the regular analytic manifolds

The supplied label is just a bijection onto the specified subset of
complex points, with the restricted analytic germs. The ordinary
topology, openness and compatibility with the projective embedding follow.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold
open scoped Manifold ContDiff Topology
open private back_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback

namespace MMPCheck.Projective

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Z : Type u} [TopologicalSpace Z] [ChartedSpace F Z]

local notation "IC" => 𝓘(ℂ, F)

/-- The map into a compatible regular atlas is holomorphic if it is
continuous and regular sections evaluate holomorphically in its source. -/
theorem labels_holomorphic {V : Type u} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold IC ∞ V] (i : X ⟶ Proj (grading n)) (r : V → (Sℂ ⟶ X))
    (hc : nativeDiscPointCompatible n i F r) (a : Z → V) (ha : Continuous a)
    (hs : nativeDiscPointSections F (fun x => r (a x) (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (r (a x)))) : ContMDiff IC IC ∞ a := by
  intro x
  obtain ⟨b, hb, hrank⟩ := hc.2.1 (a x)
  refine back_patch (grading n) i MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
    (fun y => r y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (r y))
    a x (chartAt F (a x)) b (IsManifold.chart_mem_maximalAtlas (a x))
    (mem_chart_source F (a x)) hb hc.1.1.1 ha.continuousAt ?_ hrank
  intro W hx u
  obtain ⟨E, _, hE⟩ := hs.1.2 W x hx
  have hval := Eventually.of_forall (f := 𝓝 x) fun y hy => hE y hy u
  exact ⟨fun y => E y u, hs.2 W x hx u _ hval, hval⟩

/-- No topological hypothesis on the given labels is needed. The
ordinary homeomorphism is forced by the scalar germ comparison. -/
theorem regular_labels {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold IC ∞ Z] (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading n)) [IsClosedImmersion i] (hi : i ≫ projectiveBase n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f)
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (A : Set (OverPoint s)) [ChartedSpace F A] [IsManifold IC ∞ A]
    (hc : nativeDiscPointCompatible n i F (fun v : A => v.val.val))
    (p : Z → OverPoint s) (hp : Function.Injective p) (hr : Set.range p = A)
    (hg : AnalyticGerms F (fun y => (f y).rep) p) :
    ∃ a : Z ≃ₜ A, (∀ z, (a z).val = p z) ∧
      nativeDiscPointImmersion (grading n) i MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
        F (fun z => (a z).val.val (IsLocalRing.closedPoint ℂ))
          (fun z => nativeDiscPointEvaluation (a z).val.val) := by
  have hmem (z : Z) : p z ∈ A := hr ▸ Set.mem_range_self z
  let a : Z → A := fun z => ⟨p z, hmem z⟩
  have ha : Continuous a :=
    (analytic_label_continuous (fun y => (f y).rep_nonzero) hg).subtype_mk hmem
  have hb : Function.Bijective a := by
    refine ⟨fun x y h => hp (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨z, hz⟩ := (show y.val ∈ Set.range p by rw [hr]; exact y.property)
    exact ⟨z, Subtype.ext hz⟩
  have hj := analytic_immersion s i hi f hf hl p hg
  have hs := (native_disc_marking_pointcompatible n i F (fun z => (p z).val) hj).1
  have hh := labels_holomorphic i (fun v : A => v.val.val) hc a ha hs
  have ho : IsOpenMap a := by
    apply germ_open (q := Subtype.val) a hh (w := fun y => (f y).rep) hg
    intro v g h
    exact ambient_holomorphic s (𝟙 X) i hi f hl (fun y : A => y.val.val) hc.1
      Subtype.val (fun _ => (Category.comp_id _).symm) continuous_subtype_val h
  exact ⟨(Equiv.ofBijective a hb).toHomeomorphOfContinuousOpen ha ho, fun _ => rfl, hj⟩

end MMPCheck.Projective
end
