/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import TransportedFrame

/-! # Read the same coordinate tuple on the two smooth loci -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

variable {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    [Algebra ℂ Y.functionField] [Algebra ℂ X.functionField] [Algebra ℂ Z.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- Algebraic Jacobian in the rational frame. -/
def chartMinor (Q : Module.Basis Iₙ Y.functionField (KaehlerDifferential ℂ Y.functionField))
    {g : V → (Sℂ ⟶ Y)} {E : Module.Basis Iₙ ℂ F} {i : V} (c : KltChart g E i) :
    Y.functionField :=
  Q.det fun l => KaehlerDifferential.D ℂ Y.functionField
    (algebraMap (Y.presheaf.stalk (g i pt)) Y.functionField
      (Y.presheaf.germ c.patch _ c.mem (c.sections l)))

/-- Analytic Jacobian in the fixed reference basis. -/
def chartJac {g : V → (Sℂ ⟶ Y)} {E : Module.Basis Iₙ ℂ F} {i : V}
    (c : KltChart g E i) : ℂ :=
  ((Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ i : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E

omit [IsManifold 𝓘(ℂ, F) ∞ V] [IsLocallyNoetherian X] in
/-- Keep the coordinate function itself unchanged. Its regular representatives
are pulled back by the morphism on the whole inverse image of the patch. -/
theorem pulled_chart (p : X ⟶ Y) (e : Y.functionField ≃+* X.functionField)
    (he : respects_stalks p e)
    (Q : Module.Basis Iₙ Y.functionField (KaehlerDifferential ℂ Y.functionField))
    (B : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (hf : PulledFrame e Q B) (a : V → (Sℂ ⟶ X)) (g : V → (Sℂ ⟶ Y))
    (hg : ∀ j, a j ≫ p = g j) {E : Module.Basis Iₙ ℂ F} {i : V} (c : KltChart g E i) :
    ∃ d : KltChart a E i, chartMinor B d = e (chartMinor Q c) ∧ chartJac d = chartJac c := by
  obtain rfl : (fun j => a j ≫ p) = g := funext hg
  let d : KltChart a E i := {
    patch := p ⁻¹ᵁ c.patch
    mem := c.mem
    sections := fun l => p.app c.patch (c.sections l)
    ψ := c.ψ
    nonsingular := c.nonsingular
    germ := by
      filter_upwards [c.germ] with j hj
      obtain ⟨h, hh⟩ := hj
      refine ⟨h, fun l => (hh l).trans ?_⟩
      have hm := p.germ_stalkMap_apply c.patch (a j pt) h (c.sections l)
      exact (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (a j) p)
        (Y.presheaf.germ c.patch _ h (c.sections l))).trans
          (congrArg (nativeDiscPointEvaluation (a j)) hm)
  }
  refine ⟨d, ?_, rfl⟩
  let t := fun l => algebraMap (Y.presheaf.stalk (p (a i pt))) Y.functionField
    (Y.presheaf.germ c.patch _ c.mem (c.sections l))
  refine Eq.trans ?_ (hf t)
  unfold chartMinor
  apply congrArg B.det
  funext l
  apply congrArg (KaehlerDifferential.D ℂ X.functionField)
  refine Eq.trans ?_ (he (a i pt) (Y.presheaf.germ c.patch _ c.mem (c.sections l))).symm
  exact congrArg (algebraMap (X.presheaf.stalk (a i pt)) X.functionField)
    (p.germ_stalkMap_apply c.patch (a i pt) c.mem (c.sections l)).symm

end MMPCheck.Projective
end
