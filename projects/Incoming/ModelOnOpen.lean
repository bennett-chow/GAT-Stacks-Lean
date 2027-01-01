/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import PositiveModel
import RatioReference

/-! # Retain the geometric data of one model on the comparison domain -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open MeasureTheory DifferentialGeometry.Integral.Measure
attribute [local instance] MvPolynomial.gradedAlgebra
universe v

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [CompactSpace X]
    [Algebra ℂ Y.functionField] {s : X ⟶ Sℂ} [IsProper s] [TopologicalSpace (OverPoint s)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type v} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
variable [T2Space U] [SigmaCompactSpace U] [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace U := borel U
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : BorelSpace V := ⟨rfl⟩

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)

/-- The original regular-locus measure determines an adapted model
on any parametrized open and in any common reference metric. All
global stalks and the original normalization are retained. -/
theorem model_on_open
    {n : ℕ} (i : X ⟶ Proj (grading n)) (e : Y.functionField ≃+* X.functionField)
    (Q : Module.Basis Iₙ Y.functionField (KaehlerDifferential ℂ Y.functionField))
    (a : U → OverPoint s) (E : Module.Basis Iₙ ℂ F) (μ : Measure U) {κ : Type*}
    (h : SmoothRiemannianMetric II U) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    letI : Algebra ℂ X.functionField := modelScalars s
    (∀ z : ℂ, e (algebraMap ℂ Y.functionField z) = algebraMap ℂ X.functionField z) →
    ∀ A : PresentedVolume i a E μ κ (fun _ => rfl),
    ∀ j : V → U, nativeDiscPointForward F j → ∀ k : SmoothRiemannianMetric II V,
    ∃ (S : V → ℝ) (B : AdaptedModel e Q (a ∘ j) E k S),
      Continuous S ∧ μ.comap j = adaptedVolume k S ∧
      ∀ x : X, Order.coheight x = 1 →
        frameOrder e Q x = Scheme.ord (A.B.det B.B) x + A.D x := by
  let : Algebra ℂ X.functionField := modelScalars s
  intro he A j hj k
  obtain ⟨R, M, cr, m, hp, shift⟩ := positive_model i e Q a E μ h hn he A
  obtain ⟨S, cs, vol, ratio⟩ := ratio_on_reference j hj (r := fun y => (a y).val)
    A.compat.1 M.pos M.mem (fun i x _ => hp i (a x).val) M.ratio cr k
  let B : AdaptedModel e Q (a ∘ j) E k S := {
    B := M.B
    frame := M.frame
    ℓ := M.ℓ
    pos := M.pos
    U := M.U
    mem := M.mem
    d := M.d
    eqn := M.eqn
    S := M.S
    C := M.C
    scale := M.scale
    weight := M.weight
    cont := M.cont
    ratio := ratio
  }
  exact ⟨S, B, cs, (congrArg (Measure.comap j) m).trans vol, shift⟩

end MMPCheck.Projective
end
