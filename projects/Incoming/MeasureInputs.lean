/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AdaptedInputs
import FiberWeights
import KltRatioChange
import HermitianVolume
import PositiveRatio
import ChangeLocalForm
import RelativeAmple

/-! # From the prescribed Hermitian measure to a comparison ratio

The original canonical divisor and cover are arbitrary. The comparison
basis need not give the canonical divisor used to present the metric.
The only regularity used for the squared weights here is continuity on
the original charts. All measure identities use the same label space.
-/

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

/-- The function field with the given complex structure map. -/
abbrev modelScalars {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Sℂ) :
    Algebra ℂ X.functionField :=
  ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra

/-- Keep the given measure, norm, scalar multiplier and reference metric.
Pass to the centered cover, with the indicated principal correction. -/
def MeasureToModel : Prop :=
  ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [CompactSpace X]
    [Algebra ℂ Y.functionField] (s : X ⟶ Sℂ) [IsProper s] [TopologicalSpace (OverPoint s)]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V],
    letI : Algebra ℂ X.functionField := modelScalars s
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (e : Y.functionField ≃+* X.functionField)
      (Q : Module.Basis (Fin (Module.finrank ℂ F)) Y.functionField
        (KaehlerDifferential ℂ Y.functionField))
      (B : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
        (KaehlerDifferential ℂ X.functionField))
      (D : AlgebraicCycle X ℤ) (ℓ : ℕ) {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField)
      (cover : ∀ x : X, ∃ j, x ∈ U j) (H : κ → (Sℂ ⟶ X) → ℝ)
      (norm : ∀ x : OverPoint s, CartierNorm (fun y => (ℓ : ℤ) * D y) x.val)
      (a : V → OverPoint s) (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
      (C : ℝ) (μ : Measure V) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
      {n : ℕ} (i : X ⟶ Proj (grading n)),
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ c : ℂ, e (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c) →
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) B D →
    0 < ℓ → (∀ j, d j ≠ 0) →
    (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = (ℓ : ℤ) * D x) →
    FrameSquares (fun y => (ℓ : ℤ) * D y) Subtype.val U d H norm →
    (∀ j (x : OverPoint s), x.val pt ∈ U j →
      ContinuousAt (fun y : OverPoint s => H j y.val) x) →
    Continuous a → (∀ v, IsRegularLocalRing (X.presheaf.stalk ((a v).val pt))) →
    nativeDiscPointHeight s (Module.finrank ℂ F) →
    nativeDiscPointCompatible n i F (fun v => (a v).val) →
    nativeDiscPointStalkJets s F (fun v => (a v).val) →
    0 < C → HermitianVolume (fun v => (a v).val) B E ℓ U d H C μ →
    let k := fun x => (cover x).choose
    ∃ (R : V → ℝ) (A : AdaptedModel e Q a E h R),
      Continuous R ∧ μ = adaptedVolume h R ∧ A.ℓ = ℓ ∧ A.C = C ∧ A.S = H ∘ k ∧
      (∀ x, A.d x = B.det A.B ^ ℓ * d (k x)) ∧
      (∀ x : X, Order.coheight x = 1 →
        frameOrder e Q x = Scheme.ord (B.det A.B) x + D x)

end MMPCheck.Projective
end
