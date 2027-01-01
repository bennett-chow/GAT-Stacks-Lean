/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import MeasureInputs
import AdaptedWeight

/-! # Lower ratio directly from Hermitian volume presentations

Each presentation is on the same comparison manifold. It uses a
pluricanonical divisor, fiber norm and measure, on its own model.
The presentations may use unrelated rational bases, Cartier indices,
covers and normalizing constants. The common target needs no canonical
divisor. The proof will choose its own rational frame.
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

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace V]
    [ChartedSpace F V]

private local instance : MeasurableSpace V := borel V

/-- The geometric inputs on one side. A single original Hermitian
frame test per point is the measure convention. -/
structure PresentedVolume [Algebra ℂ X.functionField]
    {n : ℕ} (i : X ⟶ Proj (grading n)) (a : V → OverPoint s)
    (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) (μ : Measure V) (κ : Type*)
    (scalars : ∀ c : ℂ, algebraMap ℂ X.functionField c =
      X.presheaf.germ ⊤ (genericPoint X) (by simp) (baseSection s c)) where
  B : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
    (KaehlerDifferential ℂ X.functionField)
  D : AlgebraicCycle X ℤ
  canonical : IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) scalars B D
  ℓ : ℕ
  pos : 0 < ℓ
  U : κ → X.Opens
  d : κ → X.functionField
  cover : ∀ x : X, ∃ j, x ∈ U j
  nz : ∀ j, d j ≠ 0
  ord : ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = (ℓ : ℤ) * D x
  H : κ → (Sℂ ⟶ X) → ℝ
  norm : ∀ x : OverPoint s, CartierNorm (fun y => (ℓ : ℤ) * D y) x.val
  squares : FrameSquares (fun y => (ℓ : ℤ) * D y) Subtype.val U d H norm
  cont : ∀ j (x : OverPoint s), x.val pt ∈ U j →
    ContinuousAt (fun y : OverPoint s => H j y.val) x
  labels : Continuous a
  reg : ∀ v, IsRegularLocalRing (X.presheaf.stalk ((a v).val pt))
  dim : nativeDiscPointHeight s (Module.finrank ℂ F)
  compat : nativeDiscPointCompatible n i F (fun v => (a v).val)
  jets : nativeDiscPointStalkJets s F (fun v => (a v).val)
  C : ℝ
  scale : 0 < C
  volume : HermitianVolume (fun v => (a v).val) B E ℓ U d H C μ

/-- The lower ratio for every positive continuous density representative
of the outgoing measure, including the one recovered by the scalar law. -/
def PresentedWeight : Prop :=
  ∀ {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] [IsLocallyNoetherian Y]
    [CompactSpace X] [CompactSpace Z]
    (p : X ⟶ Y) (r : Z ⟶ Y) (s : X ⟶ Sℂ) (t : Z ⟶ Sℂ) (u : Y ⟶ Sℂ)
    [IsProper p] [IsProper s] [IsProper t] (_ : p ≫ u = s) (_ : r ≫ u = t)
    {i j l : ℕ} (iX : X ⟶ Proj (grading i)) (iZ : Z ⟶ Proj (grading j))
    (iY : Y ⟶ Proj (grading l))
    [IsClosedImmersion iX] [IsClosedImmersion iZ] [IsClosedImmersion iY],
    iX ≫ projectiveBase i = s → iZ ≫ projectiveBase j = t → iY ≫ projectiveBase l = u →
    (∀ z : Z, Order.coheight z = 1 → Order.coheight (r z) = 1) →
    (∀ y : Y, Order.coheight y = 1 → IsIntegrallyClosed (Y.presheaf.stalk y)) →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
    letI := ordinaryTopology s
    letI := ordinaryTopology t
    letI : Algebra ℂ X.functionField := modelScalars s
    letI : Algebra ℂ Z.functionField := modelScalars t
    ∀ (O : Y.Opens) [Nonempty O] [IsIso (p ∣_ O)] [IsIso (r ∣_ O)]
      {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [T2Space V] [SigmaCompactSpace V],
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (a : V → OverPoint s) (b : V → OverPoint t)
      (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
      (h : SmoothRiemannianMetric 𝓘(ℝ, F) V) (R : V → ℝ) (μ : Measure V)
      {κ ι : Type*}
      (A : PresentedVolume iX a E (adaptedVolume h R) κ (fun _ => rfl))
      (_ : PresentedVolume iZ b E μ ι (fun _ => rfl)),
    (∀ v, (a v).val ≫ p = (b v).val ≫ r) → (∀ v, p ((a v).val pt) ∈ O) →
    RelativelyAmpleNegative p (fun x => A.D x) →
    Continuous R → (∀ v, 0 < R v) →
    ∀ q : V → ℝ, Continuous q → (∀ i, 0 < q i) → μ = adaptedVolume h q →
      ∃ K : ℝ, ∀ i, K ≤ Real.log (R i / q i)

end MMPCheck.Projective
end
