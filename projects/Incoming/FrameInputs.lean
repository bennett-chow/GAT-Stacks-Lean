/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AnalyticSlope
import AnalyticImmersion
import MetricWeights
import PresentedInputs

/-! # Original Hermitian data on a regular parametrization -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open MeasureTheory ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]

/-- One canonical divisor and a norm on its given multiple. Orders are
tested only at primes. Smoothness is the ambient germ test for the
squared norms of the prescribed generators. -/
structure OriginalFrames [Algebra ℂ X.functionField]
    {n : ℕ} (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (κ : Type*)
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
  norm : ∀ y : OverPoint s, CartierNorm (fun x => (ℓ : ℤ) * D x) y.val
  smooth : ∀ j (y : OverPoint s), y.val pt ∈ U j →
    AmbientSmoothGerm (fun t => (f t).rep) y (fun t => cartierNormValue (norm t) (d j))
  C : ℝ
  scale : 0 < C

/-- Construct the volume on this very atlas, and recover the presentation
and curvature using this same divisor, cover, norm and normalization. -/
def CartierRealization : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] (s : X ⟶ Sℂ)
    (_ : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {n : ℕ} (i : X ⟶ Proj (grading n)) [IsClosedImmersion i], i ≫ projectiveBase n = s →
    letI := ordinaryTopology s
    letI : Algebra ℂ X.functionField := modelScalars s
    ∀ (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ)), Topology.IsClosedEmbedding f →
    (∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val pt)).asHomogeneousIdeal ↔ MvPolynomial.eval (f y).rep P = 0)) →
    ∀ {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [T2Space V] [SigmaCompactSpace V],
    Order.krullDim X = ↑(Module.finrank ℂ F) →
    ∀ a : V → OverPoint s, AnalyticGerms F (fun y => (f y).rep) a →
    (∀ v, IsRegularLocalRing (X.presheaf.stalk ((a v).val pt))) →
    ∀ (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) {κ : Type*}
      (L : OriginalFrames f F κ (fun _ => rfl)),
    letI : MeasurableSpace V := borel V
    let H := metricWeights s (fun x => (L.ℓ : ℤ) * L.D x) L.d L.norm
    let r := fun v => (a v).val
    let volume := HermitianVolume r L.B E L.ℓ L.U L.d H L.C
    WeightTransitions (Subtype.val : OverPoint s → _) L.U L.d H ∧
    (∃! μ : Measure V, volume μ) ∧
    ∀ μ : Measure V, volume μ →
    (∃ P : PresentedVolume i a E μ κ (fun _ => rfl), P.D = L.D ∧ P.B = L.B ∧
      P.ℓ = L.ℓ ∧ P.U = L.U ∧ P.d = L.d ∧ P.H = H ∧ HEq P.norm L.norm ∧ P.C = L.C) ∧
    ∀ χ : Form F V 2, FrameSlope r L.U H L.ℓ χ ↔ DensitySlope μ E χ

end MMPCheck.Projective
end
