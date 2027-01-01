/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import LocalGenerators
import KltFrameDensity
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

/-! # Comparing two adapted volumes from their separate geometric data

Use a chart on the common open of the target. There are no paired density
equations in the inputs. On the incoming side it suffices that sections
over a base neighborhood span the Cartier stalk, with no choice of a
section or prescribed power on the outgoing side.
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

/-- The same rational frame read through an isomorphism of fields. -/
def PulledFrame {K L : Type*} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    (e : K ≃+* L) {n : ℕ} (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K))
    (B : Module.Basis (Fin n) L (KaehlerDifferential ℂ L)) : Prop :=
  ∀ u : Fin n → K, B.det (fun i => KaehlerDifferential.D ℂ L (e (u i))) =
    e (Q.det fun i => KaehlerDifferential.D ℂ K (u i))

/-- Existence of the frame, before either density is chosen. -/
def FramePullback : Prop :=
  ∀ {K L : Type*} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L] (e : K ≃+* L),
    (∀ z : ℂ, e (algebraMap ℂ K z) = algebraMap ℂ L z) →
    ∀ {n : ℕ} (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K)),
      ∃ B : Module.Basis (Fin n) L (KaehlerDifferential ℂ L), PulledFrame e Q B

variable {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    [Algebra ℂ Y.functionField] [Algebra ℂ X.functionField] [Algebra ℂ Z.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- Relative generation in the rational section presentation of the
Cartier sheaf. Both the base open and the positive power may vary. -/
def GeneratesOver (p : X ⟶ Y) (w : X → ℤ) (ℓ : ℕ) (x : X) : Prop :=
  ∃ (U : Y.Opens) (k : ℕ), p x ∈ U ∧ 0 < k ∧
    let v := fun y => -((ℓ * k : ℕ) : ℤ) * w y
    cartierStalk v x ≤ Submodule.span (X.presheaf.stalk x)
      {a : X.functionField | ∀ y : X, p y ∈ U → a ∈ cartierStalk v y}

/-- The individual ratio on a comparison manifold. The squared weights
are continuous on the ordinary point space at the centers, including the
singular ones, and the density is read only on the given labels. -/
structure AdaptedModel {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    (e : Y.functionField ≃+* X.functionField)
    (Q : Module.Basis Iₙ Y.functionField (KaehlerDifferential ℂ Y.functionField))
    (a : V → OverPoint s) (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    (R : V → ℝ) where
  B : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)
  frame : PulledFrame e Q B
  ℓ : ℕ
  pos : 0 < ℓ
  U : X → X.Opens
  mem : ∀ x, x ∈ U x
  d : X → X.functionField
  eqn : ∀ x, LocalEquation (fun y => (ℓ : ℤ) * frameOrder (RingEquiv.refl _) B y) x (d x)
  S : X → (Sℂ ⟶ X) → ℝ
  C : ℝ
  scale : 0 < C
  weight : ∀ x : OverPoint s, 0 < S (x.val pt) x.val
  cont : ∀ x : OverPoint s, ContinuousAt (fun y : OverPoint s => S (x.val pt) y.val) x
  ratio : IsKltRatio (fun i => (a i).val) B E ℓ U d S C h R

/-- Produce all the local inputs of projective_section_bound, including
the common minor, Jacobian, reference coefficient and a single degree. -/
def AdaptedToGenerators : Prop :=
  ∀ {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] [CompactSpace X]
    [Algebra ℂ Y.functionField] [Algebra ℂ X.functionField] [Algebra ℂ Z.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    {s : X ⟶ Sℂ} {t : Z ⟶ Sℂ} [TopologicalSpace (OverPoint s)] [TopologicalSpace (OverPoint t)]
    (p : X ⟶ Y) (r : Z ⟶ Y) (e : Y.functionField ≃+* X.functionField)
    (f : Y.functionField ≃+* Z.functionField)
    (Q : Module.Basis (Fin (Module.finrank ℂ F)) Y.functionField
      (KaehlerDifferential ℂ Y.functionField))
    (a : V → OverPoint s) (b : V → OverPoint t)
    (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (R S : V → ℝ)
    (A : AdaptedModel e Q a E h R) (_ : AdaptedModel f Q b E h S),
    respects_stalks p e → respects_stalks r f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    Continuous (fun x : OverPoint s => x.val pt) →
    Continuous (fun z : OverPoint t => z.val pt) →
    (∀ i, (a i).val ≫ p = (b i).val ≫ r) →
    (∀ i, Function.Surjective (p.stalkMap ((a i).val pt))) →
    (∀ i, Function.Surjective (r.stalkMap ((b i).val pt))) →
    (∀ i, Nonempty (KltChart (fun j => (a j).val ≫ p) E i)) →
    (∀ x : OverPoint s, GeneratesOver p (frameOrder e Q) A.ℓ (x.val pt)) →
    LocalGenerators p r e f Q a b R S

end MMPCheck.Projective
end
