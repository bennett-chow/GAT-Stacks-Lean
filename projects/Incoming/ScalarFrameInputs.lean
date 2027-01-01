/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import TensorInputs
import GivenSpeed

/-! # The scalar speed in the given unit frame

The measure and the local frame law are identified first. At every slice
the physical metric then serves as its own reference. -/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open MeasureTheory TensorProduct
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.LocalFrame
open MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The scalar equation compares the physical Kähler volume coefficient
to the density of the coordinate tensor in the given squared norm. -/
def UnitSpeed [Algebra ℂ X.functionField] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ, F) ∞ V] (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) {w : X → ℤ} (N : ∀ v, CartierNorm w (r v))
    (C : ℝ) (g : SmoothRiemannianMetric II V) (u : V → ℝ) : Prop :=
  ∀ (v : V) (ξ : PointFiber w (r v)), UnitCoordinate r Q E ℓ w v ξ →
    u v = 2 * Real.log (kltCoefficient E g v / (C * (1 / (N v).val ξ) ^ (1 / (ℓ : ℝ))))

/-- One measure for the entire family. The reverse implication only
recovers a continuous representative of the speed. -/
def ScalarFrames : Prop :=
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
    let w := fun x => (L.ℓ : ℤ) * L.D x
    let N := fun v => L.norm (a v)
    let H := metricWeights s (fun x => (L.ℓ : ℤ) * L.D x) L.d L.norm
    let r := fun v => (a v).val
    let volume := HermitianVolume r L.B E L.ℓ L.U L.d H L.C
    (∀ v, ∃! ξ, UnitCoordinate r L.B E L.ℓ w v ξ) ∧
    (∃! ν : Measure V, volume ν) ∧
    ∀ ν : Measure V,
      (FrameLaw r L.B E L.ℓ N L.C ν ↔ volume ν) ∧
      (volume ν →
        (∀ χ : DifferentialForm 𝓘(ℝ, F) V 2, FrameSlope r L.U H L.ℓ χ ↔ DensitySlope ν E χ) ∧
        ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, F) V) (u : V → ℝ),
          let measureEq := kahlerVolume g = ν.withDensity
            (fun v => ENNReal.ofReal (Real.exp (u v / 2)))
          (UnitSpeed r L.B E L.ℓ N L.C g u → measureEq) ∧
          (Continuous u → measureEq → UnitSpeed r L.B E L.ℓ N L.C g u))

end MMPCheck.LocalFrame
end
