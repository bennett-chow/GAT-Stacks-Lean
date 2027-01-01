/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import FrameInputs
import CurveRatio
import CanonicalRatio

/-! # The physical frame law on the original complex fiber

Test a coordinate tensor by the differential of every evaluated tuple of
local sections. Different tensor factors may use different open sets.
Neither a Jacobian inverse nor a measure is needed to state this test.
-/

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

/-- A tuple of evaluated sections. No rank condition is imposed. -/
structure SectionTuple (r : V → (Sℂ ⟶ X)) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] (v : V) where
  patch : X.Opens
  mem : r v pt ∈ patch
  sections : Fin (Module.finrank ℂ F) → Γ(X, patch)
  ψ : V → Fin (Module.finrank ℂ F) → ℂ
  germ : ∀ᶠ y in 𝓝 v, ∃ hy : r y pt ∈ patch, ∀ i,
    ψ y i = nativeDiscPointEvaluation (r y) (X.presheaf.germ patch (r y pt) hy (sections i))

variable {r : V → (Sℂ ⟶ X)} {v : V}

/-- The determinant of the actual tuple in the preferred analytic chart. -/
def SectionTuple.jac (c : SectionTuple r F v) (E : Module.Basis Iₙ ℂ F) : ℂ :=
  ((Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E

/-- The rational coefficient of the same wedge. -/
def SectionTuple.coeff [Algebra ℂ X.functionField] (c : SectionTuple r F v)
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)) :
    X.functionField :=
  Q.det fun i => KaehlerDifferential.D ℂ X.functionField
    (algebraMap (X.presheaf.stalk (r v pt)) X.functionField
      (X.presheaf.germ c.patch _ c.mem (c.sections i)))

/-- An element in the same base change as CartierNorm. -/
abbrev PointFiber (w : X → ℤ) (y : Sℂ ⟶ X) :=
  letI : Algebra (X.presheaf.stalk (y pt)) ℂ := (nativeDiscPointEvaluation y).toAlgebra
  ℂ ⊗[X.presheaf.stalk (y pt)] (cartierStalk w (y pt))

/-- Identify the unit coefficient vector by all products of differential wedges. -/
def UnitCoordinate [Algebra ℂ X.functionField] (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (w : X → ℤ) (v : V) (ξ : PointFiber w (r v)) : Prop :=
  let A := X.presheaf.stalk (r v pt)
  letI : Algebra A ℂ := (nativeDiscPointEvaluation (r v)).toAlgebra
  ξ ≠ 0 ∧ ∀ t : Fin ℓ → SectionTuple r F v, ∃ m : cartierStalk w (r v pt),
    m.val = ∏ i, (t i).coeff Q ∧ (1 : ℂ) ⊗ₜ[A] m = (∏ i, (t i).jac E) • ξ

/-- The fixed-chart density with respect to the Haar measure of the same
basis. Any nonzero frame coefficient at the center is allowed. -/
def FrameLaw [Algebra ℂ X.functionField] (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) {w : X → ℤ} (N : ∀ v, CartierNorm w (r v))
    (C : ℝ) (ν : Measure V) : Prop :=
  ∀ (v : V) (ξ : PointFiber w (r v)), UnitCoordinate r Q E ℓ w v ξ →
    letI : Algebra (X.presheaf.stalk (r v pt)) ℂ := (nativeDiscPointEvaluation (r v)).toAlgebra
    ∃ P : F → ℝ, ContDiffAt ℝ ∞ P (chartAt F v v) ∧ HasVolumeGerm ν E v (Real.exp ∘ P) ∧
      ∀ σ : ℂ, σ ≠ 0 →
        Real.exp (P (chartAt F v v)) = C * (‖σ‖ ^ 2 / (N v).val (σ • ξ)) ^ (1 / (ℓ : ℝ))

/-- The vector exists uniquely independently of the input measure. For
any measure obeying the scalar law at one actual clock, the ordinary
coordinate frame convention is equivalent to the library volume. -/
def PhysicalVolume : Prop :=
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
    ∀ (ν : Measure V) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
      (φ : ℝ → V → ℝ) {T τ : ℝ}, τ ∈ Ioo 0 T →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞
        (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      kahlerVolume (g τ) = ν.withDensity
        (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => φ t v) τ / 2))) →
      (FrameLaw r L.B E L.ℓ N L.C ν ↔ volume ν)

end MMPCheck.LocalFrame
end
