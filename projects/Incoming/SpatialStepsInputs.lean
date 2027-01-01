/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolutionSmoothing
import AxisSmoothing
import CentralHorizontalInputs

/-! # Spatial smoothing for the regular outputs of the implicit scheme -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

/-- The spatial problem on a single resolution. The scalar interior
estimates can use the uniform bound established here, on the same
potentials as the metric argument. There is no assumption on the
existence of a uniform bound across different steps. -/
def SpatialSteps [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (T : ℝ) (z₀ : Ω → ℝ) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  let μ := adaptedVolume (h.restrictOpen Ω) W
  let R := fun s : ℝ => P + s • Y
  let f₀ := f ∘ (Subtype.val : Ω → G)
  IsClosedImmersion j → IsClosedImmersion i → j ≫ baseℂ b₀ = p ≫ base → i ≫ baseℂ b₁ = base →
  (∀ x, IsIntegrallyClosed (X.presheaf.stalk x)) →
  Order.krullDim X = ↑(d + 2 : ℕ) → ResolutionCoordinates p z (d + 2) →
  (∀ y, pt y ≫ p ≫ base = 𝟙 _) → nativeDiscPointSections E m ε →
  n = d + 2 → CanonicalKahlerPotential.IsKahler h →
  (∀ y i, 0 < D i y ↔ ¬ z i ⤳ m y) → nativeDiscPointAxes E (fun y i => D i y) →
  (∀ i, -1 < a i) → Dense (Ω : Set G) → (∀ x : Ω, ∀ i, 0 < D i x.val) →
  (∀ x : Ω, W x = Real.exp (q x.val) * ∏ i, (D i x.val) ^ a i) →
  ∀ hW : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (W x)),
  (∀ x v w, ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hW) x ![v, w] =
    ricciFormAt (h.restrictOpen Ω) x v w) →
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f → (∀ x, Function.Injective (mfderiv I IF f₀ x)) →
  (∀ t ∈ Icc 0 T, ∀ x : Ω, ∀ v : E, R t x.val ![v, J x.val v] =
    (A + t • χ) x ![v, J x v]) →
  (∀ t ∈ Ioc 0 T, CenteredChart (C.atTime H t) (A + t • χ) e ∧
    nativeDiscPointAmbient (gradeℂ b₁) (p ≫ i) MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
      m ε (R t) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x v, c * SchwarzPotential.pullbackValue k f x v ≤ R t x ![v, J x v]) →
  (∀ s t : ℝ, s < t → t ∈ Ioc 0 T → ∀ w : Ω → ℝ,
    (s = 0 ∧ w = z₀ ∨ 0 < s ∧ w ∈ (C.atTime H s).regularOutputs (L s)) →
    let l := (2 * (t - s))⁻¹
    ∃ (v : S → ℝ) (V : ℕ → S → ℝ) (δ : ℕ → ℝ)
      (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc),
      Continuous v ∧ w = v ∘ C.inclusion ∧
      (∀ j, δ j ∈ Ioo (0 : ℝ) 1) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ j x, |r j x| ≤ B) ∧
      (∀ j, CanonicalKahlerPotential.IsKahler (g j)) ∧
      (∀ j, canonicalFundamentalForm (g j) =
        (R t + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) ∧
      (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity
        (fun x => ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) l q (u j) (r j) x)))) ∧
      (∀ j x v, -(δ j * SchwarzPotential.pullbackValue k f x v) ≤
        R s x ![v, J x v] + δ j * canonicalFundamentalForm h x ![v, J x v] +
          localDdc (r j) x v (J x v)) ∧
      (∀ j, ∀ x : Ω, u j x.val = V j (C.inclusion x)) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ j x, |u j x| ≤ B) →
        InteriorSequence (C.atTime H t) (L t) σ μ (t - s) v V)) →
  StepSmoothings Ω C H e k f L σ μ T z₀


end MMPCheck.Projective
end
