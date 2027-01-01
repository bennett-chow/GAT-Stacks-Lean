/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSchwarzInputs
import SpatialCutInputs
import OriginalDiscAffineCoordinatesSources
import OriginalDiscClockAtlasSources
import OriginalDiscPullbackMetricSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrank
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscReverseMargin

/-! # From strict chart tests to the original lower metric inequality -/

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

open DifferentialGeometry.DifferentialForm (pullback)
local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G

/-- Keep the normalization in the actual restricted metric on the
resolution. A time rescaling here only rescales the barrier. -/
def SpatialRestrictedWeight (Ω : Op) (h : Met) (D : Form E G 2) : Prop :=
  CanonicalKahlerPotential.IsKahler h → (∀ y, SemiposAt D y) →
  ∀ (hn : Nonempty Ω) (q l : G → ℝ) (d : ℝ), 0 < d →
    (∀ y, y ∈ Ω ↔ 0 < q y) →
    (∀ r : ℝ, IsCompact {y | 0 < q y ∧ r ≤ l y}) → (∀ x : Ω, l x.val ≤ 0) →
    let R := pullback (Subtype.val : Ω → G) contMDiff_subtype_val D
    (∀ x : Ω, ∃ (c : OpenPartialHomeomorph G E) (z : E),
      let S := c.subtypeRestr hn
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G ∧ z ∈ S.target ∧ S.symm z = x ∧
      ContDiffAt ℝ ∞ (l ∘ c.symm) z ∧
      ∀ w, let u := mfderiv I I S.symm z w
        d * pullbackMetricCoefficients h c.symm z w w ≤
          R (S.symm z) ![u, J (S.symm z) u] + nativeDiscLevi (l ∘ c.symm) z w) →
    SpatialStrictPole Ω h D

/-- Positivity of the projective logarithm in a normalized immersion
patch, including a full neighborhood of the center. -/
def SpatialLogNeighborhood {β : Type*} [Fintype β] (W : E → β → ℂ) (k : β) (x : E)
    (h : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop :=
  IsOpen U → x ∈ U → ContinuousOn h U →
  (∀ z ∈ U, ∀ u, u ≠ 0 → 0 < h z u u) →
  (∀ z ∈ U, ContDiffAt ℂ 2 W z ∧ W z k = 1) → Function.Injective (fderiv ℂ W x) →
  ∃ V : Set E, IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
    ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < nativeDiscLevi (fun t => Real.log (∑ l, ‖W t l‖ ^ 2)) z u

/-- Use the same two projective patches at every regular point.
The background is evaluated using the prescribed restriction. -/
def SpatialAtlasPole (p : M ⟶ X) (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀))
    (i : X ⟶ Proj (gradeℂ b₁)) (m : G → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (Ω : Op) (h : Met) (D : Form E G 2) : Prop :=
  let c := fun y : G => chartAt E y
  let v : Fin (b₁ + 1) → MvPolynomial (Fin (b₁ + 1)) ℂ := MvPolynomial.X
  let hv : ∀ k, v k ∈ gradeℂ b₁ 1 := MvPolynomial.isHomogeneous_X ℂ
  let w : Fin (b₀ + 1) → MvPolynomial (Fin (b₀ + 1)) ℂ := MvPolynomial.X
  let hw : ∀ k, w k ∈ gradeℂ b₀ 1 := MvPolynomial.isHomogeneous_X ℂ
  nativeDiscLocalValues m ε → CanonicalKahlerPotential.IsKahler h → (∀ y, SemiposAt D y) →
  ∀ V : X.Opens, (∀ t ∈ V, ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) →
  (∀ y, y ∈ Ω ↔ p (m y) ∈ V) → ∀ hn : Nonempty Ω,
  ∀ (U : G → Set E) (a : G → Fin (b₁ + 1)) (k : G → Fin (b₀ + 1))
    (P : ∀ y, ({l // l ≠ a y} → ℂ) → ℝ),
    (∀ y, IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y) →
    (∀ y, ∀ z ∈ U y, nativeDiscRegularPatch (gradeℂ b₁) (p ≫ i) v hv (m ∘ (c y).symm)
      (fun t => ε ((c y).symm t)) z (a y)) →
    (∀ y, ∀ z ∈ U y, nativeDiscRegularPatch (gradeℂ b₀) j w hw (m ∘ (c y).symm)
      (fun t => ε ((c y).symm t)) z (k y)) →
    let Z := fun y z (l : {l // l ≠ a y}) => nativeDiscPatchEval (gradeℂ b₁) (p ≫ i)
      (m ∘ (c y).symm) (fun t => ε ((c y).symm t)) (v (a y))
      (Away.isLocalizationElem (hv (a y)) (hv l)) z
    let W := fun y z l => nativeDiscPatchEval (gradeℂ b₀) j (m ∘ (c y).symm)
      (fun t => ε ((c y).symm t)) (w (k y)) (Away.isLocalizationElem (hw (k y)) (hw l)) z
    (∀ y, ∀ z ∈ U y, ContDiffAt ℝ 2 (P y) (Z y z)) →
    (∀ y, ∀ u, u ≠ 0 → 0 < nativeDiscLevi (P y) (Z y (c y y)) u) →
    (∀ y, ∀ z ∈ U y, ∀ u, u ≠ 0 →
      0 < nativeDiscLevi (fun t => Real.log (∑ l, ‖W y t l‖ ^ 2)) z u) →
    let S := fun y => (c y).subtypeRestr hn
    let R := pullback (Subtype.val : Ω → G) contMDiff_subtype_val D
    (∀ y, ∀ z ∈ U y ∩ (S y).target, ∀ w,
      let u := mfderiv I I (S y).symm z w
      nativeDiscLevi (P y ∘ Z y) z w = R ((S y).symm z) ![u, J ((S y).symm z) u]) →
    SpatialStrictPole Ω h D

/-- The normalized projective logarithm is strictly positive on the
actual model charts, using the supplied stalk coordinates. -/
def SpatialModelCharts (b₀ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (m : G → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) : Prop :=
  let c := fun y : G => chartAt E y
  let w : Fin (b₀ + 1) → MvPolynomial (Fin (b₀ + 1)) ℂ := MvPolynomial.X
  let hw : ∀ k, w k ∈ gradeℂ b₀ 1 := MvPolynomial.isHomogeneous_X ℂ
  nativeDiscPointSections E m ε → (∀ y, nativeDiscPointParameters m ε (c y) (c y y)) →
  ∃ (U : G → Set E) (k : G → Fin (b₀ + 1)),
    (∀ y, IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y) ∧
    (∀ y, ∀ z ∈ U y, nativeDiscRegularPatch (gradeℂ b₀) j w hw (m ∘ (c y).symm)
      (fun u => ε ((c y).symm u)) z (k y)) ∧
    let W := fun y z l => nativeDiscPatchEval (gradeℂ b₀) j (m ∘ (c y).symm)
      (fun t => ε ((c y).symm t)) (w (k y)) (Away.isLocalizationElem (hw (k y)) (hw l)) z
    ∀ y, ∀ z ∈ U y, ∀ u, u ≠ 0 →
      0 < nativeDiscLevi (fun t => Real.log (∑ l, ‖W y t l‖ ^ 2)) z u

/-- The model and the prescribed regular subset of the base are
separate inputs. The form is the one from the actual cover. -/
def SpatialProjectivePole (p : M ⟶ X) (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) [IsClosedImmersion j]
    (i : X ⟶ Proj (gradeℂ b₁)) (m : G → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (Ω : Op) (h : Met) (D : Form E G 2) : Prop :=
  let c := fun y : G => chartAt E y
  let v : Fin (b₁ + 1) → MvPolynomial (Fin (b₁ + 1)) ℂ := MvPolynomial.X
  let hv : ∀ k, v k ∈ gradeℂ b₁ 1 := MvPolynomial.isHomogeneous_X ℂ
  nativeDiscPointSections E m ε → (∀ y, nativeDiscPointParameters m ε (c y) (c y y)) →
  CanonicalKahlerPotential.IsKahler h → (∀ y, SemiposAt D y) →
  ∀ (a : G → Fin (b₁ + 1)) (P : ∀ y, ({l // l ≠ a y} → ℂ) → ℝ),
    nativeDiscPointGerms (gradeℂ b₁) (p ≫ i) v hv m ε a P →
    nativeDiscPointModel (fun y t => P y fun l => nativeDiscPatchEval (gradeℂ b₁)
      (p ≫ i) m ε (v (a y)) (Away.isLocalizationElem (hv (a y)) (hv l)) t) D →
    ∀ V : X.Opens, (∀ t ∈ V, ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) →
    (∀ y, y ∈ Ω ↔ p (m y) ∈ V) → Nonempty Ω → SpatialStrictPole Ω h D


end MMPCheck.Projective
end
