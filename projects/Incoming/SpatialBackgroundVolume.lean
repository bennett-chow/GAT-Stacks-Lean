/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMomentInputs

/-! # Pullback metric and top power on the single comparison open -/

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

open MeasureTheory.RegularMassChart

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G


open DifferentialGeometry.DifferentialForm (pullback)
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri

omit [CompactSpace G] in
/-- Compare the real Gram matrices in a common basis without
replacing the original open by a second subtype. -/
theorem spatial_background_volume (Ω : Op) [SigmaCompactSpace Ω] (h : Met)
    (R : Form E G 2) : SpatialBackgroundVolume Ω h R := by
  intro kh cl pos
  let R' := pullback (Subtype.val : Ω → G) contMDiff_subtype_val R
  obtain ⟨real,gram⟩ := open_gram Ω R cl.2
  have pp (x : Ω) : PosAt R' x := (gram x).2 (pos x)
  let g := metricOfPositiveReal11Form canonicalRealTangentJ R' canonicalRealTangentJ_sq real pp
  have hg (x : Ω) (v w : TangentSpace I x) : g.inner x v w = R x.val ![v,J x.val w] := by
    have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : Ω → G) := contMDiff_subtype_val
    refine (metricOfPositiveReal11Form_inner _ R' _ real pp x v w).trans ?_
    unfold R'
    erw [pluri_pair,canonicalRealTangentJ_mfderiv (hi.mdifferentiable (by simp) x),
      mfderiv_subtype_val_apply,mfderiv_subtype_val_apply]
  refine ⟨g,hg,?_⟩
  let h' := h.restrictOpen Ω
  let b := Module.finBasis ℝ E
  let η := canonicalFundamentalForm h
  have source (x : Ω) : MixedTrace.metricGram h' x b = twistedGram η x.val := by
    ext i j
    have eq (v w : TangentSpace I x.val) : h.inner x.val v w = η x.val ![v,J x.val w] := by
      unfold η
      erw [canonicalFundamentalForm_apply h kh.1, kh.1]
    exact eq (b i) (b j)
  have target (x : Ω) : MixedTrace.metricGram g x b = twistedGram R x.val := by
    ext i j
    exact hg x (b i) (b j)
  have ratio (x : Ω) : riemannianVolumeDensity h' g x = volumeRatio R η x.val := by
    rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio h' g x b,source,target]
    rfl
  unfold kahlerVolume
  rw [withDensity_const, riemannianVolumeMeasure_eq_withDensity h' g,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  dsimp only [Pi.smul_apply,smul_eq_mul]
  rw [ratio,ambientJacobian,ENNReal.ofReal_mul (Nat.cast_nonneg _)]


end MMPCheck.Projective
end
