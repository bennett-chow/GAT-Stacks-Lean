/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialBackgroundVolume
import JacobianPositive

/-! # Transport the two powers to the actual regular labels -/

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

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] [BorelSpace S] in
/-- Take a small negative moment of the background Jacobian only
after proving its positivity on the dense open. The final quotient
is evaluated there before taking the pushforward. -/
theorem spatial_mapped_moment (Ω : Op) [SigmaCompactSpace Ω] (h : Met)
    (R : Form E G 2) (W : Ω → ℝ) (l : Ω → S) :
    SpatialMappedMoment Ω h R W l := by
  rintro emb dense kh cl pos gram mw pw ⟨p,hp,ip⟩
  obtain ⟨g,metric,volg⟩ := spatial_background_volume Ω h R kh cl pos
  have pj (x : Ω) := jacobian_positive h kh cl (pos x)
  obtain ⟨b,hb,hint⟩ := ambient_moment h gram dense (fun x hx => pj ⟨x,hx⟩)
  have aj := integrable_on_open_metric Ω h hint
  let d := ((Module.finrank ℂ E).factorial : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let f := fun x => d * W x
  let J₀ := fun x : Ω => ambientJacobian h R x.val
  have mf : Measurable f := measurable_const.mul mw
  have pf (x) : 0 < f x := mul_pos hd (pw x)
  have af : Integrable (fun x => f x ^ p) (riemannianVolumeMeasure I Ω (h.restrictOpen Ω)) := by
    refine (ip.const_mul (d ^ p)).congr (ae_of_all _ fun x => ?_)
    exact (Real.mul_rpow hd.le (pw x).le).symm
  have mj : Measurable J₀ := (gram.1.comp continuous_subtype_val).measurable
  obtain ⟨s,ms,eq⟩ := emb.exists_measurable_extend (mf.div mj) (fun _ => ⟨0⟩)
  let r := fun y => max (s y) 0
  have mr : Measurable r := ms.max measurable_const
  have pull : ∀ᵐ x ∂(riemannianVolumeMeasure I Ω (h.restrictOpen Ω)), r (l x) = f x / J₀ x := by
    refine ae_of_all _ fun x => ?_
    change max ((s ∘ l) x) 0 = _
    rw [eq, Pi.div_apply, max_eq_left (div_pos (pf x) (pj x)).le]
  refine ⟨g,metric,?_⟩
  rw [volg]
  exact HasHigherDensity.of_resolution emb.measurable mf mj mr (fun _ => le_max_right _ _)
    hp hb (ae_of_all _ pf) (ae_of_all _ pj) af aj rfl rfl pull


end MMPCheck.Projective
end
