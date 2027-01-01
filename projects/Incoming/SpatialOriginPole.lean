/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialClockInputs
import SpatialCoverPole

/-! # The initial pole from the contraction target -/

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

omit [T2Space G] in
/-- Use one presentation of the initial form. There is no
continuity requirement on the positive-time covers at zero. -/
theorem spatial_origin_pole.{w} [IsIntegral M] (s : M ⟶ Sℂ) (b₀ : ℕ)
    (j : M ⟶ Proj (gradeℂ b₀)) [IsClosedImmersion j] (pt : G → (Sℂ ⟶ M))
    (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G) (P : Form E G 2) :
    SpatialOriginPole.{_,_,w} s b₀ j pt Ω h P := by
  unfold SpatialOriginPole
  rintro m ε hj hin hr him kh hn ⟨Z,p,s₀,a,i,hi,eq,base,path⟩
  rw [← base] at hj hr
  have : IsProper (baseℂ a) := (native_disc_marking_pointgrading a).2.2.2.2.1
  have : IsProper s₀ := by rw [← eq]; infer_instance
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace s₀
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian s₀
  have : AlgebraicGeometry.IsNoetherian Z := ⟨⟩
  obtain ⟨⟨V,hV,hΩ⟩,f,lines,hq⟩ := path
  let := ordinaryTopology s₀
  obtain ⟨q,hq,cont,covers⟩ := hq
  obtain ⟨_,A,hA⟩ := covers (1/2) (by constructor <;> norm_num)
  rw [smul_zero,add_zero] at hA
  exact (spatial_cover_pole s₀ p b₀ a j i pt h hj eq hin hr him kh f lines q hq cont A P
    hA).2.2 V Ω hV hΩ hn


end MMPCheck.Projective
end
