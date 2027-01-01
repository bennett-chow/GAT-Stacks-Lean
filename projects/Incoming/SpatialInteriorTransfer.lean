/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSliceInputs
import SpatialSmoothingExtension
import SpatialRecenter

/-! # Bounded local extension in the regular spatial input -/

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

omit [T2Space G] [CompactSpace G] [T2Space S] [CompactSpace S] [BorelSpace S] in
/-- Keep the original admissible class and the two given measures. -/
theorem spatial_interior_transfer (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) (σ μ : Measure Ω) :
    SpatialInteriorTransfer Ω C A e σ μ := by
  rintro chart di ⟨J₀,P,m,θ,reg,ext,cont,high⟩
  obtain ⟨B,same,geo,localExt⟩ := spatial_bounded_cover P di
    (spatial_recenter Ω C A e chart).1 reg ext
  exact ⟨J₀,B,m,θ,geo,localExt,by rw [same]; exact cont,high⟩

omit [FiniteDimensional ℂ E] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
  [T2Space S] [CompactSpace S] [BorelSpace S] in
/-- The disk cover places each regular point in an open core. -/
theorem spatial_model_open (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (σ : Measure Ω) : SpatialModelOpen Ω C L σ := by
  intro V _ _ _ P m model
  have op : IsOpen (range C.inclusion) := by
    obtain ⟨core,K,O,cover,_,patch⟩ := model.patches
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact mem_of_superset ((patch i).open_core.mem_nhds hi)
      ((patch i).core_sub.trans (subset_closure.trans (patch i).regular))
  exact ⟨⟨⟨model.inducing,model.inducing.injective⟩,op⟩,model.dense⟩


end MMPCheck.Projective
end
