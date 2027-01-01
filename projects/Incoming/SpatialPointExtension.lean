/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSliceInputs
import SpatialDiskExtensions
import CompactJet

/-! # Extend a smooth germ on the regular open -/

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

open private restrict_ddc from CompactJet

/-- The extension is used only in a neighborhood where both the
scalar and its Levi form agree with the prescribed function. -/
theorem spatial_point_extension (Ω : TopologicalSpace.Opens G) (u : C^∞⟮I, Ω; ℝ⟯) :
    SpatialPointExtension Ω u := by
  intro x
  let a := Function.extend (Subtype.val : Ω → G) u (0 : G → ℝ)
  have eq : (fun y : Ω => a y.val) = u :=
    funext fun y => Subtype.val_injective.extend_apply _ _ y
  have sm : ContMDiffOn I 𝓘(ℝ) ∞ a Ω := by
    intro y hy
    have d : ContMDiffAt I 𝓘(ℝ) ∞ (fun z : Ω => a z.val) ⟨y,hy⟩ := by
      rw [eq]
      exact u.contMDiff _
    exact (contMDiffAt_subtype_iff.mp d).contMDiffWithinAt
  obtain ⟨w,hw⟩ := spatial_cut_primitive (E := E) {x.val} Ω a isCompact_singleton Ω.isOpen
    (singleton_subset_iff.mpr x.property) sm
  have agree : (w ∘ (Subtype.val : Ω → G)) =ᶠ[𝓝 x] (u : Ω → ℝ) := by
    rw [← eq]
    exact (hw _ (mem_singleton _)).comp_tendsto continuous_subtype_val.continuousAt
  refine ⟨w,?_⟩
  filter_upwards [agree.eventually_nhds] with y hy
  refine ⟨hy.self_of_nhds,?_⟩
  intro v
  have sw : ContMDiff I 𝓘(ℝ) ∞ (w ∘ (Subtype.val : Ω → G)) :=
    w.contMDiff.comp contMDiff_subtype_val
  have h := restrict_ddc Ω w sw y v (J y v)
  erw [manifoldDdc_eq_localDdc _ w.contMDiff,manifoldDdc_eq_localDdc _ sw] at h
  erw [manifoldDdc_eq_localDdc _ u.contMDiff]
  have done := h.trans (localDdc_congr (E := E) hy v (J y v))
  rw [HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω y v] at done ⊢
  exact done


end MMPCheck.Projective
end
