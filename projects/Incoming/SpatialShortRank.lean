/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMarkedInputs

/-! # Tangent ranks in the shortened coordinates -/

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

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
local notation "IU" => 𝓘(ℝ, U)

omit [FiniteDimensional ℂ E] in
private theorem drop_denominator {a : ℕ} (l : Fin (a + 1)) (R : E → Fin (a + 1) → ℂ)
    (z : E) (hr : ContDiffAt ℂ ∞ R z) (one : ∀ᶠ t in 𝓝 z, R t l = 1)
    (inj : Function.Injective (fderiv ℂ R z)) :
    let Z := fun x (j : {j // j ≠ l}) => R x j.val
    ContDiffAt ℂ ∞ Z z ∧ Function.Injective (fderiv ℂ Z z) := by
  intro Z
  have hz : ContDiffAt ℂ ∞ Z z :=
    contDiffAt_pi.mpr fun j => (contDiffAt_pi.mp hr) j.val
  refine ⟨hz,fun u v eq => inj ?_⟩
  funext i
  have h (w : E) : fderiv ℂ R z w i = fderiv ℂ (fun x => R x i) z w :=
    (DFunLike.congr_fun (fderiv_apply (hr.differentiableAt (by simp)) i) w).symm
  rw [h,h]
  by_cases e : i = l
  · subst i
    have he : (fun x => R x l) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := one
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  let j : {j // j ≠ l} := ⟨i,e⟩
  have g (w : E) : fderiv ℂ (fun x => R x i) z w = fderiv ℂ Z z w j :=
    DFunLike.congr_fun (fderiv_apply (hz.differentiableAt (by simp)) j) w
  rw [g,g,eq]

omit [T2Space G] [CompactSpace G] [T2Space B] [FiniteDimensional ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ U] [IsManifold 𝓘(ℂ, F) ∞ B] in
private theorem chart_injective (f : G → B) (hf : ContMDiff I IF ∞ f)
    (y : G) (b : U → B) (hb : ContMDiff IU IF ∞ b)
    (inj : ∀ z, Function.Injective (mfderiv IU IF b z)) (Z : E → U) :
    let c := chartAt E y
    ContDiffAt ℂ ∞ Z (c y) → Function.Injective (fderiv ℂ Z (c y)) →
    (b ∘ Z =ᶠ[𝓝 (c y)] f ∘ c.symm) → Function.Injective (mfderiv I IF f y) := by
  intro c hol rank eq
  have hc : c.MDifferentiable I I := mdifferentiable_chart y
  have start : y ∈ c.source := mem_chart_source E y
  have hx := c.map_source start
  have d := hol.differentiableAt (by simp)
  have marked : Function.Injective (mfderiv I IF (b ∘ Z) (c y)) := by
    rw [mfderiv_comp _ (hb.mdifferentiable (by simp) _) (d.restrictScalars ℝ).mdifferentiableAt,
      mfderiv_eq_fderiv,d.fderiv_restrictScalars ℝ]
    exact (inj _).comp rank
  rw [eq.mfderiv_eq («I» := I) (I' := IF),
    mfderiv_comp _ (hf.mdifferentiable (by simp) _) (hc.mdifferentiableAt_symm hx)] at marked
  have h : Function.Injective (mfderiv I IF f (c.symm (c y))) := by
    intro u v he
    obtain ⟨a,rfl⟩ := hc.symm.mfderiv_surjective hx u
    obtain ⟨d',rfl⟩ := hc.symm.mfderiv_surjective hx v
    have had : a = d' := marked (congrArg (tangentSpaceCast IF _ _) he)
    rw [had]
  rwa [c.left_inv start] at h


end MMPCheck.Projective
end
