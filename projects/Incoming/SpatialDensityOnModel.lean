/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCoverGram
import SpatialAxisMoment
import SpatialMappedMoment
import SpatialPositiveOpen

/-! # Higher integrability on the original regular labels -/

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


omit [FiniteDimensional ℂ F] [T2Space B]
  [TopologicalSpace S] [T2Space S] [CompactSpace S] [BorelSpace S] in
/-- Take both powers on the same resolution and push the resulting
ratio through the original inclusion. The comparison parameter T
is one proper time, independent of the implicit grid. -/
theorem spatial_density_on_model.{w} (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₁ : ℕ) (i : X ⟶ Proj (gradeℂ b₁)) [IsClosedImmersion i]
    (pt : G → (Sℂ ⟶ M))
    {ι : Type*} [Fintype ι] (Ω : Op) [SigmaCompactSpace Ω] (h : Met)
    (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ) (q : Sc) (W : Ω → ℝ) (d : ℕ)
    (k : SmoothRiemannianMetric IF B) (f : G → B) (l : Ω → S) (b T : ℝ) :
    SpatialDensityOnModel.{_,_,_,_,_,w,_} p base b₁ i pt Ω h P Y D a q W d k f l b T := by
  unfold SpatialDensityOnModel
  intro m ε hi hr hs kh path ht hd axes ha dense pos eq hf inj low emb
  obtain ⟨cl,gram⟩ := spatial_cover_gram p base b₁ i pt Ω h P Y b T hi hr hs kh path ht
  have hp := spatial_positive_open Ω (P + T • Y) k f hf inj low
  obtain ⟨mw,pw,higher⟩ := spatial_axis_moment Ω h D a q W d hd axes ha pos eq
  exact spatial_mapped_moment Ω h (P + T • Y) W l emb dense kh cl hp gram mw pw higher

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] in
private theorem same_metric (Ω : Op) (g k : SmoothRiemannianMetric I Ω)
    (eq : ∀ x v, g.inner x v v = k.inner x v v) : g = k := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have h := eq x (v + w)
  simp only [map_add, _root_.add_apply, g.symm x w v, k.symm x w v,eq] at h
  linarith

omit [T2Space S] [CompactSpace S] [BorelSpace S] [CompactSpace G] in
/-- The top power in the continuity criterion and the one supplied
by the moment theorem agree even if constructed separately. -/
theorem spatial_class_transfer (Ω : Op) [SigmaCompactSpace Ω] (C : RegularMassChart Ω S n)
    (σ μ : Measure Ω) (R : Form E G 2) : SpatialClassTransfer Ω C σ μ R := by
  rintro ⟨g,hg,high⟩ ⟨J₀,A,m,k,hk,reg,localExt,cont⟩
  have eq : g = k := same_metric Ω g k fun x v => (hg x v v).trans (hk x v).symm
  subst k
  exact ⟨J₀,A,m,_,reg,localExt,cont,high⟩


end MMPCheck.Projective
end
