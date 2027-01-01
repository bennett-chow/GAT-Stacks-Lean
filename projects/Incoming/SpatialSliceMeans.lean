/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPointMargin
import SpatialPointExtension

/-! # Local disk inequalities for the actual physical potential -/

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

omit [CompactSpace S] in
/-- Use one smooth extension of the germ and one lower margin
throughout a neighborhood. Restrict every disk to this neighborhood
before replacing its center value or its measure integral. -/
theorem spatial_slice_means (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (h : SmoothRiemannianMetric I G) (g : SmoothRiemannianMetric I Ω)
    (P R : Form E G 2) (A : Form E Ω 2) (u : C^∞⟮I, Ω; ℝ⟯) (V : S → ℝ)
    (L : Λ → Real.LeviMean S) : SpatialSliceMeans Ω C h g P R A u V L := by
  rintro emb kh cl tests agree kg form rep _ ⟨x,rfl⟩
  obtain ⟨Z,hZ,localTest⟩ := tests x
  obtain ⟨c,hc,low⟩ := spatial_point_margin Ω h g R kh cl x
  obtain ⟨w,ext⟩ := spatial_point_extension Ω u x
  let B := Function.extend C.inclusion (fun y : Ω => w y.val) (0 : S → ℝ)
  have same (y : Ω) : B (C.inclusion y) = w y.val :=
    emb.injective.extend_apply _ _ y
  obtain ⟨U,hU,hopen,mem⟩ := mem_nhds_iff.mp
    (inter_mem hZ (inter_mem (show _ ∈ 𝓝 x from low) (show _ ∈ 𝓝 x from ext)))
  have near : C.inclusion '' U ∈ 𝓝 (C.inclusion x) :=
    emb.isOpenMap.image_mem_nhds (hopen.mem_nhds mem)
  have eq : B =ᶠ[𝓝 (C.inclusion x)] V := by
    filter_upwards [near] with a ha
    obtain ⟨y,hy,rfl⟩ := ha
    exact (same y).trans ((hU hy).2.2.1.trans (congrFun rep y))
  have bid : Real.HasMeanBoundAt L c (C.inclusion x) B := by
    have smooth : Continuous (B ∘ C.inclusion) := by
      rw [show B ∘ C.inclusion = fun y : Ω => w y.val from funext same]
      exact w.contMDiff.continuous.comp continuous_subtype_val
    refine ⟨C.inclusion '' U,near,emb.isInducing.continuousOn_image_iff.mpr
      smooth.continuousOn,?_⟩
    intro i sub
    have lift := localTest i (sub.trans (image_mono fun _ hy => (hU hy).1))
    refine (spatial_disk_mean Ω C P R (L i) B w c emb.isInducing lift
      (sub.trans (image_subset_range _ _)) same hc.le ?_).2
    intro y hy v
    obtain ⟨z,hz,he⟩ := sub hy
    have hu := hU (show y ∈ U from emb.injective he ▸ hz)
    have hp := hu.2.1 v
    have ht := congrArg (fun D : Form E Ω 2 => D y ![v,J y v]) form
    erw [canonicalFundamentalForm_apply _ kg,kg,form_add_apply] at ht
    rw [agree y v,hu.2.2.2 v]
    exact hp.trans ht.le
  have result := bid.congr eq
  obtain ⟨D,hd,cv,check⟩ := result
  exact ⟨⟨c,hc,bid.congr eq⟩,D,hd,cv,fun i hi => (check i hi).mono hc.le⟩


end MMPCheck.Projective
end
