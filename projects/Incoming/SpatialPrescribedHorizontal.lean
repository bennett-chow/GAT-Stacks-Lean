/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPrescribedClasses
import SpatialGivenTests
import SpatialGeometricHorizontal

/-! # Horizontal control using the given covers and disk means -/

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

/-- Derive the intermediate pole and register the original family
of disk tests. At the initial clock interpolation gives the precise
background needed for the mean bound. -/
theorem spatial_prescribed_horizontal.{w} [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T : ℝ) (v₀ : S → ℝ) :
    SpatialPrescribedHorizontal.{_,_,_,_,_,_,w}
      p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T
      v₀ := by
  unfold SpatialPrescribedHorizontal
  intro m ε μ K f₀ top stop cv₀ family center₀ semi₀ closed semi hj hi baseM baseX norm dim res
    hr hin him hd kh pos axes ha dense hp hw hW slope hf inj mk volume agree slices solve
    cont seeds ν prob inv data kk K₀ a₀ hk curv h₀ V _ _ _ P₀ m₀ φ w Q model init lim times
    bound conc high pole strict means path law start
  have : IsProper (baseℂ b₁) := (native_disc_marking_pointgrading b₁).2.2.2.2.1
  have : IsProper base := by rw [← baseX]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace base
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian base
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hn : Nonempty Ω := dense.nonempty.to_subtype
  obtain ⟨sec, mid, classes, ambient⟩ := spatial_prescribed_classes p base b₀ b₁ j i pt Ω h P Y b
    baseM baseX hin hr him kh (top.trans stop) hn closed semi family
  obtain ⟨clT,semT⟩ := classes T ⟨top.le,stop⟩
  obtain ⟨disks,interp⟩ := spatial_given_tests C H seeds ν L T cont prob inv semT.2 top data
  refine spatial_geometric_horizontal p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ
    b T v₀ top stop cv₀ mid center₀ semi₀ classes hj hi baseM baseX norm dim res hr sec hd kh
    pos axes ha dense hp hw hW slope hf inj mk volume agree ?_ solve
    (fun t _ => ⟨_, clT, disks t⟩) kk K₀ a₀ hk curv h₀ V P₀ m₀ φ w Q model init lim times bound
    conc high pole strict ⟨fun j => (L 0 j).background, fun s _ => interp s, ?_⟩ path law start
  · intro t ht
    obtain ⟨hc,cl,hm,rest⟩ := slices t ht
    exact ⟨hc,cl,hm,ambient t ht,rest⟩
  have zero := interp 0
  simp only [zero_div, sub_zero, one_mul, zero_mul, add_zero] at zero
  exact zero ▸ means


end MMPCheck.Projective
end
