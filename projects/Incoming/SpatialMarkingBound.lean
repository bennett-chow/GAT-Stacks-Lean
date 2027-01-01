/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMarkedOrigin
import SpatialRestartHorizontal
import SpatialRegularDistance

/-! # Uniform ambient distance comparison for the given restart -/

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

variable {Z : Scheme.{0}} {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℂ, E) ∞ N]

/-- Use the actual contraction and marking to obtain a uniform
regular-distance estimate. The only change to the given solution
during the proof is at zero, outside its defining time interval. -/
theorem spatial_marking_bound.{w} [ConnectedSpace G] [ConnectedSpace N] [CompactSpace B]
    [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (p₀ : M ⟶ Z) (s₀ : Z ⟶ Sℂ) (d₀ : ℕ) (i₀ : Z ⟶ Proj (gradeℂ d₀))
    (l : G → Projectivization ℂ (Fin (d₀ + 1) → ℂ))
    (ι₀ : Projectivization ℂ (Fin (d₀ + 1) → ℂ) → B) (k : SmoothRiemannianMetric IF B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (label : Ω → N) (f : N → B) (g : ℝ → SmoothRiemannianMetric I N)
    (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T β : ℝ) (v₀ : S → ℝ) :
    SpatialMarkingBound.{_,_,_,_,_,_,_,w,_} p base b₀ b₁ j i pt z d h P Y D a q
      p₀ s₀ d₀ i₀ l ι₀ k Ω label f g W C H e A χ L σ b T β v₀ := by
  unfold SpatialMarkingBound
  intro m ε μ K f₀ top twice endTime cv₀ hi₀ base₀ same path line affine family center₀ symm₀
    hj hi baseM baseX norm dim res hr hin him hd kh pos axes ha dense hp hw hW slope
    hlabel ran hf compat mk volume agree slices seeds ν prob inv data kk V _ _ _
    P₀ m₀ φ Q model sol strict H₀ g₀ m₁ τ r c C₀ term trace iso
  have hr₀ (y : G) : pt y ≫ p₀ ≫ s₀ = 𝟙 _ := by rw [same,hr]
  obtain ⟨cl,semi,smooth,inj,a₀,h₀,target⟩ := spatial_marked_origin p₀ s₀ b₀ d₀ j i₀ pt Ω
    P l ι₀ k (baseM.trans same.symm) base₀ hr₀ hin him path line affine
  have origin : SpatialOrigin.{_,_,w} (p ≫ base) pt Ω P :=
    ⟨Z,p₀,s₀,d₀,i₀,hi₀,base₀,same,path⟩
  obtain ⟨K₀,curv⟩ := exists_targetCurvatureBound k
  have bound := spatial_restart_horizontal p base b₀ b₁ j i pt z d h P Y D a q k (ι₀ ∘ l)
    Ω W C H e A χ L σ b T β v₀ top twice endTime cv₀ origin family center₀ symm₀ cl semi
    hj hi baseM baseX norm dim res hr hin him hd kh pos axes ha dense hp hw hW slope
    smooth inj mk volume agree slices seeds ν prob inv data kk K₀ a₀ curv.1 curv h₀ target
    V P₀ m₀ φ Q model sol strict H₀ g₀ m₁ τ r c C₀ term trace
  exact spatial_regular_distance label Q g k f₀ f hlabel ran hf compat inj iso bound.2


end MMPCheck.Projective
end
