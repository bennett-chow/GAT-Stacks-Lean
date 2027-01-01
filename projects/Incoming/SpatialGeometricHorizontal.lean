/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialHorizontal
import SpatialOriginalGain
import SpatialAnalytic
import SpatialPoleFamily
import SpatialRecenter

/-! # The horizontal estimate from one strict pole and lifted disk tests -/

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

/-- Smoothness on the regular patch follows from the compact equations.
One strict pole is enough, with a clock-dependent scale. -/
theorem spatial_geometric_horizontal [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T : ℝ) (v₀ : S → ℝ) :
    SpatialGeometricHorizontal p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T
      v₀ := by
  unfold SpatialGeometricHorizontal
  intro m ε μ K f₀ top stop cv₀ mid center₀ semi₀ classes hj hi baseM baseX norm dim res
    hr sec hd kh pos axes ha dense hp hw hW slope hf inj mk volume agree slices solve
    tests kk K₀ a₀ hk curv h₀ V _ _ _ P₀ m₀ φ w Q model init lim times bound conc
    high pole strict means path law start
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hd]; omega)
  have all := spatial_pole_family Ω h P Y b (fun t ht => (classes t ht).2) mid
  have poles := spatial_from_strict Ω h P Y A χ b all agree
  have recenter := (spatial_recenter Ω C A e center₀).2
  refine spatial_horizontal p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T v₀
    top stop cv₀ poles center₀ semi₀ classes hj hi baseM baseX norm dim res hr sec hd kh pos
    axes ha dense hp hw hW slope hf inj mk volume agree slices solve ?_ kk K₀ a₀ hk curv h₀
    V P₀ m₀ φ w Q model init lim times bound conc recenter high pole strict means path law start
  intro s t hst ht v _ adm
  have hs : s ∈ Ico 0 b := ⟨adm.elim (fun h => h.1.ge) (fun h => h.1.le), hst.trans ht.2⟩
  obtain ⟨R,closed,disks⟩ := tests t ht
  have center := (slices t ht).1
  obtain ⟨cl,semi⟩ := classes t ⟨ht.1.le,ht.2⟩
  refine spatial_analytic Ω (C.atTime H t) (L t) h P Y D a q s t v (A + t • χ) R e dense
    kh axes hp semi (classes s hs).1 (all t ht) hst V σ (P₀ t) (m₀ t) (model t ht) center
    closed disks (spatial_original_gain Ω (C.atTime H t) h P Y D a q s t v (A + t • χ) e
      center hst cl kh ?_ hp)
  intro l y
  obtain ⟨_, _, _, _, _, germs, _⟩ := axes y
  obtain ⟨_, _, positive, equality⟩ := germs.self_of_nhds l
  exact (mul_nonneg positive.le (sq_nonneg _)).trans_eq equality.symm


end MMPCheck.Projective
end
