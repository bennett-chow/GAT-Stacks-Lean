/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialClockInputs
import ScalarSpeed

/-! # Proper time data for the prescribed solution -/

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

omit [CompactSpace G] in
/-- Only a right trace is needed at the initial time. The scalar
equation determines the speed on the open positive interval. -/
theorem spatial_clock_data (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (A χ : Form E Ω 2) (μ : Measure Ω) (φ : ℝ → C^∞⟮I, Ω; ℝ⟯)
    (Q : ℝ → SmoothRiemannianMetric I Ω) (b L : ℝ) : SpatialClockData Ω A χ μ φ Q b L := by
  unfold SpatialClockData
  intro F w hb last sol poles trace cap
  have sub : Ioo 0 b ⊆ Ioo 0 L := Ioo_subset_Ioo_right last.le
  have proper : PositiveSolution b A χ μ φ Q := by
    refine ⟨sol.1.mono (Set.prod_mono sub (Subset.refl _)),?_,
      fun t ht => sol.2.2.1 t (sub ht), fun t ht => sol.2.2.2 t (sub ht)⟩
    exact fun a c ha ac hc => sol.2.1 a c ha ac (hc.trans last)
  have conc := positive_concavity hb proper poles
  have d (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Ω) : HasDerivAt (fun s => F s x) (w t x) t := by
    have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s => F s x) t :=
      (proper.1.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t,x) ∈ Ioo 0 b ×ˢ univ from ⟨ht,mem_univ _⟩))).comp t
          (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (h.contDiffAt.differentiableAt (by simp)).hasDerivAt
  refine ⟨⟨proper.1.continuousOn, scalar_speed_continuous proper.1.continuousOn conc d,d⟩,
    ?_,?_,proper.2.2.2⟩
  · obtain ⟨C,init⟩ := cap
    obtain ⟨δ,hδ,near⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (Metric.tendstoUniformly_iff.mp trace 1 one_pos)
    obtain ⟨M,hM⟩ := sol.2.1 (min δ b) b (lt_min hδ hb) (min_le_right _ _) last
    refine ⟨max (C + 1) M,?_⟩
    intro t ht x
    rcases ht.1.eq_or_lt with h|h
    · subst t
      exact le_trans (by linarith [init x] : |F 0 x| ≤ C + 1) (le_max_left _ _)
    by_cases small : t < δ
    · have ne := near (show t ∈ Ioo 0 δ from ⟨h,small⟩) x
      rw [Real.dist_eq] at ne
      refine le_trans ?_ (le_max_left _ _)
      exact (abs_le.mpr (by constructor <;> linarith [abs_lt.mp ne,abs_le.mp (init x)]))
    exact (hM t ⟨(min_le_left _ _).trans (not_lt.mp small),ht.2.le⟩ x).trans (le_max_right _ _)
  · intro x
    have h := conc x
    rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex,Nat.cast_mul,
      Nat.cast_ofNat] at h
    exact h


end MMPCheck.Projective
end
