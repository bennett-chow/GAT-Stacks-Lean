/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialGainInputs
import SpatialDiskPatches

/-! # Simultaneous compact neighborhoods -/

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


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]


open MeasureTheory.RegularMassChart


variable [T2Space S] [BorelSpace S]

/-- Choose concentric closed balls after intersecting the three
neighborhoods. The interior bounds and means then concern the same values. -/
theorem spatial_patch_choice (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A R : Form E G 2) (L : Λ → Real.LeviMean S)
    (h : SmoothRiemannianMetric I G) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (u : ℕ → Sc) (V : ℕ → S → ℝ) : SpatialPatchChoice Ω C A R L h δ g u V := by
  intro emb maps tests kh cl lim herm forms same gain
  have choice (x : Ω) : ∃ K U : Set (κ → ℂ), C.HasInteriorEstimates x V K U ∧
      (∀ i, (L i).carrier ⊆ (C.inclusion ∘ C.chart x) '' K →
        LiftedSpatialTest Ω C A R (L i)) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ᶠ j in atTop, ∀ y ∈ C.chart x '' K, ∀ v : E,
        l * h.inner y.val v v ≤ (g j).inner y.val v v := by
    obtain ⟨⟨Z, hz, l, hl, bound⟩, W, op, zero, reg⟩ := gain x
    obtain ⟨T, ht, disk⟩ := tests x
    have near : C.chart x ⁻¹' (Z ∩ T) ∈ 𝓝 0 := by
      change Z ∩ T ∈ map (C.chart x) (𝓝 0)
      rw [maps x]
      exact inter_mem hz ht
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem near (op.mem_nhds zero))
    let K := Metric.closedBall (0 : κ → ℂ) (r / 2)
    let U := Metric.closedBall (0 : κ → ℂ) r
    have room : K ⊆ interior U :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans Metric.ball_subset_interior_closedBall
    have small : K ∈ 𝓝 (0 : κ → ℂ) := Metric.closedBall_mem_nhds _ (half_pos hr)
    have here : C.chart x '' K ⊆ Z ∩ T :=
      image_subset_iff.mpr (fun z hz => (sub (interior_subset (room hz))).1)
    refine ⟨K, U, ⟨isCompact_closedBall _ _, convex_closedBall _ _, mem_interior_iff_mem_nhds.mpr
      small, ?_, room, isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩, ?_, l, hl, ?_⟩
    · rw [Set.image_comp]
      apply emb.isOpenMap.image_mem_nhds
      rw [← maps x]
      exact image_mem_map small
    · intro m
      have eq : (fun j => C.chartValue x (V j)) = fun j z => u j (C.chart x z).val :=
        funext fun j => funext fun z => same j _
      rw [eq]
      exact reg.bounds op m (isCompact_closedBall _ _) (fun z hz => (sub hz).2)
    · intro i hi
      rw [Set.image_comp] at hi
      exact disk i (hi.trans (image_mono (here.trans inter_subset_right)))
    · filter_upwards [bound] with j hj
      exact fun y hy => hj y (here hy).1
  choose K U estimates lifted low using choice
  exact ⟨K, U, estimates, spatial_disk_patches Ω C A R L K h δ g u V emb.toIsInducing
    kh cl lim herm forms same lifted low⟩

end MMPCheck.Projective
end
