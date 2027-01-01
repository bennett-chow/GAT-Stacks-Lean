/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMeanInputs
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth extensions preserving the closed disk -/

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
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℝ, ℂ)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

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

open MeasureTheory.RegularMassChart
variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The cutoff is identically one near every point of the compact
set. The given function may be entirely arbitrary outside its open. -/
theorem spatial_cut_primitive (K U : Set G) (a : G → ℝ) : SpatialCutPrimitive (E := E) K U a := by
  intro hk ho sub hs
  have hd : Disjoint Uᶜ K := Set.disjoint_left.mpr fun _ hx hy => hx (sub hy)
  obtain ⟨φ, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed I («n» := ⊤)
      ho.isClosed_compl hk.isClosed hd
  have sm : ContMDiff I 𝓘(ℝ) ∞ (fun x => φ x * a x) := by
    intro x
    by_cases hx : x ∈ U
    · exact (φ.contMDiff x).mul (hs.contMDiffAt (ho.mem_nhds hx))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
    exact (congrArg (· * a y) hy).trans (zero_mul _)
  refine ⟨⟨_, sm⟩, fun y hy => ?_⟩
  filter_upwards [hone.filter_mono (nhds_le_nhdsSet hy)] with z hz
  exact (congrArg (· * a z) hz).trans (one_mul _)

omit [T2Space G] [CompactSpace G] in
/-- Compress the parameter plane smoothly into the larger disk.
There is no holomorphic extension claim across its boundary. -/
theorem spatial_smooth_disk {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (d : SpatialDiskSeed Ω P Y) : SpatialSmoothDisk d := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, d.radius, one_pos, d.large⟩
  let F := fun z : ℂ => b z • z
  have sm : ContMDiff IC IC ∞ F :=
    contMDiff_iff_contDiff.mpr (b.contDiff.smul contDiff_id)
  have sub (z : ℂ) : ‖F z‖ < d.radius := by
    by_cases hz : ‖z‖ < d.radius
    · rw [show F z = b z • z from rfl, norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) b.le_one).trans_lt hz
    have hb : b z = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hz)
    simpa only [F, hb, zero_smul, norm_zero] using (one_pos.trans d.large)
  have eq (z : ℂ) (hz : ‖z‖ ≤ 1) : F z = z := by
    have hb : b z = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz)
    exact (congrArg (· • z) hb).trans (one_smul ℝ z)
  have cmp : ContMDiff IC I ∞ (d.γ ∘ F) := fun z => (d.smooth _ (sub z)).comp z (sm z)
  refine ⟨d.γ ∘ F, cmp.continuous, contMDiff_subtype_val.comp cmp, ?_,
    fun z hz => congrArg d.γ (eq z hz)⟩
  intro z hz
  apply (d.hol z hz).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  exact congrArg (Subtype.val ∘ d.γ) (eq y hy.le)


end MMPCheck.Projective
end
