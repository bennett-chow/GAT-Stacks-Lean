/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDiskExtensions

/-! # Simultaneous affine primitives on the prescribed disk -/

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

/-- Make the cutoff choices once. Germ equality transfers both forms
on the closed disk for every real clock. -/
theorem spatial_seed_values {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (d : SpatialDiskSeed Ω P Y) : SpatialSeedValues d := by
  obtain ⟨γ, _, sm, _, eq⟩ := spatial_smooth_disk d
  let K := (Subtype.val ∘ γ) '' Metric.closedBall (0 : ℂ) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).image sm.continuous
  have sub : K ⊆ d.U := by
    rintro _ ⟨z,hz,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    rw [Function.comp_apply,eq z hz]
    exact d.inside z hz
  obtain ⟨A, ha⟩ := spatial_cut_primitive (E := E) K d.U d.a hk d.op sub d.sa
  obtain ⟨B, hb⟩ := spatial_cut_primitive (E := E) K d.U d.b hk d.op sub d.sb
  refine ⟨fun t => ⟨fun y => A y + t * B y,
    A.contMDiff.add (contMDiff_const.mul B.contMDiff)⟩, ?_⟩
  intro t z hz
  let x := (d.γ z).val
  have hx : x ∈ K :=
    ⟨z, by rwa [Metric.mem_closedBall,dist_zero_right], congrArg Subtype.val (eq z hz)⟩
  have he : (fun y => A y + t * B y) =ᶠ[𝓝 x] (fun y => d.a y + t * d.b y) := by
    filter_upwards [ha x hx, hb x hx] with y hay hby
    simp only [hay, hby]
  refine ⟨he.self_of_nhds, fun v => ?_⟩
  have ht : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => t * d.b y) d.U :=
    contMDiffOn_const.mul d.sb
  have h₁ := localDdc_add d.op d.sa ht (sub hx) v (J x v)
  have h₂ := (localDdc_const_mul t d.b x v (J x v)).trans
    (congrArg (t * ·) (d.slope x (sub hx) v))
  exact (localDdc_congr (E := E) he v (J x v)).trans
    (h₁.trans (congrArg₂ (· + ·) (d.base x (sub hx) v) h₂))


end MMPCheck.Projective
end
