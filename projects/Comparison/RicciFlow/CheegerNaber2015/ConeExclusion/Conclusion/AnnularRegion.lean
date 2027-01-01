import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.Riemannian
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ManifoldTests

/-! The fixed compact annular region and its smooth coordinate projection. -/
noncomputable section
open Metric Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation:max "Axes" k:arg => EuclideanSpace ℝ (Fin k)
local notation "P" => (Axes k × ℝ)
local notation "c" => ((0, 1) : P)
local notation "U" => positiveRegion k Z

/-- The parameter cylinder used for the regular level with squared height near one. -/
def fillingCylinder (k : ℕ) (Z : Type*) :=
  closedBall ((0, 1) : Axes k × ℝ) (1 / 4) ×ˢ (univ : Set Z)

theorem annularCoordinates_mem_positiveRegion {a : P × Z} (ha : a ∈ fillingCylinder k Z) :
    annularCoordinates a ∈ U := by
  have hh := parameter_norm_sq_lt_height ha.1
  change ‖a.1.1‖ ^ 2 < dist (annularCoordinates a) vertex ^ 2
  have he := congrArg Prod.snd (levelParameters_annularCoordinates a.1 a.2 hh.le)
  change dist (annularCoordinates a) vertex ^ 2 = a.1.2 at he
  rwa [he]

/-- Regular annular parametrization on the cylinder, extended to a total function. -/
def regularAnnularPoint (a : P × Z) : U := by
  classical
  exact if h : annularCoordinates a ∈ U then ⟨annularCoordinates a, h⟩ else unitSection k a.2

theorem regularAnnularPoint_coe {a : P × Z} (ha : a ∈ fillingCylinder k Z) :
    (regularAnnularPoint a : SplitCone k Z) = annularCoordinates a := by
  simp [regularAnnularPoint, annularCoordinates_mem_positiveRegion ha]

theorem levelParameters_regularAnnularPoint {a : P × Z} (ha : a ∈ fillingCylinder k Z) :
    levelParameters (regularAnnularPoint a : SplitCone k Z) = a.1 := by
  rw [regularAnnularPoint_coe ha]
  exact levelParameters_annularCoordinates a.1 a.2 (parameter_norm_sq_lt_height ha.1).le

theorem continuousOn_regularAnnularPoint :
    ContinuousOn (regularAnnularPoint (k := k) (Z := Z)) (fillingCylinder k Z) := by
  apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
  exact continuous_annularCoordinates.continuousOn.congr fun a ha => regularAnnularPoint_coe ha

theorem injOn_regularAnnularPoint : InjOn (regularAnnularPoint (k := k) (Z := Z))
    (fillingCylinder k Z) := by
  intro a ha b hb he
  apply (bijOn_annularCoordinates (Z := Z) (closedBall c (1 / 4))
    fun _ hs => parameter_norm_sq_lt_height hs).injOn ha hb
  simpa only [regularAnnularPoint_coe ha, regularAnnularPoint_coe hb] using congrArg Subtype.val he

/-- The compact subset in the intrinsic positive-radius region. -/
def fillingAnnulus (k : ℕ) (Z : Type*) [MetricSpace Z] : Set (positiveRegion k Z) :=
  regularAnnularPoint '' fillingCylinder k Z

theorem isCompact_fillingAnnulus [CompactSpace Z] : IsCompact (fillingAnnulus k Z) :=
  ((isCompact_closedBall c (1 / 4)).prod isCompact_univ).image_of_continuousOn
    continuousOn_regularAnnularPoint

theorem nonempty_fillingAnnulus [Nonempty Z] : (fillingAnnulus k Z).Nonempty := by
  exact ((nonempty_closedBall.mpr (by norm_num)).prod (univ_nonempty (α := Z))).image
    regularAnnularPoint

theorem dist_vertex_le_of_mem_fillingAnnulus {y : U} (hy : y ∈ fillingAnnulus k Z) :
    dist (y : SplitCone k Z) vertex ≤ 3 / 2 := by
  obtain ⟨a, ha, rfl⟩ := hy
  have hh := congrArg Prod.snd (levelParameters_regularAnnularPoint ha)
  change dist (regularAnnularPoint a : SplitCone k Z) vertex ^ 2 = a.1.2 at hh
  have hp : max (dist a.1.1 0) (dist a.1.2 1) ≤ 1 / 4 := ha.1
  rw [Real.dist_eq] at hp
  nlinarith [(abs_le.mp (max_le_iff.mp hp).2).2]

theorem isOpen_regularAnnularPoint_image {r : ℝ} (hr : r ≤ 1 / 4) :
    IsOpen (regularAnnularPoint '' (ball c r ×ˢ (univ : Set Z))) := by
  have hsub : ball c r ⊆ closedBall c (1 / 4) := ball_subset_closedBall.trans
    (closedBall_subset_closedBall hr)
  have he : regularAnnularPoint '' (ball c r ×ˢ (univ : Set Z)) =
      (fun x : U => levelParameters x.val) ⁻¹' ball c r := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      change levelParameters (regularAnnularPoint a : SplitCone k Z) ∈ ball c r
      rw [levelParameters_regularAnnularPoint ⟨hsub ha.1, ha.2⟩]
      exact ha.1
    · intro hx
      obtain ⟨a, ha, he⟩ := (bijOn_annularCoordinates (Z := Z) (ball c r)
        (fun _ hs => parameter_norm_sq_lt_height (hsub hs))).surjOn hx
      exact ⟨a, ha, Subtype.ext ((regularAnnularPoint_coe ⟨hsub ha.1, ha.2⟩).trans he)⟩
  rw [he]
  exact isOpen_ball.preimage (continuous_levelParameters.comp continuous_subtype_val)

/-- The axial coordinates and squared vertex distance are smooth in the intrinsic
regular-region atlas of any smooth surface link. -/
theorem SmoothSurfaceLink.contMDiff_levelParameters (S : SmoothSurfaceLink n k Z) :
    letI := S.regionAtlas
    ContMDiff (𝓡 n) 𝓘(ℝ, P) ∞ (fun x : U => levelParameters x.val) := by
  let := S.regionAtlas
  intro p
  obtain ⟨C, hC⟩ := S.regionCharts p
  let D := C.onOpen U p
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ]
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, P) ∞ (fun x => levelParameters (((chartAt (Axes n) p).symm x).val))
    ((chartAt (Axes n) p) p)
  rw [hC]
  apply (contDiffAt_levelParameters C).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [D.chart.open_target.mem_nhds (D.chart.map_source D.mem_source)] with y hy
  exact congrArg levelParameters (coe_onOpen_symm _ p C hy)

end Metric.SplitCone
