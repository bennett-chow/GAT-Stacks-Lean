/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundPolarVolumeMap
import DifferentialGeometry.Topology.Compactness.ProductChartThickening
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial

/-! # The whole compact spherical band in one logarithmic polar marking -/
noncomputable section
open Set Filter Metric Topology TopologicalSpace DifferentialGeometry Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- The global logarithmic polar coordinate on the entire round cylinder. -/
def roundPolarDiffeomorph : PartialDiffeomorph Ic (𝓡 4) RoundCylinder (Euc 4) ∞ :=
  partialDiffeomorphOfInjectiveLocalDiffeomorph roundPolarMap
    roundPolarMap_localDiffeomorph roundPolarMap_injective

@[simp] theorem roundPolarDiffeomorph_source : roundPolarDiffeomorph.source = univ := rfl

@[simp] theorem roundPolarDiffeomorph_apply (z : RoundCylinder) :
    roundPolarDiffeomorph z = roundPolarMap z := rfl

/-- The open band carries the full spherical factor at each height. -/
def roundBandOpen (a b : ℝ) : Opens (Euc 4) :=
  ⟨roundPolarMap '' (univ ×ˢ Ioo a b), roundPolarMap_localDiffeomorph.isOpenMap _
    (isOpen_univ.prod isOpen_Ioo)⟩

theorem roundBandOpen_isCompact_closure (a b : ℝ) :
    IsCompact (closure (roundBandOpen a b : Set (Euc 4))) := by
  have hK : IsCompact (roundPolarMap '' ((univ : Set RoundLink) ×ˢ Icc a b)) :=
    (isCompact_univ.prod isCompact_Icc).image roundPolarMap_smooth.continuous
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)) hK.isClosed)

theorem roundBandOpen_closure_subset_target (a b : ℝ) :
    closure (roundBandOpen a b : Set (Euc 4)) ⊆ roundPolarDiffeomorph.target := by
  have hK : IsCompact (roundPolarMap '' ((univ : Set RoundLink) ×ˢ Icc a b)) :=
    (isCompact_univ.prod isCompact_Icc).image roundPolarMap_smooth.continuous
  apply (closure_minimal (image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self))
    hK.isClosed).trans
  rintro _ ⟨p, _, rfl⟩
  exact roundPolarDiffeomorph.map_source (mem_univ p)

theorem roundBandOpen_simplyConnected {a b : ℝ} (hab : a < b) :
    SimplyConnectedSpace (roundBandOpen a b) := by
  let : SimplyConnectedSpace RoundLink :=
    Geometry.RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 3) (by norm_num)
  exact DifferentialGeometry.Topology.Compactness.simplyConnectedSpace_product_chart_band
    roundPolarDiffeomorph.toOpenPartialHomeomorph hab (fun z _ => mem_univ z)

theorem roundBandInverse_isLocalDiffeomorphOn (a b : ℝ) :
    IsLocalDiffeomorphOn (𝓡 4) Ic ∞ roundPolarDiffeomorph.symm (roundBandOpen a b) :=
  fun x => roundPolarDiffeomorph.symm.isLocalDiffeomorphAt (𝓡 4) Ic ∞
    (roundBandOpen_closure_subset_target a b (subset_closure x.2))

/-- The shrinking round metric at the stated time on the full spherical band,
written in its fixed logarithmic polar marking. -/
def roundBandMetric (t : Iio (0 : ℝ)) (a b : ℝ) :
    SmoothRiemannianMetric (𝓡 4) (roundBandOpen a b) :=
  localPullMetric (cylinderSliceMetric t)
    (fun x : roundBandOpen a b => roundPolarDiffeomorph.symm x)
    (isLocalDiffeomorph_restrict_open (roundBandOpen a b)
      (roundBandInverse_isLocalDiffeomorphOn a b))

end BryantBlueprint.SphericalEnd
