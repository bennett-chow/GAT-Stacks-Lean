/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometryTopology
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.RegularPart

/-!
# Transport of regular charts along flow isometries

The original chart manifold, metric and times are retained. The actual heat
pullback and inverse conjugate-flow pushforward supply the full chart equations.
This preserves the existing regular-chart contract, including its documented
closed-end smoothness correspondence boundary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F G : MetricFlow.{u} I}
attribute [local instance] borelOf

namespace RegularChart

/-- Carry the full original regular chart through the given flow isometry. -/
def mapFlowIsometry (c : F.RegularChart) (φ : FlowIsometry F G) : G.RegularChart where
  dim := c.dim
  Carrier := c.Carrier
  times := c.times
  ordConnected_times := c.ordConnected_times
  times_subset := c.times_subset
  metric := c.metric
  isRicciFlowOn := c.isRicciFlowOn
  slice t y := φ.slice ⟨t, c.times_subset t.2⟩ (c.slice t y)
  isOpenEmbedding := φ.spaceTimeHomeomorph.isOpenEmbedding.comp c.isOpenEmbedding_toSpaceTime
  localIsometry t p := by
    obtain ⟨U, hU, hdist⟩ := c.localIsometry t p
    refine ⟨U, hU, fun a ha b hb => ?_⟩
    exact ((φ.slice _).isometry.edist_eq _ _).trans (hdist a ha b hb)
  heat J hJ hJo hJl v hv w hw a ha b hb hab := by
    let ψ := φ.restrict (hJ.trans c.times_subset)
    have hbound : ∃ C : ℝ, ∀ t y, |(ψ.comapHeatFlow v).value t y| ≤ C := by
      obtain ⟨C, hC⟩ := hv
      exact ⟨C, fun t y => hC t (ψ.slice t y)⟩
    exact c.heat J hJ hJo hJl (ψ.comapHeatFlow v) hbound w hw a ha b hb hab
  conjugate J hJ hJo hJr μ := by
    let ψ := (φ.restrict (hJ.trans c.times_subset)).symm
    obtain ⟨v, hv, hmeasure, hpde⟩ := c.conjugate J hJ hJo hJr (ψ.mapConjugateHeatFlow μ)
    refine ⟨v, hv, ?_, hpde⟩
    intro t ht
    let e := (φ.slice ⟨t, c.times_subset (hJ ht)⟩).toHomeomorph.toMeasurableEquiv
    have h := hmeasure t ht
    change Measure.comap (c.slice ⟨t, hJ ht⟩)
      ((μ.probability ⟨t, ht⟩).toMeasure.map e.symm) = _ at h
    exact (Measure.comap_comap
      (fun s hs => (c.measurableEmbedding_slice_of_sigmaCompact (hJ ht)).measurableSet_image.mpr hs)
      e.injective (fun s hs => e.measurableSet_image.mpr hs)
      (μ.probability ⟨t, ht⟩).toMeasure).symm.trans
        ((congrArg (Measure.comap (c.slice ⟨t, hJ ht⟩)) e.map_symm.symm).trans h)

@[simp] theorem mapFlowIsometry_dim (c : F.RegularChart) (φ : FlowIsometry F G) :
    (c.mapFlowIsometry φ).dim = c.dim := rfl

@[simp] theorem mapFlowIsometry_times (c : F.RegularChart) (φ : FlowIsometry F G) :
    (c.mapFlowIsometry φ).times = c.times := rfl

theorem mapFlowIsometry_toSpaceTime (c : F.RegularChart) (φ : FlowIsometry F G)
    (p : c.Carrier × c.times) :
    (c.mapFlowIsometry φ).toSpaceTime p = φ.spaceTimeEquiv (c.toSpaceTime p) := rfl

end RegularChart
namespace FlowIsometry

private theorem hasLocalDimension_of (φ : FlowIsometry F G) {x : F.SpaceTime} {n : ℕ}
    (hx : F.HasLocalDimension x n) : G.HasLocalDimension (φ.spaceTimeEquiv x) n := by
  obtain ⟨c, hn, ht, p, rfl⟩ := hx
  exact ⟨c.mapFlowIsometry φ, hn, ht, p, rfl⟩

/-- All admissible chart dimensions are preserved by the actual spacetime map. -/
theorem hasLocalDimension_iff (φ : FlowIsometry F G) (x : F.SpaceTime) (n : ℕ) :
    G.HasLocalDimension (φ.spaceTimeEquiv x) n ↔ F.HasLocalDimension x n := by
  constructor
  · intro hx
    have h := φ.symm.hasLocalDimension_of hx
    change F.HasLocalDimension (φ.spaceTimeEquiv.symm (φ.spaceTimeEquiv x)) n at h
    simpa only [Equiv.symm_apply_apply] using h
  · exact φ.hasLocalDimension_of

/-- Regular points are transported in both directions. -/
theorem isRegularPoint_iff (φ : FlowIsometry F G) (x : F.SpaceTime) :
    G.IsRegularPoint (φ.spaceTimeEquiv x) ↔ F.IsRegularPoint x := by
  simp only [isRegularPoint_iff_exists_hasLocalDimension, φ.hasLocalDimension_iff]

/-- The existing local dimension of the original point is unchanged. -/
theorem localDimension_eq (φ : FlowIsometry F G) (x : F.SpaceTime) :
    G.localDimension (φ.spaceTimeEquiv x) = F.localDimension x := by
  simp only [localDimension, φ.hasLocalDimension_iff]

/-- The entire regular part is the image of the original regular part. -/
theorem image_regularPart (φ : FlowIsometry F G) :
    φ.spaceTimeEquiv '' F.regularPart = G.regularPart := by
  ext y
  obtain ⟨x, rfl⟩ := φ.spaceTimeEquiv.surjective y
  rw [φ.spaceTimeEquiv.injective.mem_set_image]
  exact (φ.isRegularPoint_iff x).symm

end FlowIsometry
end Bamler.MetricFlow
