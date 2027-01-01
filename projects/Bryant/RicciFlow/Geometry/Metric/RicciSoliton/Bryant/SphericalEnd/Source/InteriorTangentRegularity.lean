/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ConvexRoundSeedTangent

/-! # Measured regular charts on convex infinitesimal tangents of the round seed -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- The same infinitesimal tangent has negative limiting entropy, convex Euclidean slices,
and smooth charts carrying the mass of every later heat kernel at typical negative times. -/
theorem RadiusAtlas.exists_covered_convex_tangent
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q₀)
    (e : Q₀.AEIsometry (P)) (D : B.RadiusAtlas p) (b : (P).times) (x : (P).flow.Slice b)
    (hb : (b : ℝ) < 0) (hz : D.radius ⟨b, x⟩ = 0) :
    ∃ (G : MetricFlow.{u} (Iic (0 : ℝ))) (ν : G.ConjugateHeatFlow),
      let V := ofConjugateHeatFlowSupport ν
      (P).IsTangentFlowAt b x V ∧ V.HasSingletonSlice 0 ∧
      V.flow.IsHConcentrated (bamlerHn 4) ∧ V.flow.IsFutureContinuous ∧
      ∃ E : InteriorTangentSequence B b V, E.entropy < 0 ∧
        ∀ v : V.flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩, ∃ A : E.ZoomAtlas v,
        ∀ᵐ s : ℝ, ∀ hs : s ∈ V.times, s < 0 →
          (∃ j : V.flow.Slice ⟨s,hs⟩ → Euc 4, Isometry j ∧ IsClosed (range j) ∧
            Convex ℝ (range j)) ∧ ∀ (c : V.times) (y : V.flow.Slice c)
              (hsc : (⟨s,hs⟩ : V.times) < c),
              (V.flow.kernelProbability ⟨s,hs⟩ c hsc.le y).toMeasure
                {w | (⟨⟨s,hs⟩,w⟩ : V.flow.SpaceTime) ∉ ⋃ i, range (A.chart i).lim.toSpaceTime}
                  = 0 := by
  obtain ⟨G,ν,hV,hz₀,hc,hf,E,hE⟩ := D.exists_supported_negative_entropy_tangent b x hb hz
  let V := ofConjugateHeatFlowSupport ν
  refine ⟨G,ν,hV,hz₀,hc,hf,E,hE,?_⟩
  intro v
  obtain ⟨A⟩ := E.nonempty_zoomAtlas hf hc hz₀ v
  refine ⟨A,?_⟩
  have hi := measure_eq_zero_iff_ae_notMem.mp (E.isAlmostAlwaysIntrinsic hc)
  have he := ae_euclidean_embedding_of_round_seed_tangent
    (ae_round_coordinates_of_seed hround e) b hb x hV
  filter_upwards [hi,he,InteriorTangentSequence.ZoomAtlas.ae_full_chart_mass E A hc] with s hi he hm
  intro hs hs'
  obtain ⟨j,hj,hcl⟩ := he hs hs'
  have hl : IsLengthSpace (V.flow.Slice ⟨s,hs⟩) := by
    by_contra hn
    exact hi ⟨⟨s,hs⟩,hn,rfl⟩
  exact ⟨⟨j,hj,hcl,convex_range_of_isometry_of_length hl hj⟩,hm hs hs'⟩

end BryantBlueprint.PhysicalSourceSlabs
