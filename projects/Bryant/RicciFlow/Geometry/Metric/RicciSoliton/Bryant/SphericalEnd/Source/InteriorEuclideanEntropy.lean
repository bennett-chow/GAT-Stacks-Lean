/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorAmplitudeLaw
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorAmplitudeGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEuclideanMoment
import RicciFlow.Analysis.Euclidean.HamiltonEntropy

/-! # Euclidean inner tangent slices force nonnegative Nash entropy -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Euclidean
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

include A in
/-- On almost every strictly earlier time of an actual supported inner tangent, a distance
preserving map of the slice into Euclidean four-space implies nonnegative Nash entropy.
The density, moment, gradient identity and global Sobolev test all come from the original
closed Ricci flows, including when the image is a proper subset of Euclidean space. -/
theorem ZoomAtlas.ae_entropy_nonneg_of_euclidean_embedding
    (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ hs : s < 0,
    (∃ j : (P).flow.Slice ⟨s,hs.le⟩ → Euc 4, Isometry j) → 0 ≤ E.entropy := by
  classical
  filter_upwards [A.ae_euclidean_law hH,A.ae_exists_lipschitz_amplitude hH,
    A.ae_euclidean_potential_moment hH] with s hmeasure hamp hmoment
  rintro hs ⟨j,hj⟩
  obtain ⟨K,h,hh,hp,hreg,hz⟩ := hamp hs j hj
  obtain ⟨b,φ,hb,hφ,hφp,hφreg,hmean⟩ := hmoment hs j hj
  obtain ⟨hlaw,hlog⟩ := A.amplitude_law_and_log hs j hj h φ b hreg hz hφreg
    (hmeasure hs.le hs j hj).2
  have hge := A.ae_amplitude_gradient_hamilton hs j hj hp
    (fun y hy => by rw [hreg hy]; simp only [embeddedAmplitude,neg_div]) hz
  obtain ⟨hi,h₁,hint,hJ⟩ := volume.weighted_firstMoment_of_probability _
    (hh.continuous.pow 2).measurable (fun x => sq_nonneg (h x)) hφ hφp hlaw
    (by linarith only [hb]) hmean
  apply nonneg_hamilton_constant_of_firstMoment (neg_pos.mpr hs) hh hi h₁ hint hJ _ hlog
  filter_upwards [hge,hz] with x hx hxz
  rw [hx]
  simp only [Pi.pow_apply]
  by_cases hxU : x ∈ j '' A.interiorChartDomain ⟨s,hs.le⟩
  · rw [hφreg hxU]
    ring
  · simp [hxz hxU]

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
