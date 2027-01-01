/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedPhysicalMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedCappedModel

/-! # Distance markings and bounded contractive observables on the actual round seed -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry
open scoped Topology ENNReal NNReal Manifold ContDiff
namespace BryantBlueprint
universe u
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A distance marking carries no condition on a slice's heat probability. -/
structure RoundSliceMarking (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (t : ℝ) where
  mem : t ∈ V.times
  neg : t < 0
  equiv : V.flow.Slice ⟨t,mem⟩ ≃ RoundCylinder
  metric : ∀ x y, edist x y = cylinderSliceEDist ⟨t,neg⟩ (equiv x) (equiv y)

theorem ae_nonempty_roundSliceMarking (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V) :
    ∀ᵐ t : ℝ, t < 0 → Nonempty (RoundSliceMarking V t) := by
  have hret : ∀ᵐ t : ℝ, t ∈ Q.times → t ∈ e.times := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => by simpa using h) e.null_left
  filter_upwards [hret] with t ht hn
  obtain ⟨hQ,k,hk⟩ := hq ⟨t,hn⟩
  let j := e.iso.slice ⟨t,ht hQ⟩
  exact ⟨⟨e.subset_right (ht hQ),hn,j.symm.toEquiv.trans k,
    fun x y => (j.symm.isometry x y).symm.trans (hk _ _)⟩⟩

namespace RoundSliceMarking
open SphericalEnd
variable {s : ℝ} (θ : RoundSliceMarking V s)

def observed {B : ℝ} (P : RoundNormingProfiles B) (c₁ c₂ m : ℝ) (ξ : RoundLink) :
    V.flow.Slice ⟨s, θ.mem⟩ → ℝ :=
  roundPlacementTest P.angular P.height (sliceRadius ⟨s, θ.neg⟩) c₁ c₂ m ξ ∘ θ.equiv

theorem observed_lipschitz {B : ℝ} (P : RoundNormingProfiles B) {c₁ c₂ : ℝ}
    (hc : c₁ ^ 2 + c₂ ^ 2 ≤ 1) (m : ℝ) (ξ : RoundLink) :
    LipschitzWith 1 (θ.observed P c₁ c₂ m ξ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h := roundPlacementTest_dist_le _ _ _ P.angular_eq P.lip_latitude P.lip_height
    ⟨s, θ.neg⟩ hc m ξ (θ.equiv p) (θ.equiv q)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,observed,Function.comp_apply,
    roundCylinderLength,← θ.metric,← dist_edist] using h

theorem observed_abs_le {B : ℝ} (P : RoundNormingProfiles B) {c₁ c₂ : ℝ}
    (hc : c₁ ^ 2 + c₂ ^ 2 ≤ 1) (m : ℝ) (ξ : RoundLink) {R : ℝ} (hR : sliceRadius ⟨s, θ.neg⟩ ≤ R)
    (y : V.flow.Slice ⟨s, θ.mem⟩) : |θ.observed P c₁ c₂ m ξ y| ≤ R*(Real.pi/4)+2*B := by
  have h1 : |c₁| ≤ 1 := by nlinarith only [sq_abs c₁, abs_nonneg c₁, sq_nonneg c₂,hc]
  have h2 : |c₂| ≤ 1 := by nlinarith only [sq_abs c₂, abs_nonneg c₂, sq_nonneg c₁,hc]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul c₁,abs_mul,abs_of_pos (sliceRadius_pos _)]
  have hr : |c₁| * sliceRadius ⟨s, θ.neg⟩ ≤ R := by
    simpa only [one_mul] using mul_le_mul h1 hR (sliceRadius_pos _).le zero_le_one
  apply add_le_add
  · exact mul_le_mul hr (P.bound_angular _) (abs_nonneg _) ((sliceRadius_pos _).le.trans hR)
  · simpa only [one_mul] using mul_le_mul h2 (P.bound_height _) (abs_nonneg _) zero_le_one

theorem exists_observed_norms_capped {B : ℝ} (P : RoundNormingProfiles B) (hB : 0 < B)
    (hR : B ≤ sliceRadius ⟨s, θ.neg⟩ * (Real.pi / 4)) (p q : V.flow.Slice ⟨s, θ.mem⟩) :
    ∃ (ξ : RoundLink) (c₁ c₂ m : ℝ), c₁ ^ 2 + c₂ ^ 2 ≤ 1 ∧
      min (dist p q) B ≤ θ.observed P c₁ c₂ m ξ q - θ.observed P c₁ c₂ m ξ p := by
  obtain ⟨ξ,c₁,c₂,hc,_,h⟩ := P.norms_capped hB ⟨s, θ.neg⟩ hR (θ.equiv p) (θ.equiv q)
  exact ⟨ξ,c₁,c₂,((θ.equiv p).2 + (θ.equiv q).2)/2,hc,by
    simpa only [observed,Function.comp_apply,roundCylinderLength,← θ.metric,← dist_edist] using h⟩

end RoundSliceMarking
end BryantBlueprint
