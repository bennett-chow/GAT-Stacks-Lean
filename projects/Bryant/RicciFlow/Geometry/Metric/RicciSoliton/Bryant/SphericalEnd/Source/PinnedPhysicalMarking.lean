/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedSynchronousCarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundMarking

/-! # Relative spatial placement of a fixed regular carrier on the metric-only tangent -/
noncomputable section
open Set Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- For any two distance identifications at two negative times of a common
regular slab in a metric-only round tangent, their pointwise relative
placement is a cylinder motion, constant on each connected carrier component. -/
theorem regularChart_round_marking_transition (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) (φ : V.flow.RegularChart) (p₀ : φ.Carrier)
    {a b T s : ℝ} (hb : b ≤ 0) (hslab : Icc a b ⊆ φ.times) (hT : T ∈ Ioo a b)
    (hs : s ∈ Ioo a b)
    (θ : V.flow.Slice ⟨T, φ.times_subset (hslab (Ioo_subset_Icc_self hT))⟩ ≃ RoundCylinder)
    (hθ : ∀ x y, edist x y = cylinderSliceEDist ⟨T, hT.2.trans_le hb⟩ (θ x) (θ y))
    (η : V.flow.Slice ⟨s, φ.times_subset (hslab (Ioo_subset_Icc_self hs))⟩ ≃ RoundCylinder)
    (hη : ∀ x y, edist x y = cylinderSliceEDist ⟨s, hs.2.trans_le hb⟩ (η x) (η y)) :
    let χ := θ ∘ φ.slice ⟨T, hslab (Ioo_subset_Icc_self hT)⟩
    let ψ := η ∘ φ.slice ⟨s, hslab (Ioo_subset_Icc_self hs)⟩
    ∃ (A : φ.Carrier → Euc 4 →ₗᵢ[ℝ] Euc 4) (ε c : φ.Carrier → ℝ),
      IsLocallyConstant A ∧ IsLocallyConstant ε ∧ IsLocallyConstant c ∧
      (∀ p, ε p = 1 ∨ ε p = -1) ∧
      ∀ p, A p (χ p).1 = ((ψ p).1 : Euc 4) ∧ (ψ p).2 = ε p * (χ p).2 + c p := by
  intro χ ψ
  have hacc : IsLeftAccumulationTime V.times s := isLeftAccumulationTime_of_Ioo_subset hs.1
    (fun r hr => φ.times_subset (hslab ⟨hr.1.le, (hr.2.trans hs.2).le⟩))
  have ⟨_,hψ,hinner⟩ := regularChart_round_slice_of_leftAccumulation φ
    ⟨s,hslab (Ioo_subset_Icc_self hs)⟩ (hs.2.trans_le hb) hacc η hη p₀
  obtain ⟨hχ,hfixed⟩ := regularChart_synchronous_cylinder_metric hq e φ hb hslab hT θ hθ
  apply SphericalEnd.exists_locallyConstant_round_marking_transition
    ⟨s,hs.2.trans_le hb⟩ (φ.metric s) χ ψ hχ hψ
    (θ.injective.comp (φ.injective_slice _)) (η.injective.comp (φ.injective_slice _))
  · ext y v w
    rw [localPullMetric_inner]
    exact (hfixed s hs y v w).symm
  · ext y v w
    rw [localPullMetric_inner]
    exact hinner y v w

end BryantBlueprint
