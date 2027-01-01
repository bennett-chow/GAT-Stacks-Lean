/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundCarrier

/-! # A fixed local round marking throughout an original tangent chart's time slab -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Start with an almost-every-time metric representative of the original
round seed and a regular spacetime chart. At any reference time with a
cylindrical isometry, keep the reference spatial marking fixed. Its pullback
of the shrinking cylinder metric is the true metric on *every* time of the
open chart slab. No spacetime compatibility of the original slice markings
or knowledge of the kernel at singular poles is assumed. -/
theorem regularChart_synchronous_cylinder_metric (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) (φ : V.flow.RegularChart) {a b T : ℝ} (hb : b ≤ 0)
    (hslab : Icc a b ⊆ φ.times) (hT : T ∈ Ioo a b)
    (θ : V.flow.Slice ⟨T, φ.times_subset (hslab (Ioo_subset_Icc_self hT))⟩ ≃ RoundCylinder)
    (hθ : ∀ x y, edist x y = cylinderSliceEDist ⟨T, hT.2.trans_le hb⟩ (θ x) (θ y)) :
    let χ := θ ∘ φ.slice ⟨T, hslab (Ioo_subset_Icc_self hT)⟩
    IsLocalDiffeomorph (𝓡 φ.dim) Cyl ∞ χ ∧
      ∀ (s : ℝ) (hs : s ∈ Ioo a b) (p : φ.Carrier) (v w : TangentSpace (𝓡 φ.dim) p),
      (φ.metric s).inner p v w = (cylinderSliceMetric ⟨s, hs.2.trans_le hb⟩).inner (χ p)
        (mfderiv (𝓡 φ.dim) Cyl χ p v) (mfderiv (𝓡 φ.dim) Cyl χ p w) := by
  intro χ
  let t₀ : φ.times := ⟨T, hslab (Ioo_subset_Icc_self hT)⟩
  have hacc : IsLeftAccumulationTime V.times T := isLeftAccumulationTime_of_Ioo_subset hT.1
    (fun r hr => φ.times_subset (hslab ⟨hr.1.le, (hr.2.trans hT.2).le⟩))
  have hχ : IsLocalDiffeomorph (𝓡 φ.dim) Cyl ∞ χ := fun p =>
    (regularChart_round_slice_of_leftAccumulation φ t₀ (hT.2.trans_le hb)
      hacc θ hθ p).2.1 p
  refine ⟨hχ, ?_⟩
  intro s hs p v w
  have hinner := (regularChart_round_slice_of_leftAccumulation φ t₀ (hT.2.trans_le hb)
    hacc θ hθ p).2.2
  let G := cylinderSliceMetric ⟨T, hT.2.trans_le hb⟩
  have hg : localPullMetric G χ hχ = φ.metric T := by
    ext y u z
    rw [localPullMetric_inner]
    exact hinner y u z
  let S := toSolutionOn φ.metric (RealTimeInterval.closed a b (hT.1.trans hT.2).le)
  have hS : IsSolutionOn S := φ.isRicciFlowOn.isSolutionOn_closed (hT.1.trans hT.2) hslab
  have hpar : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ x,
      totalNabla0SFun 2 (S.family.connection r) (S.ricci r) x = 0 := by
    filter_upwards [ae_restrict_of_ae (ae_parallelRicci_on_round_representative hq e),
      ae_restrict_mem measurableSet_Ioo] with r hr hrJ
    exact hr (hrJ.2.trans_le hb) φ (hslab (Ioo_subset_Icc_self hrJ))
  have h := metric_affine_of_ae_parallel_ricci S hS isOpen_Ioo isPreconnected_Ioo
    (fun _ h => h) hpar hs hT p v w
  change (φ.metric s).inner p v w = (φ.metric T).inner p v w -
    2 * (s - T) * ricciTensor (φ.metric T) p v w at h
  let D := mfderiv (𝓡 φ.dim) Cyl χ p
  have hr : ricciTensor (φ.metric T) p v w =
      2 * BryantLaw.roundLinkMetric.inner (χ p).1 (D v).1 (D w).1 := by
    rw [← hg, ricciTensor_localPull]
    exact BryantLaw.ricci_shrinking_cylinder (show 0 < -4 * T by linarith [hT.2]) (χ p) _ _
  rw [h, hr, ← hinner, cylinderSliceMetric_inner, cylinderSliceMetric_inner]
  dsimp only [D, χ, t₀, BryantLaw.roundLinkMetric]
  ring

end BryantBlueprint
