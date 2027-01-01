/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.LocalIsometryGerm
import RicciFlow.Geometry.Exponential.ParabolicRescaling
import RicciFlow.Topology.ScaledEventually

/-! # Uniform core containment and exponential transport under parabolic scaling -/
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A rescaled fixed metric tangent ball eventually lies in any prescribed
neighborhood of its pole under the actual exponential map. -/
theorem eventually_scaled_exp_mem
    (g : SmoothRiemannianMetric I M) (p : M) {U : Set M} (hU : U ∈ 𝓝 p)
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ v : TangentSpace I p, g.inner p v v ≤ R ^ 2 →
      expMap g p (Real.sqrt τ • v) ∈ U := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_metric_quadratic_le g p hR
  have hsqrt : Tendsto (fun τ : ℝ => Real.sqrt τ) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hnear : ∀ᶠ v : E in 𝓝 0, expMap g p (show TangentSpace I p from v) ∈ U := by
    have hc : ContinuousAt (fun v : E => expMap g p
        (show TangentSpace I p from v)) 0 := (expMap_contMDiffAt_zero g p).continuousAt
    apply hc.preimage_mem_nhds
    change U ∈ 𝓝 (expMap g p (0 : TangentSpace I p))
    rw [expMap_zero (I := I) g p]
    exact hU
  exact RicciFlow.Topology.eventually_forall_smul_of_eventually_zero hsqrt hnear
    (S := {v : E | g.inner p v v ≤ R ^ 2}) (fun v hv => hC v hv)

variable {F H' N : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- The actual exponential transport identity holds simultaneously on every
fixed metric tangent ball after sufficiently small parabolic rescaling. -/
theorem eventually_scaled_exp_map_partialIso
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (G : SmoothRiemannianMetric J N) (hG : RiemannianMetricComplete G)
    (e : PartialDiffeomorph I J M N ∞) (U : Opens M) (hU : (U : Set M) ⊆ e.source)
    (hpres : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = G.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (p : M) (hp : p ∈ U) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ v : TangentSpace I p, g.inner p v v ≤ R ^ 2 →
      e (expMap g p (Real.sqrt τ • v)) =
        expMap G (e p) (Real.sqrt τ • mfderiv I J e p v) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_metric_quadratic_le g p hR
  have hsqrt : Tendsto (fun τ : ℝ => Real.sqrt τ) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hnear := eventually_expMap_map_partialIso g hg G hG e U hU hpres p hp
  have h := RicciFlow.Topology.eventually_forall_smul_of_eventually_zero hsqrt hnear
    (S := {v : E | g.inner p v v ≤ R ^ 2}) (fun v hv => hC v hv)
  filter_upwards [h] with τ hτ v hv
  have he := hτ v hv
  erw [map_smul] at he
  exact he

end RicciFlow.Geometry.Exponential
