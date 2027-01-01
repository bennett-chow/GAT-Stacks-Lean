/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open


/-! # Exact radii in an already supplied original-domain normal chart

Injectivity and the genuine local exponential window identify distance with
vector norm. A supplied chart into an open subset retains this identity without
selecting another chart or assuming completeness or connectedness.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The inverse of the supplied normal chart into the original open source has
exact ambient metric radius. No independent chart is selected. -/
theorem norm_symm_eq_riemannianEDist_of_open_normal_chart
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    {R : ℝ} (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrc : Ψ.source = Metric.ball (0 : E) R)
    (hval : ∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g p z)
    {q : U} (hq : q ∈ Ψ.target) :
    ‖Ψ.symm q‖ = (riemannianEDistOf g p q.val).toReal := by
  have hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R) := by
    intro z hz w hw heq
    have hz' : z ∈ Ψ.source := hsrc.symm ▸ hz
    have hw' : w ∈ Ψ.source := hsrc.symm ▸ hw
    apply Ψ.injOn hz' hw'
    apply Subtype.ext
    exact (hval z hz').trans (heq.trans (hval w hw').symm)
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R) := by
    intro z
    have hz : z.val ∈ Ψ.source := hsrc.symm ▸ z.2
    have hh := IsLocalDiffeomorphAt.comp I M
      (Ψ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hz)
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U (Ψ z.val))
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq ?_ hh
    filter_upwards [Ψ.open_source.mem_nhds hz] with w hw
    exact (hval w hw).symm
  have hn := norm_eq_riemannianEDist_framedExpMap g p hinj hloc
    (hsrc ▸ Ψ.map_target hq)
  have heq : framedExpMap g p (Ψ.symm q) = q.val :=
    (hval _ (Ψ.map_target hq)).symm.trans (congrArg Subtype.val (Ψ.right_inv hq))
  change ‖Ψ.symm q‖ =
    (riemannianEDistOf g p (framedExpMap g p (Ψ.symm q))).toReal at hn
  rwa [heq] at hn

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
