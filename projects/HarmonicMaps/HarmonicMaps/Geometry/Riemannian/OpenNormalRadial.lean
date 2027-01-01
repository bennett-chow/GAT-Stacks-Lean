/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.TangentFieldRestriction
import DifferentialGeometry.Geometry.Operator.Restriction

import HarmonicMaps.Geometry.Riemannian.FramedExponentialRadial

/-! # Radial identity for a retained chart into the original open source

The scalar potential is the restriction of the ambient half squared distance.
No equality with the intrinsic distance of an arbitrary open source is assumed.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A retained normal chart into U has the radial gradient identity for the
restricted ambient distance potential, without extending any map on U. -/
theorem mfderiv_open_normal_chart_radial_eq_gradient
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    {R : ℝ} (hR : 0 < R)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrc : Φ.source = Metric.ball (0 : E) R)
    (htgt : Φ.target = Subtype.val ⁻¹' riemannianBallOf g p R)
    (hval : ∀ z ∈ Φ.source, (Φ z : M) = framedExpMap g p z)
    (hdiff : ∀ z ∈ Φ.source, mfderiv 𝓘(ℝ, E) I Φ z =
      mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z)
    {z : E} (hz : z ∈ Φ.source) :
    mfderiv 𝓘(ℝ, E) I Φ z z =
      gradFun (g.restrictOpen U)
        (fun q : U => (1 / 2 : ℝ) * (riemannianEDistOf g p q.val).toReal ^ 2) (Φ z) := by
  let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
  have hq : (Φ z : M) ∈ riemannianBallOf g p R := by
    change Φ z ∈ Subtype.val ⁻¹' riemannianBallOf g p R
    exact htgt ▸ Φ.map_source hz
  have hopen : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hfd := ((contMDiffOn_squaredDistance_of_framedExpMap g p hR hinj hloc).contMDiffAt
    (hopen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hgrad := gradFun_restrictOpen g U f (Φ z) hfd
  simp only [mfderiv_subtype_val_apply] at hgrad
  change (mfderiv 𝓘(ℝ, E) I Φ z z : E) =
    (gradFun (g.restrictOpen U) (fun q : U => f q.val) (Φ z) : E)
  rw [hgrad, hdiff z hz, hval z hz]
  exact mfderiv_framedExpMap_radial_eq_gradient_squaredDistance g p hR hinj hloc (hsrc ▸ hz)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
