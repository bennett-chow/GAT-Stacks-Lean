/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ShortGeodesicKernelJoint
import RicciFlow.Geometry.Exponential.GeodesicReversal

/-! # Symmetry of the actual all-geodesics kernel -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Cutoff
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual kernel is symmetric because reversing every geodesic is a
weight-preserving bijection of the entire inverse fibers. -/
theorem shortGeodesicKernel_symm
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (r : ℝ) (p q : M) :
    shortGeodesicKernel g hg r p q = shortGeodesicKernel g hg r q p := by
  classical
  rw [shortGeodesicKernel_eq_diagonal_fiber_sum,
    shortGeodesicKernel_eq_diagonal_fiber_sum]
  let S := (diagExp g hg) ⁻¹' {(p, q)}
  let T := (diagExp g hg) ⁻¹' {(q, p)}
  have hmap (a b : M) (u : TangentBundle I M) (hu : diagExp g hg u = (a, b)) :
      diagExp g hg (reverseGeodesic g hg u) = (b, a) := by
    rw [diagExp_reverseGeodesic, hu]
    rfl
  let e : S ≃ T :=
    { toFun := fun u => ⟨reverseGeodesic g hg u, hmap p q u u.property⟩
      invFun := fun u => ⟨reverseGeodesic g hg u, hmap q p u u.property⟩
      left_inv := fun u => Subtype.ext (reverseGeodesic_involutive g hg u)
      right_inv := fun u => Subtype.ext (reverseGeodesic_involutive g hg u) }
  have he := e.tsum_eq (fun u : T => shortGeodesicTangentWeight g r u)
  calc
    (∑' u : S, shortGeodesicTangentWeight g r u) =
        ∑' u : S, shortGeodesicTangentWeight g r (e u) := by
      apply tsum_congr
      intro u
      change smoothRelativeProfile (8 * g.inner u.val.proj u.val.snd u.val.snd / r ^ 2) =
        smoothRelativeProfile (8 * g.inner (reverseGeodesic g hg u).proj
          (reverseGeodesic g hg u).snd (reverseGeodesic g hg u).snd / r ^ 2)
      rw [reverseGeodesic_energy]
    _ = _ := he

end RicciFlow.Geometry.Exponential
