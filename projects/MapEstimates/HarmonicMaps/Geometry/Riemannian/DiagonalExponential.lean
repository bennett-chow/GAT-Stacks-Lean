/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. Coordinate arguments use
DifferentialGeometry at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Bundle/TangentChart.lean and Geometry/Exponential/DiagonalExponential/LocalInverse.lean.
Adapted material remains under Apache License 2.0. See
LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import HarmonicMaps.Topology.Manifold.SmoothLocalInverse
import HarmonicMaps.Topology.Manifold.TangentBundleInverse
import HarmonicMaps.Geometry.Riemannian.ExponentialSmoothness
import DifferentialGeometry.Bundle.TangentChart
import DifferentialGeometry.Bundle.TangentSpace
import DifferentialGeometry.Geometry.Geodesic.Maximal.Rescaling
import DifferentialGeometry.Geometry.Exponential.Variation.Smoothness
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-!
# Local inverses of the actual diagonal exponential

Joint smoothness and injectivity of the actual fixed-fiber derivative give
invertibility of the full diagonal exponential derivative at the same vector.
The existing manifold inverse-function theorem then constructs a smooth local
inverse. Neither an inverse branch nor a smooth endpoint selector is a premise;
the result applies away from the zero section as well as at zero.
-/

section
noncomputable section
open Bundle Filter Function Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Nonconjugacy in the actual fixed fiber makes the full diagonal exponential
locally invertible at the same, possibly nonzero, initial vector. Joint
smoothness is derived from the complete geodesic flow. -/
theorem isInvertible_mfderiv_diagExp_of_injective_fiber
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (u : TangentSpace I p)
    (hu : Injective (mfderiv 𝓘(ℝ, E) I
      (fun w : E => expMapIntrinsic (I := I) g hEnorm p w) u)) :
    (mfderiv I.tangent (I.prod I) (diagExp (I := I) g hEnorm)
      (⟨p, u⟩ : TangentBundle I M)).IsInvertible := by
  apply DifferentialGeometry.isInvertible_mfderiv_proj_prod_of_injective_fiber
    (fun z : TangentBundle I M => expMapIntrinsic (I := I) g hEnorm z.proj z.snd) p u
  · exact (contMDiff_totalExpMapIntrinsic g hEnorm).contMDiffAt.mdifferentiableAt
      (by simp)
  · exact hu

/-- The existing manifold inverse-function theorem produces a smooth local
inverse of the actual diagonal exponential at an arbitrary nonconjugate
initial vector. No local inverse is supplied as a hypothesis. -/
theorem isLocalDiffeomorphAt_diagExp_of_injective_fiber
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (u : TangentSpace I p)
    (hu : Injective (mfderiv 𝓘(ℝ, E) I
      (fun w : E => expMapIntrinsic (I := I) g hEnorm p w) u)) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ (diagExp (I := I) g hEnorm)
      (⟨p, u⟩ : TangentBundle I M) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q : TangentBundle I M := ⟨p, u⟩
  let f := diagExp (I := I) g hEnorm
  have hf : ContMDiff I.tangent (I.prod I) ∞ f :=
    contMDiff_diagExp_of_completeSpace g hEnorm
  have hD : (mfderiv I.tangent (I.prod I) f q).IsInvertible :=
    isInvertible_mfderiv_diagExp_of_injective_fiber g hEnorm p u hu
  exact Coordinates.isLocalDiffeomorphAt_of_contMDiffOn_infty
    isOpen_univ (Set.mem_univ q) hf.contMDiffOn hD

end DifferentialGeometry.Geometry.Riemannian.Exponential

end
end

noncomputable section
open Bundle Filter Function Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Actual fiber nonconjugacy makes the raw diagonal exponential derivative
invertible at the same vector in its original existence domain. -/
theorem isInvertible_mfderiv_rawDiagExp_of_injective_fiber
    (g : SmoothRiemannianMetric I M) (p : M) (u : TangentSpace I p)
    (hu : u ∈ expDomain (I := I) g p)
    (hvertical : Injective (mfderiv 𝓘(ℝ, E) I
      (fun w : E => expMap (I := I) g p (show TangentSpace I p from w)) (u : E))) :
    (mfderiv I.tangent (I.prod I)
      (fun q : TangentBundle I M => (q.proj, expMap (I := I) g q.proj q.snd))
        (⟨p, u⟩ : TangentBundle I M)).IsInvertible := by
  apply DifferentialGeometry.isInvertible_mfderiv_proj_prod_of_injective_fiber
    (fun q : TangentBundle I M => expMap (I := I) g q.proj q.snd) p (u : E)
  · exact (contMDiffAt_totalExpMap_of_mem_expDomain (I := I) g
      (⟨p, u⟩ : TangentBundle I M) hu).mdifferentiableAt (by simp)
  · exact hvertical

/-- The raw diagonal exponential has an actual smooth local inverse at any
existing nonconjugate initial vector. The local partial diffeomorphism agrees
with `(q,v) ↦ (q,exp_q v)` on its source and contains the supplied `(p,u)`.
No global or complete intrinsic exponential is substituted. -/
theorem isLocalDiffeomorphAt_rawDiagExp_of_injective_fiber
    (g : SmoothRiemannianMetric I M) (p : M) (u : TangentSpace I p)
    (hu : u ∈ expDomain (I := I) g p)
    (hvertical : Injective (mfderiv 𝓘(ℝ, E) I
      (fun w : E => expMap (I := I) g p (show TangentSpace I p from w)) (u : E))) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun q : TangentBundle I M => (q.proj, expMap (I := I) g q.proj q.snd))
        (⟨p, u⟩ : TangentBundle I M) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let U : Set (TangentBundle I M) := {q | q.snd ∈ expDomain (I := I) g q.proj}
  have hU : IsOpen U := isOpen_totalExpDomain (I := I) g
  have htotal : ContMDiffOn I.tangent I ∞
      (fun q : TangentBundle I M => expMap (I := I) g q.proj q.snd) U := by
    intro q hq
    exact (contMDiffAt_totalExpMap_of_mem_expDomain (I := I) g q hq).contMDiffWithinAt
  have hf : ContMDiffOn I.tangent (I.prod I) ∞
      (fun q : TangentBundle I M => (q.proj, expMap (I := I) g q.proj q.snd)) U :=
    (contMDiff_proj (TangentSpace I) (n := ∞)).contMDiffOn.prodMk htotal
  exact DifferentialGeometry.Coordinates.isLocalDiffeomorphAt_of_contMDiffOn_infty
    hU (show (⟨p, u⟩ : TangentBundle I M) ∈ U from hu) hf
    (isInvertible_mfderiv_rawDiagExp_of_injective_fiber g p u hu hvertical)

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

noncomputable section
open Bundle Filter Function Manifold Set
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual raw diagonal inverse retains its source domain, base point,
endpoint and original vector. All inverse assertions are on the same target. -/
theorem exists_rawDiagonal_inverse_branch
    (g : SmoothRiemannianMetric I M) (p : M) (u : TangentSpace I p)
    (hu : u ∈ expDomain (I := I) g p)
    (hvertical : Injective (mfderiv 𝓘(ℝ, E) I
      (fun w : E => expMap (I := I) g p (show TangentSpace I p from w)) (u : E))) :
    ∃ Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞,
      (⟨p, u⟩ : TangentBundle I M) ∈ Φ.source ∧
      (∀ z ∈ Φ.source, z.snd ∈ expDomain (I := I) g z.proj) ∧
      (∀ z ∈ Φ.source, Φ z = (z.proj, expMap (I := I) g z.proj z.snd)) ∧
      (∀ b ∈ Φ.target, (Φ.symm b).proj = b.1 ∧
        expMap (I := I) g (Φ.symm b).proj (Φ.symm b).snd = b.2) ∧
      (p, expMap (I := I) g p u) ∈ Φ.target ∧
      Φ.symm (p, expMap (I := I) g p u) = (⟨p, u⟩ : TangentBundle I M) := by
  obtain ⟨Ψ, hΨ, heq⟩ :=
    isLocalDiffeomorphAt_rawDiagExp_of_injective_fiber g p u hu hvertical
  let U : Set (TangentBundle I M) := {z | z.snd ∈ expDomain (I := I) g z.proj}
  let Φ := Topology.PartialDiffeomorph.restrict Ψ U (isOpen_totalExpDomain g)
  have hsrc : (⟨p, u⟩ : TangentBundle I M) ∈ Φ.source := ⟨hΨ, hu⟩
  have hdom (z) (hz : z ∈ Φ.source) : z.snd ∈ expDomain (I := I) g z.proj := hz.2
  have hforward (z) (hz : z ∈ Φ.source) :
      Φ z = (z.proj, expMap (I := I) g z.proj z.snd) := (heq hz.1).symm
  have hbase (b) (hb : b ∈ Φ.target) : (Φ.symm b).proj = b.1 ∧
      expMap (I := I) g (Φ.symm b).proj (Φ.symm b).snd = b.2 := by
    have h := (hforward (Φ.symm b) (Φ.map_target hb)).symm.trans (Φ.right_inv hb)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hpoint : Φ (⟨p, u⟩ : TangentBundle I M) =
      (p, expMap (I := I) g p u) := hforward _ hsrc
  refine ⟨Φ, hsrc, hdom, hforward, hbase, ?_, ?_⟩
  · exact hpoint ▸ Φ.map_source hsrc
  · rw [← hpoint]
    exact Φ.left_inv hsrc

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
