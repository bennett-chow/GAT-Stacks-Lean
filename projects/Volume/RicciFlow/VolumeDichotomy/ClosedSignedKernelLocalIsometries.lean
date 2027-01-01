/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelProfileCutoffVariation
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates

/-! # The signed heat transport equation on a slice covered by local isometries -/
noncomputable section
open Set Function Topology DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The local change in pole parameter equals minus the earlier spatial derivative
along the given height. The continuity and smoothness here are precisely those
used when differentiating the compact profile integral. -/
def ClosedLineKernelTransport {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ) (J : Set ℝ) (k : ℝ → M → ℝ) : Prop :=
  let D (q : ℝ) (x : M) := mvfderiv (𝓡 d) (k q) x (gradientFun g u x)
  ContinuousOn (uncurry k) (J ×ˢ univ) ∧ (∀ q ∈ J, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (k q)) ∧
    ContinuousOn (uncurry D) (J ×ˢ univ) ∧
    ∀ q ∈ J, ∀ x, HasDerivAt (fun p => k p x) (-(D q x)) q

/-- Signed heat transport on a covering family of isometric chart embeddings
gives transport for the actual density and height on their union. -/
theorem closedLine_kernel_transport_of_isometric_cover {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ)
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) {J : Set ℝ} (hJ : IsOpen J) (k : ℝ → M → ℝ)
    {ι : Type*} (n : ι → ℕ) (W : ι → Type*) [∀ i, TopologicalSpace (W i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (n i))) (W i)]
    [∀ i, IsManifold (𝓡 (n i)) ∞ (W i)] [∀ i, T2Space (W i)]
    (e : ∀ i, W i → M) (he : ∀ i, IsLocalDiffeomorph (𝓡 (n i)) (𝓡 d) ∞ (e i))
    (emb : ∀ i, IsOpenEmbedding (e i)) (cover : ∀ x : M, ∃ i, x ∈ range (e i))
    (loc : ∀ i, ClosedLineKernelTransport (localPullMetric g (e i) (he i)) (u ∘ e i) J
      (fun q => k q ∘ e i)) : ClosedLineKernelTransport g u J k := by
  have descend (f : ℝ × M → ℝ)
      (tested : ∀ i, ContinuousOn (f ∘ Prod.map id (e i)) (J ×ˢ univ)) :
      ContinuousOn f (J ×ˢ univ) := by
    rintro ⟨q,x⟩ ⟨hq,_⟩
    obtain ⟨i,p,rfl⟩ := cover x
    have ep : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (e i)) := IsOpenEmbedding.id.prodMap (emb i)
    apply ContinuousAt.continuousWithinAt
    exact ep.continuousAt_iff.mp ((tested i).continuousAt ((hJ.prod isOpen_univ).mem_nhds
      (show (q,p) ∈ J ×ˢ (univ : Set (W i)) from ⟨hq,mem_univ p⟩)))
  have smooth (q : ℝ) (hq : q ∈ J) : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (k q) := by
    intro x
    obtain ⟨i,p,rfl⟩ := cover x
    exact (he i p).contMDiffAt_of_comp ((loc i).2.1 q hq).contMDiffAt
  let D (q : ℝ) (x : M) := mvfderiv (𝓡 d) (k q) x (gradientFun g u x)
  have eqn (i : ι) (q : ℝ) (hq : q ∈ J) (x : W i) :
      mvfderiv (𝓡 (n i)) (k q ∘ e i) x
        (gradientFun (localPullMetric g (e i) (he i)) (u ∘ e i) x) = D q (e i x) := by
    rw [gradientFun_localPull g (e i) (he i) u x (hu.mdifferentiableAt (by simp)),
      mvfderiv_comp_apply x ((smooth q hq).mdifferentiableAt (by simp))
        ((he i).contMDiff.mdifferentiableAt (by simp)),
      ← (he i).mfderivToContinuousLinearEquiv_coe (by simp)]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, D]
  refine ⟨descend (uncurry k) (fun i => (loc i).1),smooth,descend (uncurry D) ?_,?_⟩
  · intro i
    apply (loc i).2.2.1.congr
    intro z hz
    exact (eqn i z.1 hz.1 z.2).symm
  · intro q hq x
    obtain ⟨i,p,rfl⟩ := cover x
    exact ((loc i).2.2.2 q hq p).congr_deriv (congrArg Neg.neg (eqn i q hq p))

end RicciFlow.VolumeDichotomy
