/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal

/-! # Open embeddings locally preserving Riemannian length distance

Applying local Myers–Steenrod in both directions determines the dimension.
The forward map then preserves the metric tensor and is a local diffeomorphism.
-/
noncomputable section
open Set Filter Manifold Function DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry
variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The open metric embedding determines both the tangent dimension and the
smooth pullback of the metric, using intrinsic distances only locally. -/
theorem localDiffeomorph_and_metric_of_open_distance_embedding
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → N)
    (ho : Topology.IsOpenEmbedding f) (p : M)
    (hl : ∀ x, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    Module.finrank ℝ E = Module.finrank ℝ E' ∧ IsLocalDiffeomorph I J ∞ f ∧
      ∀ x (v w : TangentSpace I x),
        h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w := by
  classical
  let : Nonempty M := ⟨p⟩
  obtain ⟨V, hV, hdist⟩ := hl p
  have hback : ∀ a ∈ f '' V, ∀ b ∈ f '' V,
      riemannianEDistOf g (invFun f a) (invFun f b) = riemannianEDistOf h a b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [leftInverse_invFun ho.injective, leftInverse_invFun ho.injective]
    exact (hdist a ha b hb).symm
  have hr := le_antisymm (finrank_le_of_riemannianEDistOf_eq g h hV hdist)
    (finrank_le_of_riemannianEDistOf_eq h g (ho.isOpenMap.image_mem_nhds hV) hback)
  have hloc : ∀ x ∈ (univ : Set M), ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b := fun x _ => hl x
  refine ⟨hr, isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
    (isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq g h hr isOpen_univ hloc), ?_⟩
  intro x
  exact (contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq g h hloc).2 x (mem_univ x)

end RicciFlow.Geometry
