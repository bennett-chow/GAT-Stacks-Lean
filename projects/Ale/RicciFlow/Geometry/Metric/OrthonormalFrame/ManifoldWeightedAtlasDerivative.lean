/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.WeightedAtlas
import RicciFlow.Geometry.Metric.OrthonormalFrame.ManifoldWeightedDerivative

/-! # Quantitative manifold derivative of the actual weighted center atlas

The stored reference and anchor need not be smooth. A local smooth coframe
through the stored reference at the chosen point supplies coordinates; actual
reference independence identifies its center with the stored center atlas.
-/

noncomputable section
open Bundle Matrix Filter Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology
namespace FiberBundle.WeightedCoframeData
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace (EuclideanSpace ℝ n) V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle (EuclideanSpace ℝ n) V] [VectorBundle ℝ (EuclideanSpace ℝ n) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ n) V I]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ n) V]
  {ι : Type*} {β : ι → Type*} [∀ i, Fintype (β i)]

/-- Exact intrinsic center-atlas derivative bound with the original arbitrary
computing reference. Every derivative and fiber norm belongs to the given
bundle and connection; the radius is needed only at the chosen point. -/
theorem sqrt_sum_norm_covariantDerivative_centerAtlas_manifold_le
    (A : WeightedCoframeData I n V β)
    {cov : CovariantDerivative I (EuclideanSpace ℝ n) V}
    (hcov : cov.IsMetricCompatible) (i : ι) {x : M} (hx : x ∈ A.domain i)
    {α : Type*} [Fintype α] (v : α → TangentSpace I x) :
    Real.sqrt (∑ j, ∑ k, ‖cov
      (fun y => (A.centerAtlas.coframe i y).symm (EuclideanSpace.single k 1)) x (v j)‖ ^ 2) ≤
      (1 - A.radius i x)⁻¹ * ((∑ b, A.weight i b x * Real.sqrt
        (∑ j, ∑ k, ‖cov
          (fun y => (A.sample i b y).symm (EuclideanSpace.single k 1)) x (v j)‖ ^ 2)) +
        A.radius i x * ∑ b, Real.sqrt (∑ j, (mvfderiv I (A.weight i b) x (v j)) ^ 2)) := by
  obtain ⟨W, hW, hxW, q, hqx, hq⟩ :=
    LinearIsometryEquiv.exists_contMDiff_coframe (I := I) (n := ∞) x (A.reference i x)
  have hmean (y : M) (hy : y ∈ A.domain i) :
      IsUnit (weightedMean (fun b => A.weight i b y)
        (fun b => LinearIsometryEquiv.orthogonalMatrix ((q y).symm.trans (A.sample i b y)))) :=
    LinearIsometryEquiv.isUnit_weightedCoframeMean (A.reference i y) (q y) _ _
      (A.isUnit_mean i hy)
  have hqc (z : EuclideanSpace ℝ n) :=
    contMDiffOn_weightedCoframeCenter_symm_of_isUnit (A.isOpen_domain i) q
      (A.smooth_weight i) (A.smooth_sample i) hmean z
  have hc (z : EuclideanSpace ℝ n) :
      cov (fun y => (A.centerAtlas.coframe i y).symm z) x =
        cov (fun y => LinearIsometryEquiv.weightedFrameCenter (q y).symm
          (fun b => A.weight i b y) (fun b => (A.sample i b y).symm) z) x := by
    have hd := (hqc z).contMDiffAt ((A.isOpen_domain i).mem_nhds hx)
    have hd' : MDifferentiableAt I
        (I.prod 𝓘(ℝ, EuclideanSpace ℝ n))
        (fun y => (⟨y, LinearIsometryEquiv.weightedFrameCenter (q y).symm
          (fun b => A.weight i b y) (fun b => (A.sample i b y).symm) z⟩ :
            TotalSpace (EuclideanSpace ℝ n) V)) x := by
      simpa only [LinearIsometryEquiv.weightedFrameCenter, LinearIsometryEquiv.symm_symm]
        using hd.mdifferentiableAt (by simp)
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((A.centerAtlas.smooth i z).contMDiffAt
        ((A.isOpen_domain i).mem_nhds hx)).mdifferentiableAt (by simp)) hd' univ_mem
    filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy
    have he := LinearIsometryEquiv.weightedCoframeCenter_eq (A.reference i y) (q y)
      (fun b => A.weight i b y) (fun b => A.sample i b y) (A.isUnit_mean i hy)
    simpa only [centerAtlas, LinearIsometryEquiv.weightedFrameCenter,
      LinearIsometryEquiv.symm_symm] using congrArg (fun Q => Q.symm z) he.symm
  have hnear (b : β i) :
      frobeniusNorm
        (LinearIsometryEquiv.orthogonalMatrix ((A.sample i b x).symm.trans (q x)) -
          LinearIsometryEquiv.orthogonalMatrix ((A.anchor i x).symm.trans (q x))) ≤
        A.radius i x := by
    rw [hqx]
    have he (S : V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
        LinearIsometryEquiv.orthogonalMatrix (S.symm.trans (A.reference i x)) =
          (LinearIsometryEquiv.orthogonalMatrix ((A.reference i x).symm.trans S))ᵀ := by
      rw [← LinearIsometryEquiv.orthogonalMatrix_symm]
      rfl
    rw [he, he, ← transpose_sub, frobeniusNorm_transpose]
    exact A.cluster i x hx b
  have hbound := cov.sqrt_sum_norm_covariantDerivative_manifoldWeightedFrameCenter_le hcov q
    ((A.isOpen_domain i).inter hW) ⟨hx, hxW⟩
    (fun z => ((hq z).mono inter_subset_right).of_le (by simp))
    (b := fun b y => (A.sample i b y).symm)
    (fun b z => ((A.smooth_sample i b z).mono inter_subset_left).of_le (by simp))
    (fun b => ((A.smooth_weight i b).contMDiffAt
      ((A.isOpen_domain i).mem_nhds hx)).mdifferentiableAt (by simp))
    (A.weight_nonneg i x hx)
    (Filter.mem_of_superset ((A.isOpen_domain i).mem_nhds hx) (A.weight_sum i))
    (A.anchor i x).symm (A.radius_lt_one i x hx) hnear v
  dsimp only at hbound ⊢
  simp_rw [hc]
  exact hbound

end FiberBundle.WeightedCoframeData
