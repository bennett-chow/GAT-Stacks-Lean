/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.WeightedCenter
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.Smooth

/-! # Weighted polar centers of orthonormal coframes

A reference coframe converts the samples to the existing orthogonal Lie group.
Two-sided polar equivariance proves that the output is independent of this
reference whenever the actual weighted mean is invertible. Smooth local
coframes give smooth sections of the pinned orthonormal-frame bundle.
-/

noncomputable section
open Bundle Function Manifold Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff

namespace LinearIsometryEquiv
variable {n ι V : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reference coframe is used only to compute the polar correction. -/
def weightedCoframeCenter (q : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (w : ι → ℝ)
    (B : ι → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
  q.trans (weightedOrthogonalCenter w (fun i => q.symm.trans (B i)))

/-- A change of reference coframe leaves the center unchanged on its natural
invertible-mean locus. The new reference has no regularity assumption. -/
theorem weightedCoframeCenter_eq (q r : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (w : ι → ℝ)
    (B : ι → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans (B i))))) :
    weightedCoframeCenter r w B = weightedCoframeCenter q w B := by
  let T := r.symm.trans q
  have hB : (fun i => r.symm.trans (B i)) =
      (fun i => 1 * (q.symm.trans (B i)) * T) := by
    funext i
    apply LinearIsometryEquiv.ext
    intro v
    simp only [one_mul, coe_mul, Function.comp_apply, trans_apply, T, symm_apply_apply]
  unfold weightedCoframeCenter
  rw [hB, weightedOrthogonalCenter_mul_mul w _ hM, one_mul]
  apply LinearIsometryEquiv.ext
  intro v
  simp only [trans_apply, coe_mul, Function.comp_apply, T, symm_apply_apply]

/-- Invertibility of the weighted coordinate mean does not depend on the coframe. -/
theorem isUnit_weightedCoframeMean (q r : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (w : ι → ℝ)
    (B : ι → V ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hM : IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans (B i))))) :
    IsUnit (Matrix.weightedMean w (fun i => orthogonalMatrix (r.symm.trans (B i)))) := by
  have he (i : ι) : r.symm.trans (B i) = (q.symm.trans (B i)) * (r.symm.trans q) := by
    apply LinearIsometryEquiv.ext
    intro v
    simp only [coe_mul, Function.comp_apply, trans_apply, symm_apply_apply]
  simp_rw [he, orthogonalMatrix_mul]
  rw [Matrix.weightedMean, show (∑ i, w i •
      (orthogonalMatrix (q.symm.trans (B i)) * orthogonalMatrix (r.symm.trans q))) =
      Matrix.weightedMean w (fun i => orthogonalMatrix (q.symm.trans (B i))) *
        orthogonalMatrix (r.symm.trans q) by
      simp only [Matrix.weightedMean, Finset.sum_mul, Matrix.smul_mul]]
  exact hM.mul (Unitary.isUnit_coe
    (U := Matrix.orthogonalLinearIsometryEquiv.symm (r.symm.trans q)))

end LinearIsometryEquiv

namespace FiberBundle
variable {n ι B : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [TopologicalSpace B]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ n) V)]
  [FiberBundle (EuclideanSpace ℝ n) V] [VectorBundle ℝ (EuclideanSpace ℝ n) V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H B]
  [IsManifold I ∞ B] [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ n) V I]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ n) V]

omit [IsManifold I ∞ B] [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ n) V I] in
/-- Smoothness of the inverse images under the locally constructed center.
These are actual smooth vector-bundle sections, not just smooth matrix entries. -/
theorem contMDiffOn_weightedCoframeCenter_symm {U : Set B} (hU : IsOpen U)
    {q : ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n}
    {w : ι → B → ℝ} {S : ι → ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n}
    (hq : ∀ v : EuclideanSpace ℝ n, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
      (fun x => (⟨x, (q x).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U)
    (hw : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (w i) U)
    (hS : ∀ i v, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
      (fun x => (⟨x, (S i x).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U)
    (hM : ∀ x ∈ U, IsUnit (Matrix.weightedMean (fun i => w i x)
      (fun i => LinearIsometryEquiv.orthogonalMatrix ((q x).symm.trans (S i x)))))
    (v : EuclideanSpace ℝ n) :
    ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
      (fun x => (⟨x, (LinearIsometryEquiv.weightedCoframeCenter (q x)
        (fun i => w i x) (fun i => S i x)).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U := by
  let C x := LinearIsometryEquiv.weightedOrthogonalCenter (fun i => w i x)
    (fun i => (q x).symm.trans (S i x))
  have hC : ContMDiffOn I
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) ∞ C U := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply LinearIsometryEquiv.contMDiffAt_weightedOrthogonalCenter
    · exact fun i => (hw i).contMDiffAt (hU.mem_nhds hx)
    · intro i
      have ht := LinearIsometryEquiv.contMDiffOn_coframe_transition hq (hS i)
      rw [inter_self] at ht
      exact ht.contMDiffAt (hU.mem_nhds hx)
    · exact hM x hx
  have hCv : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ n) ∞
      (fun x => (C x).symm v) U :=
    (LinearIsometryEquiv.contMDiffOn_iff.mp hC.inv).clm_apply contMDiffOn_const
  have hqv := ContinuousLinearMap.contMDiffOn_bundle_apply_of_pointwise
    (φ := fun x => (q x).symm.toContinuousLinearEquiv.toContinuousLinearMap) hq
  exact hqv.comp (contMDiffOn_id.prodMk hCv) (fun x hx => ⟨hx, mem_univ _⟩)

omit [IsManifold I ∞ B] in
/-- Even an arbitrary, possibly nonsmooth reference coframe gives smooth inverse
images of the center: reference independence permits smooth local coframes. -/
theorem contMDiffOn_weightedCoframeCenter_symm_of_isUnit {U : Set B} (hU : IsOpen U)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    {w : ι → B → ℝ} {S : ι → ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n}
    (hw : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (w i) U)
    (hS : ∀ i v, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
      (fun x => (⟨x, (S i x).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U)
    (hM : ∀ x ∈ U, IsUnit (Matrix.weightedMean (fun i => w i x)
      (fun i => LinearIsometryEquiv.orthogonalMatrix ((q x).symm.trans (S i x)))))
    (v : EuclideanSpace ℝ n) :
    ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
      (fun x => (⟨x, (LinearIsometryEquiv.weightedCoframeCenter (q x)
        (fun i => w i x) (fun i => S i x)).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U := by
  intro x hx
  obtain ⟨W, hW, hxW, r, _, hr⟩ :=
    LinearIsometryEquiv.exists_contMDiff_coframe (I := I) (n := ∞) x (q x)
  have hc := contMDiffOn_weightedCoframeCenter_symm (hU.inter hW)
    (fun a => (hr a).mono inter_subset_right)
    (fun i => (hw i).mono inter_subset_left)
    (fun i a => (hS i a).mono inter_subset_left)
    (fun y hy => LinearIsometryEquiv.isUnit_weightedCoframeMean (q y) (r y)
      _ _ (hM y hy.1)) v
  apply ContMDiffAt.contMDiffWithinAt
  apply (hc.contMDiffAt ((hU.inter hW).mem_nhds ⟨hx, hxW⟩)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [LinearIsometryEquiv.weightedCoframeCenter_eq (q y) (r y) _ _ (hM y hy)]

/-- The reference-independent center is a smooth section of the actual pinned
orthonormal-frame bundle. No regularity of the computing reference is assumed. -/
theorem contMDiffOn_weightedCoframeCenter {U : Set B} (hU : IsOpen U)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    {w : ι → B → ℝ} {S : ι → ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n}
    (hw : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (w i) U)
    (hS : ∀ i v, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
      (fun x => (⟨x, (S i x).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U)
    (hM : ∀ x ∈ U, IsUnit (Matrix.weightedMean (fun i => w i x)
      (fun i => LinearIsometryEquiv.orthogonalMatrix ((q x).symm.trans (S i x))))) :
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ n) V :=
      IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
    let := (orthonormalFramePrebundle (F := EuclideanSpace ℝ n) V).totalSpaceTopology
    let := orthonormalFrameChartedSpace (F := EuclideanSpace ℝ n) V I ∞
    ContMDiffOn I
      (I.prod 𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))) ∞
      (fun x => (⟨x, LinearIsometryEquiv.weightedCoframeCenter (q x)
        (fun i => w i x) (fun i => S i x)⟩ :
        TotalSpace (EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
          (fun y => V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n))) U := by
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ n) V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  let := (orthonormalFramePrebundle (F := EuclideanSpace ℝ n) V).totalSpaceTopology
  let := orthonormalFrameChartedSpace (F := EuclideanSpace ℝ n) V I ∞
  exact contMDiffOn_orthonormalFrame_of_symm V I ∞
    (contMDiffOn_weightedCoframeCenter_symm_of_isUnit hU q hw hS hM)

/-- A smooth normalized nonnegative clustered family produces a smooth center
section. Neither the computing reference, the cluster anchor, nor the radius
function needs to be smooth. Invertibility is proved from the cluster bound. -/
theorem contMDiffOn_weightedCoframeCenter_of_cluster {U : Set B} (hU : IsOpen U)
    (q R : ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    {w : ι → B → ℝ} {S : ι → ∀ x, V x ≃ₗᵢ[ℝ] EuclideanSpace ℝ n} {δ : B → ℝ}
    (hw : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (w i) U)
    (hS : ∀ i v, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) ∞
      (fun x => (⟨x, (S i x).symm v⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U)
    (hw0 : ∀ x ∈ U, ∀ i, 0 ≤ w i x) (hws : ∀ x ∈ U, ∑ i, w i x = 1)
    (hδ : ∀ x ∈ U, δ x < 1)
    (hnear : ∀ x ∈ U, ∀ i, Matrix.frobeniusNorm
      (LinearIsometryEquiv.orthogonalMatrix ((q x).symm.trans (S i x)) -
        LinearIsometryEquiv.orthogonalMatrix ((q x).symm.trans (R x))) ≤ δ x) :
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ n) V :=
      IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
    let := (orthonormalFramePrebundle (F := EuclideanSpace ℝ n) V).totalSpaceTopology
    let := orthonormalFrameChartedSpace (F := EuclideanSpace ℝ n) V I ∞
    ContMDiffOn I
      (I.prod 𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))) ∞
      (fun x => (⟨x, LinearIsometryEquiv.weightedCoframeCenter (q x)
        (fun i => w i x) (fun i => S i x)⟩ :
        TotalSpace (EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
          (fun y => V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n))) U := by
  apply contMDiffOn_weightedCoframeCenter hU q hw hS
  intro x hx
  exact Matrix.isUnit_weightedMean_of_cluster _ _ (hw0 x hx) (hws x hx)
    (LinearIsometryEquiv.orthogonalMatrix_mem ((q x).symm.trans (R x)))
    (hδ x hx) (hnear x hx)

end FiberBundle
