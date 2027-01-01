/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.ManifoldCoframeMatrix
import RicciFlow.Geometry.Metric.OrthonormalFrame.FrameCenter
import RicciFlow.Geometry.Manifold.WeightedPolar

/-! # Manifold covariant derivative bounds for weighted frame centers

The finite-direction and full-column sums below use the actual fiber norms
and the actual covariant derivative. The coordinate connection coefficient
is derived from metric compatibility and cancels by polar equivariance.
-/

noncomputable section
open Bundle Matrix Filter
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology
namespace CovariantDerivative
variable {n ι E : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace (EuclideanSpace ℝ n) V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle (EuclideanSpace ℝ n) V] [VectorBundle ℝ (EuclideanSpace ℝ n) V]
  [ContMDiffVectorBundle 1 (EuclideanSpace ℝ n) V I]
  [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ n) V]

/-- The sharp full derivative estimate for actual polar-corrected weighted
columns in a moving metric bundle. No bound on the reference connection
coefficients and no dimension or branch-count factor is needed. -/
theorem sqrt_sum_norm_covariantDerivative_manifoldWeightedPolar_le
    {cov : CovariantDerivative I (EuclideanSpace ℝ n) V}
    (hcov : cov.IsMetricCompatible)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) {x : M}
    (hq : ∀ z, ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm z⟩ : TotalSpace (EuclideanSpace ℝ n) V)) x)
    {w : ι → M → ℝ} {B : ι → M → Matrix n n ℝ}
    (hw : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (w i) x) (hB : ∀ i, MDifferentiableAt I 𝓘(ℝ, Matrix n n
      ℝ) (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ)
    {α : Type*} [Fintype α] (v : α → TangentSpace I x) :
    let Col (A : M → Matrix n n ℝ) (k : n) (y : M) :=
      (q y).symm (toEuclideanCLM (𝕜 := ℝ) (A y) (EuclideanSpace.single k 1))
    let P (y : M) := weightedPolarCenter (fun i => w i y) (fun i => B i y)
    Real.sqrt (∑ j, ∑ k, ‖cov (Col P k) x (v j)‖ ^ 2) ≤
      (1 - δ)⁻¹ * ((∑ i, w i x * Real.sqrt
        (∑ j, ∑ k, ‖cov (Col (B i) k) x (v j)‖ ^ 2)) +
        δ * ∑ i, Real.sqrt (∑ j, (mvfderiv I (w i) x (v j)) ^ 2)) := by
  dsimp only
  let S : M → Matrix n n ℝ := fun y => weightedMean (fun i => w i y) (fun i => B i y)
  have hM : IsUnit (S x) :=
    isUnit_weightedMean_of_cluster _ _ hw0 hs.self_of_nhds hR hδ hnear
  have hdM : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) S x := by
    have hh := MDifferentiableAt.sum (t := Finset.univ)
      (fun i _ => (hw i).smul (hB i))
    convert hh using 1
    ext y
    simp [S, weightedMean]
  have hdP : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ)
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x :=
    ((contDiffAt_polarFactor hM).differentiableAt (by simp)).comp_mdifferentiableAt hdM
  have heq (A : M → Matrix n n ℝ) (hA : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) A x) (X :
    TangentSpace I x) :
      (∑ k, ‖cov (fun y => (q y).symm
        (toEuclideanCLM (𝕜 := ℝ) (A y) (EuclideanSpace.single k 1))) x
          X‖ ^ 2) =
        (frobeniusNorm (mvfderiv I A x X + cov.manifoldCoframeCoefficientMatrix q x X * A x)) ^ 2
          := by
    rw [← cov.sqrt_sum_norm_covariantDerivative_manifoldMatrix_eq q hq hA X,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [heq _ hdP, heq _ (hB _)]
  exact sqrt_sum_sq_mvfderiv_weightedPolarCenter_add_skew_mul_le hw hB hw0 hs hR hδ hnear
    (fun j => cov.manifoldCoframeCoefficientMatrix q x (v j))
    (fun j => cov.manifoldCoframeCoefficientMatrix_transpose hcov q hq (v j)) v

private theorem toEuclideanCLM_orthogonalMatrix
    (A : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    toEuclideanCLM (𝕜 := ℝ) (LinearIsometryEquiv.orthogonalMatrix A) =
      (A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := by
  rw [LinearIsometryEquiv.orthogonalMatrix_eq_euclideanCLMEquiv_symm]
  exact (euclideanCLMEquiv (n := n)).apply_symm_apply _

/-- The full intrinsic derivative bound for the actual weighted frame center.
The reference and samples are C1 near the point; the weights need only be
differentiable there. All covariant derivatives and norms are in the given bundle. -/
theorem sqrt_sum_norm_covariantDerivative_manifoldWeightedFrameCenter_le
    {cov : CovariantDerivative I (EuclideanSpace ℝ n) V}
    (hcov : cov.IsMetricCompatible)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hq : ∀ z, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm z⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U)
    {b : ι → ∀ y, EuclideanSpace ℝ n ≃ₗᵢ[ℝ] V y}
    (hb : ∀ i z, ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, b i y z⟩ : TotalSpace (EuclideanSpace ℝ n) V)) U)
    {w : ι → M → ℝ} (hw : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (w i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    (R : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] V x) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm
      (LinearIsometryEquiv.orthogonalMatrix ((b i x).trans (q x)) -
        LinearIsometryEquiv.orthogonalMatrix (R.trans (q x))) ≤ δ)
    {α : Type*} [Fintype α] (v : α → TangentSpace I x) :
    let C (y : M) := LinearIsometryEquiv.weightedFrameCenter (q y).symm
      (fun i => w i y) (fun i => b i y)
    Real.sqrt (∑ j, ∑ k, ‖cov (fun y => C y (EuclideanSpace.single k 1)) x (v j)‖ ^ 2) ≤
      (1 - δ)⁻¹ * ((∑ i, w i x * Real.sqrt
        (∑ j, ∑ k, ‖cov (fun y => b i y (EuclideanSpace.single k 1)) x (v j)‖ ^ 2)) +
        δ * ∑ i, Real.sqrt (∑ j, (mvfderiv I (w i) x (v j)) ^ 2)) := by
  let B (i : ι) (y : M) := LinearIsometryEquiv.orthogonalMatrix ((b i y).trans (q y))
  let S (y : M) := weightedMean (fun i => w i y) (fun i => B i y)
  let P (y : M) := weightedPolarCenter (fun i => w i y) (fun i => B i y)
  let C (y : M) := LinearIsometryEquiv.weightedFrameCenter (q y).symm
    (fun i => w i y) (fun i => b i y)
  have hqx (z) := (hq z).contMDiffAt (hU.mem_nhds hx)
  have hdB (i : ι) : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) (B i) x := by
    have ht := LinearIsometryEquiv.contMDiffOn_coframe_transition
      (q := fun y => (b i y).symm) (r := q) (hb i) hq
    rw [Set.inter_self] at ht
    exact (((LinearIsometryEquiv.contMDiff_orthogonalMatrix (n := n)).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)).contMDiffAt.comp x
      (ht.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp)
  have hM : IsUnit (S x) := isUnit_weightedMean_of_cluster _ _ hw0 hs.self_of_nhds
    (LinearIsometryEquiv.orthogonalMatrix_mem (R.trans (q x))) hδ hnear
  have hdM : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) S x := by
    have hh := MDifferentiableAt.sum (t := Finset.univ)
      (fun i _ => (hw i).smul (hdB i))
    convert hh using 1
    ext y
    simp [S, weightedMean]
  have hdP : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) P x :=
    ((contDiffAt_polarFactor hM).differentiableAt (by simp)).comp_mdifferentiableAt hdM
  have hMu : ∀ᶠ y in 𝓝 x, IsUnit (S y) :=
    hdM.continuousAt (Units.isOpen.mem_nhds hM)
  have hsample (i : ι) (z : EuclideanSpace ℝ n) :
      (fun y => (q y).symm (toEuclideanCLM (𝕜 := ℝ) (B i y) z)) = fun y => b i y z := by
    funext y
    dsimp only [B]
    rw [toEuclideanCLM_orthogonalMatrix]
    exact (q y).symm_apply_apply _
  have hcenter (z : EuclideanSpace ℝ n) :
      ∀ᶠ y in 𝓝 x, C y z =
        (q y).symm (toEuclideanCLM (𝕜 := ℝ) (P y) z) := by
    filter_upwards [hMu] with y hy
    have hc := LinearIsometryEquiv.weightedFrameCenter_eq (q y).symm
      (fun i => w i y) (fun i => b i y) hy
    change C y = _ at hc
    rw [hc]
    change (q y).symm (LinearIsometryEquiv.weightedOrthogonalCenter
      (fun i => w i y) (fun i => (b i y).trans (q y)) z) =
      (q y).symm (toEuclideanCLM (𝕜 := ℝ)
        (weightedPolarCenter (fun i => w i y)
          (fun i => LinearIsometryEquiv.orthogonalMatrix ((b i y).trans (q y)))) z)
    rw [← LinearIsometryEquiv.orthogonalMatrix_weightedOrthogonalCenter
      (fun i => w i y) (fun i => (b i y).trans (q y)) hy,
      toEuclideanCLM_orthogonalMatrix]
    rfl
  have hcovcenter (z : EuclideanSpace ℝ n) :
      cov (fun y => C y z) x =
        cov (fun y => (q y).symm (toEuclideanCLM (𝕜 := ℝ) (P y) z)) x := by
    have hPz : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ n)
        (fun y => toEuclideanCLM (𝕜 := ℝ) (P y) z) x :=
      ((euclideanCLMEquiv (n := n)).toContinuousLinearMap.differentiableAt
        |>.comp_mdifferentiableAt hdP).clm_apply mdifferentiableAt_const
    have hraw : MDifferentiableAt I
        (I.prod 𝓘(ℝ, EuclideanSpace ℝ n))
        (fun y => (⟨y, (q y).symm (toEuclideanCLM (𝕜 := ℝ) (P y) z)⟩ :
          TotalSpace (EuclideanSpace ℝ n) V)) x :=
      ((ContinuousLinearMap.contMDiffAt_bundle_apply_of_pointwise
        (φ := fun y => (q y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        hqx).mdifferentiableAt (by simp)).comp x
          (mdifferentiableAt_id.prodMk hPz)
    have hct : (fun y => (⟨y, C y z⟩ : TotalSpace (EuclideanSpace ℝ n) V)) =ᶠ[𝓝 x]
        (fun y => ⟨y, (q y).symm (toEuclideanCLM (𝕜 := ℝ) (P y) z)⟩) :=
      (hcenter z).mono fun y hy => congrArg (TotalSpace.mk y) hy
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hraw.congr_of_eventuallyEq hct) hraw (Filter.univ_mem) (hcenter z)
  have hbound := cov.sqrt_sum_norm_covariantDerivative_manifoldWeightedPolar_le hcov q hqx
    hw hdB hw0 hs (LinearIsometryEquiv.orthogonalMatrix_mem (R.trans (q x))) hδ hnear v
  dsimp only at hbound ⊢
  change Real.sqrt (∑ j, ∑ k, ‖cov (fun y => C y (EuclideanSpace.single k 1)) x _‖ ^ 2) ≤ _
  simp_rw [hcovcenter, hsample] at *
  exact hbound

end CovariantDerivative
