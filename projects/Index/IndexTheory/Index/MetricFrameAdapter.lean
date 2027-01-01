import DifferentialGeometry.Geometry.Connection.OrthonormalFrame
import IndexTheory.Index.ConnectionAdapter
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Metric moving-frame convention

The upstream coframe connection uses the principal coframe convention. Its
negative is the column-frame connection used by the signature and spin-c
plans: `∇eⱼ = ∑ᵢ eᵢ ωⁱⱼ`, so the covariant derivative is `d + ω`.
All assertions are local: `M` may be a frame domain and no global frame on the
original closed manifold is asserted.
-/

namespace IndexTheory.Index

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : M → Type*} [TopologicalSpace (TotalSpace E B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle E B] [VectorBundle ℝ E B] [ContMDiffVectorBundle 1 E B I]

/-- The column-frame connection is the negative of the upstream coframe form.
For the frame vectors `eⱼ = q⁻¹bⱼ`, its coefficients are `q(∇eⱼ)`. -/
def cartanFrameConnection (cov : CovariantDerivative I E B)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) (x : M) :
    TangentSpace I x →L[ℝ] E →L[ℝ] E :=
  -cov.coframeConnectionForm q x

/-- An explicit sign check against the actual covariant derivative of a frame
section, rather than a convention imposed on an arbitrary connection matrix. -/
theorem cartanFrameConnection_apply (cov : CovariantDerivative I E B)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    (X : TangentSpace I x) (u : E) :
    cartanFrameConnection cov q x X u = q x (cov (fun y => (q y).symm u) x X) := by
  rw [cartanFrameConnection, neg_apply, neg_apply,
    cov.coframeConnectionForm_apply q hq,
    cov.connector_mfderiv_section ((hq u).mdifferentiableAt (by simp)), neg_neg]

/-- Coordinates in this convention give the familiar `d + ω` formula. -/
theorem cartanFrame_covariantDerivative (cov : CovariantDerivative I E B)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    {s : ∀ y, B y}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, s y⟩ : TotalSpace E B)) x) (X : TangentSpace I x) :
    q x (cov s x X) = mvfderiv I (fun y => q y (s y)) x X +
      cartanFrameConnection cov q x X (q x (s x)) := by
  simpa only [cartanFrameConnection, neg_apply, sub_eq_add_neg] using
    cov.coframe_covariantDerivative q hq hs X

/-- Metric compatibility produces skew-adjoint column-frame coefficients. -/
theorem cartanFrameConnection_mem_skewAdjoint [IsContMDiffRiemannianBundle I 1 E B]
    {cov : CovariantDerivative I E B} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    (X : TangentSpace I x) :
    cartanFrameConnection cov q x X ∈ skewAdjoint.submodule ℝ (E →L[ℝ] E) := by
  exact (skewAdjoint.submodule ℝ (E →L[ℝ] E)).neg_mem
    (hcov.coframeConnectionForm_mem_skewAdjoint q hq X)

/-- The entrywise skew relation in any orthonormal model basis follows from
metric compatibility. -/
theorem cartanFrameConnection_inner_skew [IsContMDiffRiemannianBundle I 1 E B]
    {cov : CovariantDerivative I E B} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    (X : TangentSpace I x) (u v : E) :
    inner ℝ u (cartanFrameConnection cov q x X v) =
      -inner ℝ v (cartanFrameConnection cov q x X u) := by
  have h := cartanFrameConnection_mem_skewAdjoint hcov q hq X
  change star (cartanFrameConnection cov q x X) = -cartanFrameConnection cov q x X at h
  calc
    inner ℝ u (cartanFrameConnection cov q x X v) =
        inner ℝ (cartanFrameConnection cov q x X v) u := real_inner_comm _ _
    _ = inner ℝ v (star (cartanFrameConnection cov q x X) u) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = -inner ℝ v (cartanFrameConnection cov q x X u) := by
      rw [h, neg_apply, inner_neg_right]

/-- Curvature of a differentiable skew-adjoint local connection is skew-adjoint.
The derivative of the local skew relation is taken explicitly, and the
commutator term has the column-frame `dω + ω∧ω` sign. -/
theorem connectionFormCurvatureEnd_mem_skewAdjoint
    {A : V → V →L[ℝ] E →L[ℝ] E} {x : V}
    (hA : DifferentiableAt ℝ A x)
    (hskew : ∀ᶠ y in 𝓝 x, ∀ Z, A y Z ∈ skewAdjoint.submodule ℝ (E →L[ℝ] E))
    (X Y : V) :
    connectionFormCurvatureEnd A x X Y ∈ skewAdjoint.submodule ℝ (E →L[ℝ] E) := by
  have hzero := hskew.self_of_nhds
  have hd (U Z : V) : star (fderiv ℝ A x U Z) = -fderiv ℝ A x U Z := by
    have he : (fun y => star (A y Z)) =ᶠ[𝓝 x] (fun y => -A y Z) :=
      hskew.mono fun y hy => hy Z
    have hdiff := hA.hasFDerivAt.clm_apply (hasFDerivAt_const Z x)
    have hsame := (hdiff.star.congr_of_eventuallyEq he.symm).unique hdiff.neg
    have he' := congrArg (fun L : V →L[ℝ] E →L[ℝ] E => L U) hsame
    simpa only [ContinuousLinearMap.comp_apply, add_apply, zero_apply,
      map_zero, zero_add, ContinuousLinearMap.flip_apply, neg_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply] using he'
  change star (connectionFormCurvatureEnd A x X Y) = -connectionFormCurvatureEnd A x X Y
  change star (fderiv ℝ A x X Y - fderiv ℝ A x Y X + A x X * A x Y - A x Y * A x X) =
    -(fderiv ℝ A x X Y - fderiv ℝ A x Y X + A x X * A x Y - A x Y * A x X)
  rw [star_sub, star_add, star_sub, hd, hd, star_mul, star_mul,
    show star (A x X) = -A x X from hzero X,
    show star (A x Y) = -A x Y from hzero Y]
  simp only [neg_mul_neg]
  abel

section ModelFrame

variable [FiniteDimensional ℝ V]
  {C : V → Type*} [TopologicalSpace (TotalSpace E C)]
  [∀ x, NormedAddCommGroup (C x)] [∀ x, InnerProductSpace ℝ (C x)]
  [FiberBundle E C] [VectorBundle ℝ E C]
  [ContMDiffVectorBundle ∞ E C 𝓘(ℝ, V)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ E C]

/-- Actual column-frame coefficients as a model-space connection one-form. -/
def modelCartanFrameConnection (cov : CovariantDerivative 𝓘(ℝ, V) E C)
    (q : ∀ x, C x ≃ₗᵢ[ℝ] E) (x : V) : V →L[ℝ] E →L[ℝ] E :=
  (cartanFrameConnection cov q x).comp
    (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm.toContinuousLinearMap

/-- Smooth actual frames and a smooth connection produce smooth model
coefficients. This discharges the differentiability input to Cartan curvature.
-/
theorem contDiff_modelCartanFrameConnection
    (cov : CovariantDerivative 𝓘(ℝ, V) E C)
    (hcov : cov.ContMDiffCovariantDerivative ∞)
    (q : ∀ x, C x ≃ₗᵢ[ℝ] E)
    (hq : ∀ u : E, ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E C))) :
    ContDiff ℝ ∞ (modelCartanFrameConnection cov q) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hs : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun y : V => (⟨y, (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, V)) y).symm X⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (((cov.contMDiff_coframeConnectionForm hcov q hq).comp hs).neg).contMDiffAt

/-- The skew-curvature producer for a genuine smooth metric connection in a
smooth orthonormal frame. No curvature skewness hypothesis is supplied. -/
theorem modelCartanFrameCurvature_mem_skewAdjoint
    {cov : CovariantDerivative 𝓘(ℝ, V) E C}
    (hcov : cov.ContMDiffCovariantDerivative ∞) (hmetric : cov.IsMetricCompatible)
    (q : ∀ x, C x ≃ₗᵢ[ℝ] E)
    (hq : ∀ u : E, ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E C))) (x X Y : V) :
    connectionFormCurvatureEnd (modelCartanFrameConnection cov q) x X Y ∈
      skewAdjoint.submodule ℝ (E →L[ℝ] E) := by
  apply connectionFormCurvatureEnd_mem_skewAdjoint
    ((contDiff_modelCartanFrameConnection cov hcov q hq).differentiable
      (by simp)).differentiableAt
  exact Filter.Eventually.of_forall fun y Z =>
    cartanFrameConnection_mem_skewAdjoint hmetric q
      (fun u => (hq u y).of_le (by simp))
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) y).symm Z)

end ModelFrame

end
end IndexTheory.Index
