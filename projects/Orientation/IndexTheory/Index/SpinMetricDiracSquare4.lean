import IndexTheory.Index.SpinCartanDiracSquare4
import IndexTheory.Index.LocalMetricFrame

/-!
# The spin Dirac square in an actual metric moving frame

The frame and its column connection are produced by the chosen Riemannian
metric and its Levi-Civita connection. All statements are local on a vector
domain; no global spinor bundle or index theorem is asserted here.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature TwoFormRepresentation4
open scoped Manifold ContDiff Topology
open IndexTheory.CurvatureCoordinates4 (Coefficients matrix scalar)
set_option maxHeartbeats 1000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The actual tangent basis supplied by a metric-orthonormal coframe. -/
def metricCoframeBasis4 (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    {x : E4} (q : MetricTangentCoframe g x) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (q.toContinuousLinearEquiv g).symm.toLinearEquiv

@[simp] theorem metricCoframeBasis4_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4) {x : E4}
    (q : MetricTangentCoframe g x) (i : Fin 4) :
    metricCoframeBasis4 g q i =
      (q.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1) := by
  simp [metricCoframeBasis4, EuclideanSpace.basisFun_apply]

/-- Orthonormality is for the selected metric `g`, not for the coordinate norm. -/
theorem metricCoframeBasis4_orthonormal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4) {x : E4}
    (q : MetricTangentCoframe g x) (i j : Fin 4) :
    g.inner x (metricCoframeBasis4 g q i) (metricCoframeBasis4 g q j) =
      if i = j then 1 else 0 := by
  rw [metricCoframeBasis4_apply, metricCoframeBasis4_apply,
    MetricTangentCoframe.inner_symm_continuousLinearEquiv]
  simp [EuclideanSpace.inner_single_left]

/-- Moving-frame vector fields in the ordinary coordinate tangent model. -/
def metricFrameDirections4 (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) (x : E4) (i : Fin 4) : E4 :=
  tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E4)) x (metricCoframeBasis4 g (q x) i)

@[simp] theorem metricFrameDirections4_tangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) (x : E4) (i : Fin 4) :
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E4)) x).symm
      (metricFrameDirections4 g q x i) = metricCoframeBasis4 g (q x) i := by
  simp [metricFrameDirections4]

/-- Local smoothness of the actual metric frame gives smooth coordinate
directions. There is no smooth-extension requirement outside its open domain. -/
theorem contDiffAt_metricFrameDirections4
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) {U : Set E4} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E4) E4)) U)
    {x : E4} (hx : x ∈ U) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => metricFrameDirections4 g q y i) x := by
  have h := (hq (EuclideanSpace.single i 1)).contMDiffAt (hU.mem_nhds hx)
  simpa only [metricFrameDirections4, metricCoframeBasis4_apply,
    tangentSpaceModelContinuousLinearEquiv_apply] using
      contMDiffAt_vectorSpace_iff_contDiffAt.mp h

@[simp] theorem metricCoframeBasis4_repr
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4) {x : E4}
    (q : MetricTangentCoframe g x) (v : TangentSpace 𝓘(ℝ, E4) x) (i : Fin 4) :
    (metricCoframeBasis4 g q).repr v i = (q.toContinuousLinearEquiv g v) i := rfl

private theorem tangentCurvature_pairs (c : Coefficients) (p a : Fin 6) :
    SignatureCurvature4.tangentCurvature c (pairFirst p) (pairSecond p)
      (pairFirst a) (pairSecond a) = matrix c a p := by
  fin_cases p <;> fin_cases a <;>
    simp [SignatureCurvature4.tangentCurvature, SignatureCurvature4.curvatureTensor,
      skewMatrix, pairFirst, pairSecond]

/-- The curvature of the actual metric-frame connection has precisely the
twenty metric curvature coefficients used in the spin contraction theorem. -/
theorem metricFrame_rotationCurvature
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) {U : Set E4} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E4) E4)) U)
    {x : E4} (hx : x ∈ U) (p a : Fin 6) :
    rotationCoefficients
      (connectionFormCurvatureEnd (metricParametrizedCartanFrameConnection g (f := id) q)
        x (metricFrameDirections4 g q x (pairFirst p))
          (metricFrameDirections4 g q x (pairSecond p))) a =
      matrix (MetricSignatureCurvature4.coefficients g x (metricCoframeBasis4 g (q x))) a p := by
  simp only [rotationCoefficients, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, realEndMatrix]
  rw [metricModelCartanFrameCurvature_eq_riemannOp g q hU hq hx,
    metricFrameDirections4_tangent, metricFrameDirections4_tangent]
  have hm := congrArg (fun T : Matrix (Fin 4) (Fin 4) ℝ => T (pairFirst a) (pairSecond a))
    (MetricSignatureCurvature4.tangentCurvature_coefficients_eq_toMatrix
      g x (metricCoframeBasis4 g (q x)) (metricCoframeBasis4_orthonormal g (q x))
        (pairFirst p) (pairSecond p))
  rw [tangentCurvature_pairs, LinearMap.toMatrix_apply,
    metricCoframeBasis4_repr] at hm
  simpa only [metricCoframeBasis4_apply, ContinuousLinearMap.coe_coe] using hm.symm

/-- The genuine first Cartan equation in the shared four-frame contract. -/
theorem metricFrame_CartanTorsionFreeAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) {x : E4}
    (hq : ∀ u : E4, ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E4) E4)) x) :
    CartanTorsionFreeAt (metricParametrizedCartanFrameConnection g (f := id) q)
      (metricFrameDirections4 g q) x := by
  intro i j
  have h := metricModelFrame_torsionFree_matrix
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q hq i j
  simpa only [frameTangentDerivative, metricFrameDirections4, metricCoframeBasis4_apply,
    metricModelFrame, ContinuousLinearEquiv.trans_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, realEndMatrix] using h

/-- The actual local spin connection induced by the metric and a determinant
connection one-form. A unitary connection additionally requires imaginary `α`. -/
def metricSpinConnection4 (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) (α : E4 → E4 →L[ℝ] ℂ) :=
  tangentSpinConnection (metricParametrizedCartanFrameConnection g (f := id) q) α

/-- The spin Dirac expression in a genuine orthonormal metric moving frame. -/
def metricFrameDirac4 (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) (α : E4 → E4 →L[ℝ] ℂ)
    (s : E4 → SpinorFiber) : E4 → SpinorFiber :=
  localFrameDirac (metricSpinConnection4 g q α) (metricFrameDirections4 g q) s

/-- The negative metric trace of the local spin connection Hessian. -/
def metricSpinConnectionLaplacian4 (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) (α : E4 → E4 →L[ℝ] ℂ)
    (s : E4 → SpinorFiber) : E4 → SpinorFiber :=
  frameConnectionLaplacian (metricParametrizedCartanFrameConnection g (f := id) q)
    (metricSpinConnection4 g q α) (metricFrameDirections4 g q) s

/-- The heat-operator potential convention gives the usual positive scalar
and determinant-curvature terms in the Dirac square. -/
theorem matrixAction_neg_diracPotential (s : ℝ) (F : Fin 6 → ℂ) (ψ : SpinorFiber) :
    matrixAction (-diracPotential s F) ψ =
      ((s : ℂ) / 4) • ψ + (1 / 2 : ℂ) • matrixAction (twoFormClifford F) ψ := by
  simp only [diracPotential, neg_add, ← neg_smul, neg_div, neg_neg,
    matrixAction_add, add_apply, matrixAction_complex_smul, matrixAction_one]

/-- The local spin Dirac square for the actual Levi-Civita connection.
The only regularity inputs are local smoothness of the metric coframe,
differentiability of the determinant connection, and a twice differentiable
spinor section. Curvature, skewness, and zero torsion are derived. -/
theorem metricFrameDirac4_sq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) {U : Set E4} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E4) E4)) U)
    {x : E4} (hx : x ∈ U) {α : E4 → E4 →L[ℝ] ℂ}
    (hα : DifferentiableAt ℝ α x) {s : E4 → SpinorFiber} (hs : ContDiffAt ℝ 2 s x) :
    metricFrameDirac4 g q α (metricFrameDirac4 g q α s) x =
      metricSpinConnectionLaplacian4 g q α s x +
        matrixAction (-diracPotential (metricScalarAt g x)
          (determinantCurvatureCoordinates α (metricFrameDirections4 g q) x)) (s x) := by
  have hqAt (u : E4) := ((hq u).contMDiffAt (hU.mem_nhds hx)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h := tangentSpinConnection_diracSquare_cartan
    ((contDiffAt_metricParametrizedCartanFrameConnection g q hU hq hx).differentiableAt
      (by simp)) hα hs
    (fun i => (contDiffAt_metricFrameDirections4 g q hU hq hx i).differentiableAt (by simp))
    (metricParametrizedCartanFrameConnection_mem_skewAdjoint g q hqAt)
    (metricFrame_CartanTorsionFreeAt g q hqAt)
    (MetricSignatureCurvature4.coefficients g x (metricCoframeBasis4 g (q x)))
    (fun a p => metricFrame_rotationCurvature g q hU hq hx p a)
  rw [MetricSignatureCurvature4.scalar_coefficients g x (metricCoframeBasis4 g (q x))
    (metricCoframeBasis4_orthonormal g (q x))] at h
  exact h

/-- The same genuine metric formula with its two curvature terms displayed.
The rough Laplacian here is the negative metric trace of the Hessian; its
identification with an `L²` formal adjoint is a separate global step. -/
theorem metricFrameDirac4_sq_expanded
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4)
    (q : ∀ y, MetricTangentCoframe g y) {U : Set E4} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
        TangentBundle 𝓘(ℝ, E4) E4)) U)
    {x : E4} (hx : x ∈ U) {α : E4 → E4 →L[ℝ] ℂ}
    (hα : DifferentiableAt ℝ α x) {s : E4 → SpinorFiber} (hs : ContDiffAt ℝ 2 s x) :
    metricFrameDirac4 g q α (metricFrameDirac4 g q α s) x =
      metricSpinConnectionLaplacian4 g q α s x +
        ((metricScalarAt g x : ℂ) / 4) • s x + (1 / 2 : ℂ) •
          matrixAction (twoFormClifford
            (determinantCurvatureCoordinates α (metricFrameDirections4 g q) x)) (s x) := by
  rw [metricFrameDirac4_sq g q hU hq hx hα hs, matrixAction_neg_diracPotential, add_assoc]

/-- Every point admits a genuine local metric frame in which the spin Dirac
square has scalar term `s/4` and determinant-curvature term `c(dα)/2`.
The coframe is constructed from the existing smooth metric-frame theorem. -/
theorem exists_local_metricFrameDirac4_sq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E4) E4) (x : E4) :
    ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      ∀ y ∈ U, ∀ (α : E4 → E4 →L[ℝ] ℂ), DifferentiableAt ℝ α y →
        ∀ (s : E4 → SpinorFiber), ContDiffAt ℝ 2 s y →
          metricFrameDirac4 g q α (metricFrameDirac4 g q α s) y =
            metricSpinConnectionLaplacian4 g q α s y +
              matrixAction (-diracPotential (metricScalarAt g y)
                (determinantCurvatureCoordinates α (metricFrameDirections4 g q) y)) (s y) := by
  obtain ⟨U, hU, hx, _, q, _, hq, _⟩ :=
    exists_local_metricParametrizedCartanFrame g (f := id) isOpen_univ
      contMDiffOn_id (Set.mem_univ x) (defaultMetricTangentCoframe g x)
  exact ⟨U, hU, hx, q, fun y hy α hα s hs => metricFrameDirac4_sq g q hU hq hy hα hs⟩

end
end IndexTheory.Index.Spin4
