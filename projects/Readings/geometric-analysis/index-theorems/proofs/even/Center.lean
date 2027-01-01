import FrameArguments
import Skew
import CyclicBianchi

/-! Centered chart identities adapted from the four-dimensional proof in
IndexTheory.Geometry.AngularNumeratorOneDerivative. -/
set_option maxHeartbeats 2000000
noncomputable section

open Bundle Manifold Module Set Filter DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.EvenRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

private local instance : NormedAddCommGroup (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedSpace ℝ (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)

omit [T2Space M] in
private theorem sphere_projectionChart_fderiv
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) {y : SFiber}
    (hy : y ∈ (extChartAt SModel p).target)
    (hb : base ((extChartAt SModel p).symm y) ∈ (extChartAt I (base p)).source)
    (U : SFiber) :
    fderiv ℝ (projectionChart g p) y U =
      trivToE (I := I) (base p) (base ((extChartAt SModel p).symm y))
        (mfderiv SModel I (projection g) ((extChartAt SModel p).symm y)
          ((trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ
            ((extChartAt SModel p).symm y) U)) := by
  have h := DifferentialGeometry.Topology.Manifold.fderiv_fixed_chart_eq_trivialization_comp_mfderiv
    (projection g) p (base p) ((extChartAt SModel p).symm y)
    ((extChartAt SModel p).map_target hy) hb (projection g).contMDiff.continuous.continuousAt
  rw [(extChartAt SModel p).right_inv hy] at h
  exact congrArg (fun L : SFiber →L[ℝ] E => L U) h

omit [T2Space M] in
private theorem sphere_inverse_trivialization_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U : SFiber) :
    (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p U = U := by
  have h := (congrFun ((trivializationAt SFiber (TangentSpace SModel) p).symm_continuousLinearEquivAt_eq
    (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p)) U).symm
  exact h.trans (centeredChartTangentEquiv_symm_apply (I := SModel) p U)

private theorem sphere_theta_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U : SFiber) :
    tautologicalCovariantDerivativeChart g p (extChartAt SModel p p) U =
      tautologicalCovariantDerivative g p U := by
  have h := tautologicalCovariantDerivativeChart_apply g p (mem_extChartAt_target p) U
  have he : (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p U =
      mfderiv SModel SModel (extChartAt SModel p).symm (extChartAt SModel p p)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt SModel p p)).symm U) := by
    rw [TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using (mem_extChartAt_source (I := SModel) p)),
      ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    rfl
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)] at h
  erw [← he, sphere_inverse_trivialization_center] at h
  have ht : trivToE (I := I) (base p) (base p)
      (tautologicalCovariantDerivative g p U) = tautologicalCovariantDerivative g p U := by
    let W : TangentSpace I (base p) := tautologicalCovariantDerivative g p U
    change trivToE (I := I) (base p) (base p) W = W
    rw [trivToE_self_apply, centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
  exact h.trans ht

omit [T2Space M] in
private theorem sphere_projection_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U : SFiber) :
    fderiv ℝ (projectionChart g p) (extChartAt SModel p p) U =
      mfderiv SModel I (projection g) p U := by
  have h := sphere_projectionChart_fderiv g p (mem_extChartAt_target p)
    (by rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)];
        exact mem_extChartAt_source (base p)) U
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)] at h
  erw [sphere_inverse_trivialization_center] at h
  have ht : trivToE (I := I) (base p) (base p) (mfderiv SModel I (projection g) p U) =
      mfderiv SModel I (projection g) p U := by
    let W : TangentSpace I (base p) := mfderiv SModel I (projection g) p U
    change trivToE (I := I) (base p) (base p) W = W
    rw [trivToE_self_apply, centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
  exact h.trans ht

omit [T2Space M] in
private theorem sphere_section_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) :
    tautologicalSectionChart g p (extChartAt SModel p p) = vec p := by
  change trivToE (I := I) (base p) _ _ = _
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p), trivToE_self_apply,
    centeredChartTangentEquiv_apply, tangentSpaceModelContinuousLinearEquiv_apply]

open Equiv Equiv.Perm
variable {n : ℕ}

def projected (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (i : Fin (n+1)) : TangentSpace I (base p) :=
  mfderiv SModel I (projection g) p (X i)

def vertical (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (i : Fin (n+1)) : TangentSpace I (base p) :=
  tautologicalCovariantDerivative g p (X i)

def onNormal (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (a b : TangentSpace I (base p)) := riemannOp (LeviCivita g) (base p) a b (vec p)

theorem values_center (k : ℕ) (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (τ : Perm (Fin (n+1))) :
    values k g p (X ∘ τ) = frameArgs k (projected g p X) (vertical g p X) (vec p) τ := by
  funext i
  cases i using Fin.cases with
  | zero => exact sphere_section_center g p
  | succ i =>
    simp only [values,chartSlot,Fin.cons_succ,Function.comp_apply,frameArgs,
      Fin.val_succ,Nat.succ_ne_zero,ite_false,projected,vertical,sphere_projection_center,
      sphere_theta_center]
    rfl

/-- Separate the covariant derivative of the paired tensor from the derivative
of the tautological vector at the center of the chart. -/
theorem tensor_center (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (τ : Perm (Fin (n+1))) :
    tensorAndVector k g o p (X ∘ τ) =
    let P := projected g p X
    let W := vertical g p X
    let A := pairedVolume g o 1 k
    let v := frameArgs k P W (vec p) τ
    totalNabla0SFun (n+1) (LeviCivita g) A (base p) (Fin.cons (P (τ 0)) v) +
    A (base p) (Function.update v 0 (W (τ 0))) := by
  simp only [tensorAndVector,values_center,sphere_projection_center,sphere_theta_center]
  rfl

theorem curve_center (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (τ : Perm (Fin (n+1))) :
    curvatureSlots k g o p (X ∘ τ) =
    ∑ j : Fin n, if j.val < 2*k then 0 else
      pairedVolume g o 1 k (base p)
        (curveArgs k (projected g p X) (vertical g p X) (vec p) (onNormal g p) j.succ τ) := by
  unfold curvatureSlots
  apply Finset.sum_congr rfl
  intro j _
  rw [values_center]
  by_cases h : j.val < 2*k
  · rw [skewSlot,ite_eq_left h]
    erw [ite_eq_left h]
    exact (pairedVolume g o 1 k (base p)).map_coord_zero j.succ (Function.update_self _ _ _)
  rw [skewSlot,ite_eq_right h]
  erw [ite_eq_right h]
  rfl
end IndexTheory.EvenRank
