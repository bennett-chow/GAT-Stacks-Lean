import Continuation.SignatureOrientedParamExistence.Existence
import Continuation.SignatureOrientedSimplex.Diffeomorph
import Continuation.SignatureParameterDerivative.Sign

/-! Inverse coordinates, image sets, derivatives and orientation signs of positive affine charts. -/
noncomputable section
open Set Bundle Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.DeRham.OrientedBallParam.IsAffineInChart

section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {m : ℕ} {o : ManifoldOrientation I M (m + 1)}
    {ψ : OrientedBallParam m o} {p : M} {A : (Fin (m + 1) → ℝ) ≃L[ℝ] E}
    (h : ψ.IsAffineInChart p A)
include h

/-- The parametrization is the inverse preferred chart applied to the indicated affine map. -/
theorem parameter_eq (y : Fin (m + 1) → ℝ) (hy : y ∈ ψ.domain) :
    ψ.toFun y = (extChartAt I p).symm (A y + extChartAt I p p) := by
  rw [← h.coordinate_eq y hy, (extChartAt I p).left_inv (h.mapsTo_source hy)]

/-- The actual inverse parameter subtracts the chart center and applies the inverse linear map. -/
theorem inverse_eq (x : ψ.imageOpens) :
    (ψ.diffeomorph.symm x : Fin (m + 1) → ℝ) = A.symm (extChartAt I p x - extChartAt I p p) := by
  have hc := h.coordinate_eq _ (ψ.diffeomorph.symm x).property
  rw [ψ.toFun_diffeomorph_symm] at hc
  rw [hc, add_sub_cancel_right, A.symm_apply_apply]

/-- The preferred-chart image of any parameter subset, including a ball containing a support. -/
theorem image_eq {s : Set (Fin (m + 1) → ℝ)} (hs : s ⊆ ψ.domain) :
    extChartAt I p '' (ψ.toFun '' s) = (fun y => A y + extChartAt I p p) '' s := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (h.coordinate_eq y (hs hy)).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, h.coordinate_eq y (hs hy)⟩

/-- The ordinary derivative of the parameter-to-preferred-chart map is constant on its domain. -/
theorem hasFDerivAt_coordinate (y : Fin (m + 1) → ℝ) (hy : y ∈ ψ.domain) :
    HasFDerivAt (extChartAt I p ∘ ψ.toFun) A.toContinuousLinearMap y := by
  apply (A.hasFDerivAt.add_const (extChartAt I p p)).congr_of_eventuallyEq
  filter_upwards [ψ.isOpen_domain.mem_nhds hy] with z hz
  exact h.coordinate_eq z hz

end General

section Four
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₄" => Fin 4 → ℝ
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "K₄" => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
    {o : ManifoldOrientation I₄ M 4} {ψ : OrientedBallParam 3 o} {p : M} {A : P₄ ≃L[ℝ] E₄}
    (h : ψ.IsAffineInChart p A)
include h

/-- Reparametrizing on the Euclidean model gives the genuine constant Jacobian for Haar measure. -/
theorem hasFDerivAt_euclideanCoordinate (z : E₄) (hz : K₄ z ∈ ψ.domain) :
    HasFDerivAt (fun w => extChartAt I₄ p (ψ.toFun (K₄ w)))
      ((K₄).trans A).toContinuousLinearMap z := by
  let K : E₄ ≃L[ℝ] P₄ := K₄
  exact (h.hasFDerivAt_coordinate (K z) hz).comp z K.hasFDerivAt

open Classical in
/-- Relative to the Pi basis, the signed Jacobian of the affine map has the prescribed sign
throughout the parameter domain. -/
theorem determinant_sign (y : P₄) (hy : y ∈ ψ.domain) :
    (SignType.sign (LinearMap.det (A.trans K₄).toLinearMap) : ℤ) =
      if o.inChart p (ψ.toFun y) (by
        simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source]
          using h.mapsTo_source hy) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
      then 1 else -1 := by
  let K : E₄ ≃L[ℝ] P₄ := K₄
  have hx : ψ.toFun y ∈ (chartAt E₄ p).source := by
    simpa only [extChartAt_source] using h.mapsTo_source hy
  have hd : HasFDerivAt (fun z => K (chartAt E₄ p (ψ.toFun z)))
      (A.trans K).toContinuousLinearMap y :=
    K.hasFDerivAt.comp y (h.hasFDerivAt_coordinate y hy)
  have hs := SpinCIndex.IntegralTangentChartOrientation4.parameterChart_det_sign o ψ p y hy hx
  rw [hd.fderiv] at hs
  exact hs

open Classical in
/-- In Euclidean coordinates the unsigned Jacobian multiplied by the given chart orientation
is the signed determinant of the affine change of variables. -/
theorem signed_abs_det (z : E₄) (hz : K₄ z ∈ ψ.domain) :
    (if o.inChart p (ψ.toFun (K₄ z)) (by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source]
        using h.mapsTo_source hz) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
      then (1 : ℝ) else -1) * |LinearMap.det ((K₄).trans A).toLinearMap| =
        LinearMap.det ((K₄).trans A).toLinearMap := by
  classical
  let K : E₄ ≃L[ℝ] P₄ := K₄
  have he : (K.trans A).toLinearMap =
      K.symm.toLinearMap ∘ₗ (A.trans K).toLinearMap ∘ₗ K.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact (K.symm_apply_apply _).symm
  have hd : LinearMap.det (K.trans A).toLinearMap = LinearMap.det (A.trans K).toLinearMap :=
    (congrArg LinearMap.det he).trans (LinearMap.det_conj _ K.symm.toLinearEquiv)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  let a := o.inChart p (ψ.toFun (K z)) (by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using h.mapsTo_source hz)
  have hs := congrArg (fun j : ℤ => (j : ℝ)) (h.determinant_sign (K z) hz)
  change (if a = b then (1 : ℝ) else -1) * |LinearMap.det (K.trans A).toLinearMap| = _
  change (((SignType.sign (LinearMap.det (A.trans K).toLinearMap) : ℤ) : ℝ)) =
    ((if a = b then (1 : ℤ) else -1 : ℤ) : ℝ) at hs
  simp only [SignType.intCast_cast, Int.cast_ite, Int.cast_one, Int.cast_neg] at hs
  rw [hd, ← hs, sign_mul_abs]

end Four
end IndexTheory.DeRham.OrientedBallParam.IsAffineInChart
