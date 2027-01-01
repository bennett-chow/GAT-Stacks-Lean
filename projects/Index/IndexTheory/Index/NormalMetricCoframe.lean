import IndexTheory.Index.LocalMetricFrame
import DifferentialGeometry.Geometry.Connection.NormalSection

/-! # Normal local metric frames and their intrinsic curvature first jet. -/

namespace IndexTheory.Index
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F B I]
  [IsContMDiffRiemannianBundle I ∞ F B] in
private theorem normal_coframe_cov_sum {ι : Type*}
    (cov : CovariantDerivative I F B) (s : Finset ι)
    (σ : ι → (y : M) → B y) {x : M}
    (hσ : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (σ i)) x) (hzero : ∀ i, cov (σ i) x = 0) :
    cov (fun y => ∑ i ∈ s, σ i y) x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cov.isCovariantDerivativeOnUniv.zero
  | @insert i s hi ih =>
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (fun y => ∑ j ∈ s, σ j y)) x :=
      MDifferentiableAt.sum_section fun j _ => hσ j
    have heq : (fun y => ∑ j ∈ insert i s, σ j y) =
        σ i + (fun y => ∑ j ∈ s, σ j y) := by
      funext y
      simp [Finset.sum_insert hi]
    rw [heq, cov.isCovariantDerivativeOnUniv.add (hσ i) hsum, hzero, ih, add_zero]

set_option maxHeartbeats 1200000 in
/-- Every prescribed metric coframe extends to a locally smooth orthonormal
coframe whose inverse frame sections have zero covariant derivative at the
chosen point. Smoothness is asserted only on the resulting neighborhood. -/
theorem exists_local_normal_coframe
    (cov : CovariantDerivative I F B) (hmetric : cov.IsMetricCompatible)
    (x : M) (q₀ : B x ≃ₗᵢ[ℝ] F) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ q : ∀ y, B y ≃ₗᵢ[ℝ] F,
      q x = q₀ ∧
      (∀ u : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, (q y).symm u⟩ : TotalSpace F B)) U) ∧
      ∀ u : F, cov (fun y => (q y).symm u) x = 0 := by
  classical
  let : ∀ y, FiniteDimensional ℝ (B y) := fun y => VectorBundle.finiteDimensional ℝ F B y
  let b := stdOrthonormalBasis ℝ F
  obtain ⟨U, hU, hxU, e, heON, heValue, heCov⟩ :=
    exists_orthonormal_normal_sections cov hmetric x
      (fun i => q₀.symm (b i))
      (q₀.symm.toLinearIsometry.orthonormal_comp_iff.mpr b.orthonormal)
  have hspan (y : M) (hy : y ∈ U) :
      ⊤ ≤ Submodule.span ℝ (range (fun i => e i y)) :=
    ((heON y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
      ((Fintype.card_fin _).trans (VectorBundle.finrank_eq ℝ F B y).symm)).ge
  let q : ∀ y, B y ≃ₗᵢ[ℝ] F := fun y =>
    if hy : y ∈ U then (OrthonormalBasis.mk (heON y hy) (hspan y hy)).repr.trans b.repr.symm
    else ((stdOrthonormalBasis ℝ (B y)).reindex
      (finCongr (VectorBundle.finrank_eq ℝ F B y))).repr.trans b.repr.symm
  have hq (y : M) (hy : y ∈ U) (u : F) :
      (q y).symm u = ∑ i, b.repr u i • e i y := by
    dsimp only [q]
    rw [dite_eq_left hy]
    change (OrthonormalBasis.mk (heON y hy) (hspan y hy)).repr.symm (b.repr u) = _
    rw [← (OrthonormalBasis.mk (heON y hy) (hspan y hy)).sum_repr_symm]
    simp only [OrthonormalBasis.coe_mk]
  have hsmooth (u : F) : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, ∑ i, b.repr u i • e i y⟩ : TotalSpace F B)) :=
    ContMDiff.sum_section fun i _ =>
      (contMDiff_const (c := b.repr u i)).smul_section (e i).contMDiff
  have hqsmooth (u : F) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace F B)) U :=
    (hsmooth u).contMDiffOn.congr (fun y hy => TotalSpace.mk_inj.mpr (hq y hy u))
  refine ⟨U, hU, hxU, q, ?_, hqsmooth, ?_⟩
  · have hsymm : (q x).symm = q₀.symm := by
      ext u
      rw [hq x hxU]
      simp only [heValue, ← map_smul, ← map_sum]
      exact congrArg q₀.symm (b.sum_repr u)
    exact congrArg (fun p : F ≃ₗᵢ[ℝ] B x => p.symm) hsymm
  · intro u
    have hloc : ∀ᶠ y in 𝓝 x, (q y).symm u = ∑ i, b.repr u i • e i y := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact hq y hy u
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hqsmooth u).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
      ((hsmooth u).mdifferentiableAt (by simp)) (by simp) hloc]
    apply normal_coframe_cov_sum cov Finset.univ (fun i y => b.repr u i • e i y)
    · intro i
      exact mdifferentiableAt_const.smul_section ((e i).contMDiff.mdifferentiableAt (by simp))
    · intro i
      rw [show (fun y => b.repr u i • e i y) =
          b.repr u i • (fun y => e i y) from rfl,
        cov.isCovariantDerivativeOnUniv.smul_const _ ((e i).contMDiff.mdifferentiableAt (by simp)),
        heCov, smul_zero]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A prescribed orthonormal coframe along any smooth parameterization extends
locally with smooth Cartan coefficients that vanish at the chosen parameter. -/
theorem exists_local_normal_parametrizedCartanFrame
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (hmetric : cov.IsMetricCompatible)
    {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, P) I ∞ f U) {x : P} (hx : x ∈ U)
    (q₀ : B (f x) ≃ₗᵢ[ℝ] F) :
    ∃ W : Set P, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F, q x = q₀ ∧
        (∀ u : F, ContMDiffOn 𝓘(ℝ, P) (I.prod 𝓘(ℝ, F)) ∞
          (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) W) ∧
        (∀ y ∈ W, ContDiffAt ℝ ∞ (parametrizedCartanFrameConnection cov q) y) ∧
        parametrizedCartanFrameConnection cov q x = 0 := by
  obtain ⟨O, hO, hxO, r, hrx, hr, hrzero⟩ := exists_local_normal_coframe cov hmetric (f x) q₀
  let W := U ∩ f ⁻¹' O
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU hO
  have hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, P) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (r (f y)).symm u⟩ : TotalSpace F B)) W := by
    intro u
    exact (hr u).comp (hf.mono inter_subset_left) (fun y hy => hy.2)
  refine ⟨W, hW, ⟨hx, hxO⟩, inter_subset_left, fun y => r (f y), hrx, hq,
    fun y hy => contDiffAt_parametrizedCartanFrameConnection cov hcov _ hW hq hy, ?_⟩
  ext X u
  rw [parametrizedCartanFrameConnection_of_baseFrame cov r
    (fun u => ((hr u).contMDiffAt (hO.mem_nhds hxO)).of_le (by simp))
    ((hf.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)), hrzero]
  simp

end
end IndexTheory.Index

namespace IndexTheory.Index
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- A prescribed genuine metric coframe extends locally with vanishing
Levi-Civita covariant derivative at its center. -/
theorem exists_local_normal_metricCoframe
    (g : SmoothRiemannianMetric I M) (x : M) (q₀ : MetricTangentCoframe g x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      q x = q₀ ∧
      (∀ u : E, ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U) ∧
      ∀ u : E, (LeviCivita g) (fun y => ((q y).toContinuousLinearEquiv g).symm u) x = 0 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @exists_local_normal_coframe E _ _ _ H _ I M _ _ _ _ E _ _ _
    (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (metricTangent_LeviCivita_isMetricCompatible g) x q₀

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Along any smooth parameterization, a prescribed metric coframe extends
locally with smooth actual Levi-Civita Cartan coefficients equal to zero at the
chosen parameter. -/
theorem exists_local_normal_metricParametrizedCartanFrame
    (g : SmoothRiemannianMetric I M) {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, P) I ∞ f U) {x : P} (hx : x ∈ U)
    (q₀ : MetricTangentCoframe g (f x)) :
    ∃ W : Set P, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ q : ∀ y, MetricTangentCoframe g (f y), q x = q₀ ∧
        (∀ u : E, ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
          (fun y => (⟨f y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) W) ∧
        (∀ y ∈ W, ContDiffAt ℝ ∞ (metricParametrizedCartanFrameConnection g q) y) ∧
        metricParametrizedCartanFrameConnection g q x = 0 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @exists_local_normal_parametrizedCartanFrame E _ _ _ H _ I M _ _ _ _ E _ _ _
    (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ P _ _ _ (LeviCivita g)
    (LeviCivita_isContMDiff g) (metricTangent_LeviCivita_isMetricCompatible g) f U hU hf x hx q₀

end
end IndexTheory.Index

namespace IndexTheory.Index
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

/-- In a normal local frame the antisymmetric first derivative of the actual
Cartan coefficients is precisely the pulled-back intrinsic curvature. -/
theorem parametrizedCartanFrame_firstJet_eq_riemannOp_of_zero
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {f : P → M} (q : ∀ y, B (f y) ≃ₗᵢ[ℝ] F) {U : Set P} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn 𝓘(ℝ, P) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, (q y).symm u⟩ : TotalSpace F B)) U)
    {x : P} (hx : x ∈ U) (hzero : parametrizedCartanFrameConnection cov q x = 0)
    (X Y : P) (u : F) :
    fderiv ℝ (parametrizedCartanFrameConnection cov q) x X Y u -
      fderiv ℝ (parametrizedCartanFrameConnection cov q) x Y X u =
      q x (riemannOp cov (f x)
        (mfderiv 𝓘(ℝ, P) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm X))
        (mfderiv 𝓘(ℝ, P) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, P)) x).symm Y))
        ((q x).symm u)) := by
  simpa [connectionFormCurvatureEnd, hzero] using
    parametrizedCartanFrameCurvature_eq_riemannOp cov (hcov := hcov) q hU hq hx X Y u

end
end IndexTheory.Index
