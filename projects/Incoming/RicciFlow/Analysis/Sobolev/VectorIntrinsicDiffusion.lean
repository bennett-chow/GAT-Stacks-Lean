/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactFrameForcing
import RicciFlow.Analysis.Sobolev.MovingVectorSecondOrder
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleInner

/-! # Intrinsic diffusion and the actual compact first-order forcing -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The physical connection-Laplacian product identity for arbitrary smooth vector fields. -/
def vectorLaplacianInnerContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∀ x : M,
    laplacian (LeviCivita g) g (fun y => g.inner y (U y) (V y)) x =
      g.inner x (rawBundleConnLap g (LeviCivita g) U x) (V x) +
      2 * (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun U x).toLinearMap ((LeviCivita g).toFun V x).toLinearMap +
      g.inner x (U x) (rawBundleConnLap g (LeviCivita g) V x)

/-- The actual completed forcing has the intrinsic diffusion value on each compact smooth core. -/
def compactVectorIntrinsicDiffusionContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M),
    (∀ x, A.val x =
      -vectorReconstructionAt x (rawTensorConnLap g 1 0
        (fun y => (compactTangentTensorEquiv g Γ).toSection y) x) +
        ricciSharp g x (Γ.val x) + metricScalarAt g x • Γ.val x) →
    ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
      let TG := compactTangentTensorEquiv g Γ
      let TU := compactTangentTensorEquiv g U
      let B := (2 : ℝ) • vectorWeakConnectionCoreOutput g TG - compactTangentTensorEquiv g A
      let f := fun x => tensorInnerPointwise g 1 0 x (B.toFun x) (TU.toFun x) -
        2 * tensorInnerPointwise g 1 1 x ((covGrad g 1 0 TG).toFun x)
          ((covGrad g 1 0 TU).toFun x)
      let L := fun x => laplacian (LeviCivita g) g
        (fun y => g.inner y (Γ.val y) (U.val y)) x
      let R := fun x => g.inner x (Γ.val x)
        (rawBundleConnLap g (LeviCivita g) U.val x -
          ricciSharp g x (U.val x) - metricScalarAt g x • U.val x)
      (∀ x, L x + f x = R x) ∧
      let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
      F (smoothToTensorH1Compl g 1 0 ⟨TU⟩) =ᵐ[riemannianVolumeMeasure I M g]
        fun x => R x - L x

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma hom_pair_frame (g : SmoothRiemannianMetric I M) (x : M)
    (A B : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner A B =
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (A (smoothOrthoFrame g x i x)) (B (smoothOrthoFrame g x i x)) := by
  classical
  let b := smoothOrthoFrameBasis g x
  let gi : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => if i = j then 1 else 0
  have hinv : MetricInverseInBasis g x b gi := by
    intro i j
    have ho : ∀ k, g.inner x (b i) (b k) = if i = k then 1 else 0 := by
      intro k
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      simpa only [b, smoothOrthoFrameBasis_apply] using
        smoothOrthoFrame_orthonormal_at_center g x i k
    constructor <;> simpa [gi] using ho j
  change MetricFiberData.homFlatLinear (tangentMetricData g x).metric
    (tangentMetricData g x).metric A B = _
  rw [hom_inner_eq_basis g x b gi hinv]
  simp only [gi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b i = smoothOrthoFrame g x i x from smoothOrthoFrameBasis_apply g x i]
  rfl

open private sum_abstractHessian_smoothOrthoFrame_eq_laplacian from
  DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleInner

omit [SigmaCompactSpace M] in
private lemma physical_pair_hessian (g : SmoothRiemannianMetric I M)
    (u v X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    abstractHessian g (fun y => g.inner y (u y) (v y)) x (X x) (X x) =
      g.inner x
        ((LeviCivita g) (covApply (LeviCivita g) X u) x (X x) -
          (LeviCivita g) u x ((LeviCivita g) X x (X x))) (v x) +
      g.inner x ((LeviCivita g) u x (X x)) ((LeviCivita g) v x (X x)) +
      g.inner x ((LeviCivita g) u x (X x)) ((LeviCivita g) v x (X x)) +
      g.inner x (u x)
        ((LeviCivita g) (covApply (LeviCivita g) X v) x (X x) -
          (LeviCivita g) v x ((LeviCivita g) X x (X x))) := by
  let cov := LeviCivita g
  let : ContMDiffCovariantDerivative cov ∞ :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  let f := fun y => g.inner y (u y) (v y)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_g_inner_of_smooth_sections g u v
  let du : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨covApply cov X u, contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := cov) X.contMDiff (by simpa using u.contMDiff))⟩
  let dv : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨covApply cov X v, contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := cov) X.contMDiff (by simpa using v.contMDiff))⟩
  have htheta : MDiffAtCotangent (mvfderiv I f) x :=
    ((cotangentCov_mvfderiv_smooth hf) x).mdifferentiableAt (by simp)
  have hhess := cotangentCovAt_apply_of_diff cov htheta X.mdifferentiableAt X.mdifferentiableAt
  have hfirst : (fun y => mvfderiv I f y (X y)) =
      fun y => g.inner y (du y) (v y) + g.inner y (u y) (dv y) := by
    funext y
    exact (LeviCivita_isMetricCompatible g).apply u.mdifferentiableAt v.mdifferentiableAt (X y)
  have hleft := (LeviCivita_isMetricCompatible g).apply
    du.mdifferentiableAt v.mdifferentiableAt (X x)
  have hright := (LeviCivita_isMetricCompatible g).apply
    u.mdifferentiableAt dv.mdifferentiableAt (X x)
  have hbase := (LeviCivita_isMetricCompatible g).apply
    u.mdifferentiableAt v.mdifferentiableAt (cov X x (X x))
  change ((cotangentCov cov).toFun (mvfderiv I f) x (X x)) (X x) = _
  rw [cotangentCov_toFun, cotangentCovFun_apply, hhess]
  unfold cotangentScalar
  rw [hfirst]
  rw [mvfderiv_fun_add
    ((contMDiff_g_inner_of_smooth_sections g du v).mdifferentiableAt (by simp))
    ((contMDiff_g_inner_of_smooth_sections g u dv).mdifferentiableAt (by simp))]
  simp only [add_apply]
  erw [hleft, hright, hbase]
  dsimp only [f, du, dv, cov]
  simp only [ContMDiffSection.coeFn_mk, covApply_apply, map_sub, sub_apply]
  abel

omit [SigmaCompactSpace M] in
private theorem vector_laplacian_inner_aux (g : SmoothRiemannianMetric I M) :
    vectorLaplacianInnerContract g := by
  intro U V x
  classical
  have hf := contMDiff_g_inner_of_smooth_sections g U V
  rw [← sum_abstractHessian_smoothOrthoFrame_eq_laplacian g hf x
    (BoundarylessManifold.isInteriorPoint (I := I))]
  have hdir (i : Fin (Module.finrank ℝ E)) :=
    let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    physical_pair_hessian g U V ⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩ x
  dsimp only [ContMDiffSection.coeFn_mk] at hdir
  rw [Finset.sum_congr rfl (fun i _ => hdir i)]
  rw [hom_pair_frame, rawBundleConnLap_def, rawBundleConnLap_def]
  simp only [Finset.sum_add_distrib, map_sum, sum_apply, ContinuousLinearMap.coe_coe]
  ring

omit [SigmaCompactSpace M] in
/-- The scalar Laplacian of the physical vector pairing, with its actual mixed connection term. -/
theorem vector_laplacian_inner (g : SmoothRiemannianMetric I M) :
    vectorLaplacianInnerContract g := vector_laplacian_inner_aux g

open private vector_rough_reconstruction from RicciFlow.Analysis.Sobolev.MovingVectorSecondOrder
open private roughField rough_value from RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator
open private covariant_pair from RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz

omit [SigmaCompactSpace M] in
private lemma intrinsic_diffusion_point (g : SmoothRiemannianMetric I M)
  (Γ A U : compactlySupportedSmoothTangentSections (I := I) (M := M))
  (hA : ∀ x, A.val x =
    -vectorReconstructionAt x (rawTensorConnLap g 1 0
      (fun y => (compactTangentTensorEquiv g Γ).toSection y) x) +
      ricciSharp g x (Γ.val x) + metricScalarAt g x • Γ.val x) (x : M) :
    laplacian (LeviCivita g) g (fun y => g.inner y (Γ.val y) (U.val y)) x +
      (tensorInnerPointwise g 1 0 x
        (((2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
          compactTangentTensorEquiv g A).toFun x) ((compactTangentTensorEquiv g U).toFun x) -
        2 * tensorInnerPointwise g 1 1 x
          ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x)
          ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x)) =
      g.inner x (Γ.val x) (rawBundleConnLap g (LeviCivita g) U.val x -
        ricciSharp g x (U.val x) - metricScalarAt g x • U.val x) := by
  let L := roughField g Γ
  have hL : compactTangentTensorEquiv g L =
      vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) :=
    (compactTangentTensorEquiv g).apply_symm_apply _
  have ht : (2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
      compactTangentTensorEquiv g A = compactTangentTensorEquiv g ((2 : ℝ) • L - A) := by
    rw [← hL, map_sub, map_smul]
  rw [ht, covariant_pair]
  have hb : tensorInnerPointwise g 1 0 x
      ((compactTangentTensorEquiv g ((2 : ℝ) • L - A)).toFun x)
      ((compactTangentTensorEquiv g U).toFun x) =
      g.inner x (((2 : ℝ) • L - A).val x) (U.val x) :=
    tensorInnerPointwise_interiorProduct_zero g x (((2 : ℝ) • L - A).val x) (U.val x)
  rw [hb]
  have hLv : L.val x = -rawBundleConnLap g (LeviCivita g) Γ.val x := by
    rw [rough_value]
    exact congrArg Neg.neg (vector_rough_reconstruction g Γ.val x)
  have hAv : A.val x = -rawBundleConnLap g (LeviCivita g) Γ.val x +
      ricciSharp g x (Γ.val x) + metricScalarAt g x • Γ.val x := by
    have hr : -vectorReconstructionAt x (rawTensorConnLap g 1 0
        (fun y => (compactTangentTensorEquiv g Γ).toSection y) x) =
        -rawBundleConnLap g (LeviCivita g) Γ.val x :=
      congrArg Neg.neg (vector_rough_reconstruction g Γ.val x)
    exact (hA x).trans (by rw [hr])
  change _ + (g.inner x ((2 : ℝ) • L.val x - A.val x) (U.val x) - _) = _
  rw [hLv, hAv, vector_laplacian_inner g Γ.val U.val x]
  simp only [map_sub, map_smul, map_add, map_neg, sub_apply, smul_apply, add_apply,
    neg_apply, smul_eq_mul, inner_ricciSharp, inner_ricciSharp_right]
  rw [ricciTensor_symm g x (U.val x) (Γ.val x)]
  ring

/-- The actual first-order forcing cancels the unwanted differentiated test-field terms. -/
theorem compact_vector_intrinsic_diffusion (g : SmoothRiemannianMetric I M) :
    compactVectorIntrinsicDiffusionContract g := by
  intro Γ A hA U
  dsimp only
  have hpoint := intrinsic_diffusion_point g Γ A U hA
  refine ⟨hpoint, ?_⟩
  have hf := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.1
    (compactTangentTensorEquiv g U)
  filter_upwards [hf] with x hx
  exact hx.trans (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hpoint x)))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
