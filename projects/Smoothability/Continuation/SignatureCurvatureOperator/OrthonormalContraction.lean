import Continuation.SignatureCurvatureOperator.Endomorphism
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Orthonormal contraction formula for the original continuous curvature endomorphism. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Curvature
open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (y : M) : NormedAddCommGroup (TangentSpace I y) :=
  tangentSpaceNormedAddCommGroup y
private local instance (y : M) : NormedSpace ℝ (TangentSpace I y) :=
  tangentSpaceNormedSpace y

private noncomputable local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private def curvatureOperatorSlotEquiv {Idx : Type*} :
    (Fin 4 → Idx) ≃ Idx × Idx × (Fin 2 → Idx) where
  toFun s := (s 0, s 1, ![s 2, s 3])
  invFun p := ![p.1, p.2.1, p.2.2 0, p.2.2 1]
  left_inv s := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨i, j, tail⟩
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp
    · funext q
      fin_cases q <;> simp

private theorem sum_curvatureOperatorSlotEquiv
    {Idx : Type*} [Fintype Idx]
    (f : (Fin 4 → Idx) → Real) :
    ∑ slots : Fin 4 → Idx, f slots =
      ∑ i : Idx, ∑ j : Idx, ∑ tail : Fin 2 → Idx,
        f ![i, j, tail 0, tail 1] := by
  classical
  have h := Equiv.sum_comp (curvatureOperatorSlotEquiv (Idx := Idx))
    (fun p => f (curvatureOperatorSlotEquiv.symm p))
  simp only [Equiv.symm_apply_apply] at h
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

private theorem curvatureOperatorPairingAt_eq_sum_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A a b =
      -(1 / 2 : Real) * ∑ i : Idx, ∑ j : Idx,
        ∑ tail : Fin 2 → Idx,
          (A : Tensor0SSpace 4 I x)
              ![basis i, basis j, basis (tail 0), basis (tail 1)] *
            a ![basis i, basis j] *
            b ![basis (tail 0), basis (tail 1)] := by
  rw [curvatureOperatorPairingAt,
    inner0S_eq_sum_orthonormalBasis g x 4 basis horth,
    sum_curvatureOperatorSlotEquiv]
  refine congrArg (fun z => -(1 / 2 : Real) * z) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun tail _ => ?_
  rw [Tensor0SSpace.product_apply]
  let v : Fin 4 → TangentSpace I x :=
    fun q => basis (![i, j, tail 0, tail 1] q)
  change (A : Tensor0SSpace 4 I x) v *
      (twoFormTensorAt (I := I) a (v ∘ Fin.castAdd 2) *
        twoFormTensorAt (I := I) b (v ∘ Fin.natAdd 2)) = _
  have hv : v = ![basis i, basis j, basis (tail 0), basis (tail 1)] := by
    funext q
    fin_cases q <;> rfl
  rw [hv]
  change (A : Tensor0SSpace 4 I x)
      ![basis i, basis j, basis (tail 0), basis (tail 1)] *
      (a ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.castAdd 2) *
        b ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.natAdd 2)) = _
  have hfirst :
      ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.castAdd 2) =
        ![basis i, basis j] := by
    funext q
    fin_cases q <;> rfl
  have hlast :
      ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.natAdd 2) =
        ![basis (tail 0), basis (tail 1)] := by
    funext q
    fin_cases q <;> rfl
  rw [hfirst, hlast]
  ring

private def contractedTensorInBasis {ι : Type*} [Fintype ι]
    {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (A : Tensor0SSpace 4 I x) (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    Tensor0SSpace 2 I x :=
  (-1 / 2 : ℝ) • ∑ i, ∑ j, a ![b i, b j] •
    ((tensor0SSpaceFiberContinuousLinearEquiv 4 x A).curryLeft (b i)).curryLeft (b j)

omit [FiniteDimensional ℝ E] in
private theorem contractedTensorInBasis_apply {ι : Type*} [Fintype ι]
    {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (A : Tensor0SSpace 4 I x) (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 2 → TangentSpace I x) :
    contractedTensorInBasis b A a v =
      (-1 / 2 : ℝ) * ∑ i, ∑ j, A ![b i, b j, v 0, v 1] * a ![b i, b j] := by
  change ((-1 / 2 : ℝ) • ∑ i, ∑ j, a ![b i, b j] •
    ((tensor0SSpaceFiberContinuousLinearEquiv 4 x A).curryLeft (b i)).curryLeft (b j)) v = _
  simp only [_root_.smul_apply, _root_.sum_apply,
    ContinuousMultilinearMap.curryLeft_apply, smul_eq_mul,
    tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hv : Fin.cons (b i) (Fin.cons (b j) v) = ![b i, b j, v 0, v 1] := by
    ext q
    fin_cases q <;> rfl
  rw [hv, mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem contractedTensorInBasis_skew {ι : Type*} [Fintype ι]
    {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (v w : TangentSpace I x) :
    contractedTensorInBasis b A a ![v,w] = -contractedTensorInBasis b A a ![w,v] := by
  have hskew (i j : ι) : (A : Tensor0SSpace 4 I x) ![b i,b j,v,w] =
      -(A : Tensor0SSpace 4 I x) ![b i,b j,w,v] := by
    have he (u v w z : TangentSpace I x) : vec4 u v w z = ![u,v,w,z] := by
      ext q
      fin_cases q <;> rfl
    simpa only [tensor04StandardAt, he] using
      (mem_algebraicCurvatureTensorSubmodule.mp A.property).anti_last (b i) (b j) v w
  simp only [contractedTensorInBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hskew, neg_mul, Finset.sum_neg_distrib, mul_neg]

private def contractedFormInBasis {ι : Type*} [Fintype ι]
    {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.mk
    (tensor0SSpaceFiberContinuousLinearEquiv 2 x (contractedTensorInBasis b A a))
    (by
      intro v i j hv hij
      have h01 : v 0 = v 1 := by
        fin_cases i <;> fin_cases j <;> simp_all
      have hs := contractedTensorInBasis_skew b A a (v 0) (v 1)
      rw [h01] at hs
      have hvect : v = ![v 0,v 1] := by
        ext q
        fin_cases q <;> rfl
      change contractedTensorInBasis b A a v = 0
      rw [hvect,h01]
      linarith)

private theorem contractedFormInBasis_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a c : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner (contractedFormInBasis b A a) c =
      curvatureOperatorPairingAt g x A a c := by
  rw [twoFormMetricData_inner, inner0S_eq_sum_orthonormalBasis g x 2 b hb,
    curvatureOperatorPairingAt_eq_sum_orthonormal g x b hb]
  change (∑ t : Fin 2 → ι, contractedTensorInBasis b A a (fun q => b (t q)) *
    c (fun q => b (t q))) = _
  simp_rw [contractedTensorInBasis_apply]
  have hc (t : Fin 2 → ι) : (fun q => b (t q)) = ![b (t 0),b (t 1)] := by
    ext q
    fin_cases q <;> rfl
  simp_rw [hc, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- The original curvature endomorphism is minus one half the ordered contraction in any
orthonormal basis. No curvature operator or normalization identity is assumed. -/
theorem curvatureOperatorEndomorphismAt_apply_orthonormal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (v w : TangentSpace I x) :
    curvatureOperatorEndomorphismAt g x A a ![v,w] =
      (-1 / 2 : ℝ) * ∑ i, ∑ j, (A : Tensor0SSpace 4 I x) ![b i,b j,v,w] *
        a ![b i,b j] := by
  have heq : curvatureOperatorEndomorphismAt g x A a = contractedFormInBasis b A a := by
    apply (twoFormMetricData g x).flat.injective
    ext c
    change (twoFormMetricData g x).inner (curvatureOperatorEndomorphismAt g x A a) c =
      (twoFormMetricData g x).inner (contractedFormInBasis b A a) c
    rw [twoFormMetricData_inner_curvatureOperatorEndomorphismAt,
      contractedFormInBasis_pairing g x b hb]
  rw [heq]
  exact contractedTensorInBasis_apply b A a ![v,w]

theorem curvatureOperatorEndomorphismAt_elementaryCovector_apply
    {n : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (i j : Fin n) (v w : TangentSpace I x) :
    curvatureOperatorEndomorphismAt (I := I) g x A
      (ContinuousAlternatingMap.elementaryCovector basis.cDualBasis ![i,j]) ![v,w] =
      -(A : Tensor0SSpace 4 I x) ![basis i,basis j,v,w] := by
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x basis horth A]
  have hbeta (p q : Fin n) :
      ContinuousAlternatingMap.elementaryCovector basis.cDualBasis ![i, j]
        ![basis p, basis q] =
        (if i = p then 1 else 0) * (if j = q then 1 else 0) -
          (if i = q then 1 else 0) * (if j = p then 1 else 0) := by
    rw [ContinuousAlternatingMap.elementaryCovector_apply, Matrix.det_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Module.Basis.cDualBasis_apply_self]
  simp only [hbeta, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_const_zero,
    Finset.mem_univ, ite_true]
  have hfirst := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp A.property).1
    (basis i) (basis j) v w
  have hvec (a b c d : TangentSpace I x) :
      tensor04StandardAt (A : Tensor0SSpace 4 I x) a b c d =
        (A : Tensor0SSpace 4 I x) ![a,b,c,d] := by
    unfold tensor04StandardAt
    congr 1
    funext q
    fin_cases q <;> rfl
  simp only [hvec] at hfirst
  linarith

end DifferentialGeometry.Geometry.Curvature
