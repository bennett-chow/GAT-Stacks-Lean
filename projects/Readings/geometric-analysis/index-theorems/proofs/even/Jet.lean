import Mixed
import IndexTheory.Geometry.AngularNumeratorOneDerivative

/-! Differentiating the actual arbitrary-rank numerators in a centered chart.
This uses the coordinate method of IndexTheory.Geometry.AngularNumeratorOneDerivative. -/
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tangentConstInChart_center (x : M) (X : E) :
    tangentConstInChart (I := I) x X x = X := by
  have h := tangentConstInChart_self_continuousLinearMapAt (I := I) x (X : TangentSpace I x)
  change tangentConstInChart (I := I) x (trivToE (I := I) x x X) x = X at h
  have he : trivToE (I := I) x x X = X :=
    (trivToE_self_apply (I := I) x X).trans ((centeredChartTangentEquiv_apply x X).trans
      (tangentSpaceModelContinuousLinearEquiv_apply x X))
  rw [he] at h
  exact h

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_coefficients_center {n : ℕ}
    (T : Tensor0SField (I := I) (M := M) (n := ∞) n) (x : M) (v : Fin n → E) :
    tensor0SModelInChart n x (fun y => T y) (extChartAt I x x) v = T x v := by
  rw [tensor0SModelInChart_center_eq_tensor0SModelAt, tensor0SModelAt_apply]
  change T x (fun i => tangentConstInChart (I := I) x (v i) x) = T x v
  simp only [tangentConstInChart_center]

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

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_coefficients_trivialized {n : ℕ}
    (T : Tensor0SField (I := I) (M := M) (n := ∞) n)
    {a x : M} (hx : x ∈ (extChartAt I a).source) (v : Fin n → TangentSpace I x) :
    tensor0SModelInChart n a (fun y => T y) (extChartAt I a x)
      (fun i => trivToE (I := I) a x (v i)) = T x v := by
  have he : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using hx
  unfold tensor0SModelInChart
  rw [(extChartAt I a).left_inv hx, tensor0SModelAt_apply]
  congr 1
  funext i
  exact (trivializationAt E (TangentSpace I) a).symmL_continuousLinearMapAt he (v i)

omit [T2Space M] in
private theorem sphere_inverse_trivialization_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U : SFiber) :
    (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p U = U := by
  have h := (congrFun ((trivializationAt SFiber (TangentSpace SModel) p).symm_continuousLinearEquivAt_eq
    (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p)) U).symm
  exact h.trans (centeredChartTangentEquiv_symm_apply (I := SModel) p U)


variable {n : ℕ}

/-- The tensor before alternation, evaluated with fixed arguments in the chart. -/
def chartProduct (k : ℕ) (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (p : MetricUnitTangent g) (X : Fin n → SFiber) (y : SFiber) : ℝ :=
  let F := projectionChart g p
  let A := tensor0SModelInChart (n+1) (base p) (fun x => pairedVolume g o 1 k x) ∘ F
  A y (Fin.cons (tautologicalSectionChart g p y) (fun i => if i.val < 2*k
    then fderiv ℝ F y (X i) else tautologicalCovariantDerivativeChart g p y (X i)))

private theorem chartProduct_apply (k : ℕ)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (p : MetricUnitTangent g) {y : SFiber}
    (hy : y ∈ (extChartAt SModel p).target)
    (hb : base ((extChartAt SModel p).symm y) ∈ (extChartAt I (base p)).source)
    (X : Fin n → SFiber) :
    let q := (extChartAt SModel p).symm y
    let e := trivializationAt SFiber (TangentSpace SModel) p
    chartProduct k g o p X y = angularTensor k g o q (fun i => e.symmL ℝ q (X i)) := by
  let F := projectionChart g p
  let A := tensor0SModelInChart (n+1) (base p) (fun x => pairedVolume g o 1 k x) ∘ F
  let s := tautologicalSectionChart g p
  let η := tautologicalCovariantDerivativeChart g p
  let f := fderiv ℝ F
  let q := (extChartAt SModel p).symm y
  let e := trivializationAt SFiber (TangentSpace SModel) p
  have hq : q ∈ (chartAt SFiber p).source := by
    simpa only [extChartAt_source] using (extChartAt SModel p).map_target hy
  have hη (R : SFiber) : η y R = trivToE (I := I) (base p) (base q)
      (tautologicalCovariantDerivative g q (e.symmL ℝ q R)) := by
    have h := tautologicalCovariantDerivativeChart_apply g p hy R
    have he : e.symmL ℝ q R = mfderiv SModel SModel (extChartAt SModel p).symm y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm R) := by
      rw [TangentBundle.symmL_trivializationAt hq, ModelWithCorners.range_eq_univ,
        mfderivWithin_univ, (extChartAt SModel p).right_inv hy]
      rfl
    erw [← he] at h
    exact h
  have hf (R : SFiber) : f y R = trivToE (I := I) (base p) (base q)
      (mfderiv SModel I (projection g) q (e.symmL ℝ q R)) :=
    sphere_projectionChart_fderiv g p hy hb R

  let w : Fin (n+1) → TangentSpace I (base q) :=
    Fin.cons (vec q) (fun i : Fin n => if i.val < 2*k then
      mfderiv SModel I (projection g) q (e.symmL ℝ q (X i))
      else tautologicalCovariantDerivative g q (e.symmL ℝ q (X i)))
  have hv : Fin.cons (s y) (fun i : Fin n => if i.val < 2*k then f y (X i) else η y (X i)) =
      fun i => trivToE (I := I) (base p) (base q) (w i) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [w, Fin.cons_succ]
      by_cases hi : i.val < 2*k
      · erw [ite_eq_left hi, ite_eq_left hi]; exact hf (X i)
      · erw [ite_eq_right hi, ite_eq_right hi]; exact hη (X i)
  change A y (Fin.cons (s y) (fun i : Fin n => if i.val < 2*k then f y (X i) else η y (X i))) = _
  rw [hv]
  refine (tensor_coefficients_trivialized (pairedVolume g o 1 k) hb w).trans ?_
  apply congrArg (pairedVolume g o 1 k (base q))
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    dsimp only [w]
    erw [Fin.cons_succ, Fin.cons_succ]
    by_cases hi : i.val < 2*k
    · erw [ite_eq_left hi, ite_eq_left hi]; rfl
    · erw [ite_eq_right hi, ite_eq_right hi]; rfl

private def component (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (y : SFiber) :
    SFiber [⋀^Fin n]→L[ℝ] ℝ :=
  (trivializationAt (SFiber [⋀^Fin n]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin n) SFiber (TangentSpace SModel)
      ℝ (Bundle.Trivial (MetricUnitTangent g) ℝ)) p
      ⟨(extChartAt SModel p).symm y, numerator k g o ((extChartAt SModel p).symm y)⟩).2


private theorem component_eq (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin n → SFiber) :
    (fun y => component k g o p y X) =ᶠ[nhds (extChartAt SModel p p)]
      (fun y => (1 / (2^k : ℝ)) * ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • chartProduct k g o p (X ∘ σ) y) := by
  let q := (extChartAt SModel p).symm
  let z := extChartAt SModel p p
  have hq : q z = p := (extChartAt SModel p).left_inv (mem_extChartAt_source p)
  have hc : ContinuousAt q z := continuousAt_extChartAt_symm' (I := SModel) (mem_extChartAt_source p)
  have hb := ((projection g).contMDiff.continuous.continuousAt.comp hc).preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) (base p)).mem_nhds
      (by change base (q z) ∈ _; rw [hq]; exact mem_extChartAt_source (base p)))
  filter_upwards [(isOpen_extChartAt_target (I := SModel) p).mem_nhds
    (mem_extChartAt_target p), hb] with y hy hby

  let e := trivializationAt SFiber (TangentSpace SModel) p
  dsimp only [component]
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  change ((n.factorial : ℝ) / 2^k) * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ContinuousMultilinearMap.alternatization (angularTensor k g o (q y))
      (fun i => e.symmL ℝ (q y) (X i))) = _
  erw [ContinuousMultilinearMap.alternatization_apply_apply]
  rw [← mul_assoc, Fintype.card_perm, Fintype.card_fin]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl
    intro σ _
    rw [chartProduct_apply k g o p hy hby]
    rfl

private theorem numerator_exteriorDerivative_local (k : ℕ)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (p : MetricUnitTangent g) (X : Fin (n+1) → TangentSpace SModel p) :
    DifferentialForm.exteriorDerivative (numerator k g o) p X =
      extDeriv (component k g o p) (extChartAt SModel p p) X := by
  have h := congrArg (fun L : SFiber [⋀^Fin (n+1)]→L[ℝ] ℝ => L X)
    (DifferentialForm.exteriorDerivative_localRepresentation (numerator k g o)
      (mem_extChartAt_source p) BoundarylessManifold.isInteriorPoint)
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply] at h
  change DifferentialForm.exteriorDerivativeAtInterior (numerator k g o) p _
    (fun i => (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p (X i)) =
      extDeriv (component k g o p) (extChartAt SModel p p) X at h
  have hvec : (fun i => (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p (X i)) = X := by
    funext i
    exact sphere_inverse_trivialization_center g p (X i)
  rw [hvec] at h
  exact h



section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


omit [FiniteDimensional ℝ E] in
private theorem fderiv_covariant_multilinear_apply {n : ℕ}
    {A : V → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ}
    {W : Fin n → V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hW : ∀ i, DifferentiableAt ℝ (W i) x)
    (X : V) (C : E →L[ℝ] E)
    (N : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (hcov : ∀ v, fderiv ℝ A x X v = N v + ∑ i, A x (Function.update v i (C (v i)))) :
    fderiv ℝ (fun y => A y (fun i => W i y)) x X =
      N (fun i => W i x) + ∑ i, A x (Function.update (fun j => W j x) i
        (fderiv ℝ (W i) x X + C (W i x))) := by
  have hd := congrArg (fun L : V →L[ℝ] ℝ => L X)
    (hA.hasFDerivAt.continuousMultilinearMap_apply (fun i => (hW i).hasFDerivAt)).fderiv
  have hd' : fderiv ℝ (fun y => A y (fun i => W i y)) x X =
      fderiv ℝ A x X (fun i => W i x) +
        ∑ i, A x (Function.update (fun j => W j x) i (fderiv ℝ (W i) x X)) := by
    simpa using hd
  rw [hd', hcov, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(A x).map_update_add]
  ring

end
private theorem sphere_tensorCoefficients_covariant
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) (n := ∞) (n+1)) (p : MetricUnitTangent g) :
    let F := projectionChart g p
    let z := extChartAt SModel p p
    let A := tensor0SModelInChart (n+1) (base p) (fun y => T y) ∘ F
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    let N := fun U => (totalNabla0SFun (n+1) (LeviCivita g) T (base p)).curryLeft (fderiv ℝ F z U)
    DifferentiableAt ℝ A z ∧ ∀ U v,
      fderiv ℝ A z U v = N U v + ∑ i, A z (Function.update v i (C z U (v i))) := by
  intro F z A C N
  have hFz : F z = extChartAt I (base p) (base p) := by
    change extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p))) = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
  have hF := (contDiffAt_projectionChart_and_tautologicalSectionChart g p).1.differentiableAt (by simp)
  let A0 := tensor0SModelInChart (n+1) (base p) (fun y => T y)
  have hA0 : DifferentiableAt ℝ A0 (F z) := by
    rw [hFz]
    have h := tensor0SModelInChart_differentiableWithinAt_center_of_contMDiffAt
      (fun y => T y) (base p) T.contMDiff.contMDiffAt
    simpa only [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] using h
  refine ⟨hA0.comp z hF, ?_⟩
  intro U v
  have hd := tensor0SModelInChart_fderiv_leviCivita g T (base p) (fderiv ℝ F z U) v
  simp only [tangentConstInChart_center] at hd
  have hC (w : E) : C z U w =
      chartChristoffelContraction g (base p) (fderiv ℝ F z U) w (extChartAt I (base p) (base p)) := by
    change leviCivitaConnectionFormInChart g (base p) (F z) (fderiv ℝ F z U) w = _
    rw [hFz]
    exact leviCivitaConnectionFormInChart_apply g (base p) (mem_extChartAt_target (base p)) _ w
  have hh : fderiv ℝ A z U v = fderiv ℝ A0 (F z) (fderiv ℝ F z U) v := by
    rw [show A = A0 ∘ F from rfl, fderiv_comp z hA0 hF]
    rfl
  rw [hh, hFz, hd]
  change _ + _ = _ + _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change A0 (extChartAt I (base p) (base p)) _ = A0 (F z) _
  rw [hFz, hC]

/-- The n+1 vector slots whose contraction gives the unalternated summand. -/
def chartSlot (k : ℕ) (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) (X : Fin n → SFiber) (i : Fin (n+1)) (y : SFiber) : E :=
  (Fin.cons (tautologicalSectionChart g p y) (fun j => if j.val < 2*k
    then fderiv ℝ (projectionChart g p) y (X j)
    else tautologicalCovariantDerivativeChart g p y (X j)) : Fin (n+1) → E) i

/-- The covariant product rule before the Bianchi and skew-symmetry cancellations. -/
def productRule (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (U : SFiber) (X : Fin n → SFiber) : ℝ :=
  let z := extChartAt SModel p p
  let F := projectionChart g p
  let A := pairedVolume g o 1 k
  let N := (totalNabla0SFun (n+1) (LeviCivita g) A (base p)).curryLeft (fderiv ℝ F z U)
  let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
  let W := chartSlot k g p X
  N (fun i => W i z) + ∑ i, A (base p) (Function.update (fun j => W j z) i
    (fderiv ℝ (W i) z U + C z U (W i z)))

theorem chartProduct_derivative (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g) (X : Fin n → SFiber) :
    let z := extChartAt SModel p p
    DifferentiableAt ℝ (chartProduct k g o p X) z ∧ ∀ U,
    fderiv ℝ (chartProduct k g o p X) z U = productRule k g o p U X := by
  intro z
  let F := projectionChart g p
  let A0 := tensor0SModelInChart (n+1) (base p) (fun x => pairedVolume g o 1 k x) ∘ F
  let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
  let W := chartSlot k g p X
  let A := pairedVolume g o 1 k (base p)
  let N := fun U => (totalNabla0SFun (n+1) (LeviCivita g)
    (pairedVolume g o 1 k) (base p)).curryLeft (fderiv ℝ F z U)
  obtain ⟨hA,hcov⟩ := sphere_tensorCoefficients_covariant g (pairedVolume g o 1 k) p
  have hreg := contDiffAt_projectionChart_and_tautologicalSectionChart g p
  have hs := hreg.2.differentiableAt (by simp)
  have hη := differentiableAt_tautologicalCovariantDerivativeChart g p
  have hf : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hreg.1.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hAz (v : Fin (n+1) → E) : A0 z v = A v := by
    change tensor0SModelInChart (n+1) (base p) (fun x => pairedVolume g o 1 k x)
      (extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p)))) v = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
    exact tensor_coefficients_center (pairedVolume g o 1 k) (base p) v

  have hW (i : Fin (n+1)) : DifferentiableAt ℝ (W i) z := by
    cases i using Fin.cases with
    | zero => exact hs
    | succ j =>
      change DifferentiableAt ℝ (fun y => if j.val < 2*k then fderiv ℝ F y (X j)
        else tautologicalCovariantDerivativeChart g p y (X j)) z
      by_cases h : j.val < 2*k
      · simp only [h, ↓reduceIte]
        exact hf.clm_apply (differentiableAt_const _)
      · simp only [h, ↓reduceIte]
        exact hη.clm_apply (differentiableAt_const _)
  constructor
  · exact (hA.hasFDerivAt.continuousMultilinearMap_apply (fun i => (hW i).hasFDerivAt)).differentiableAt
  intro U
  change fderiv ℝ (fun y => A0 y (fun i => W i y)) z U = _
  rw [fderiv_covariant_multilinear_apply hA hW U (C z U) (N U) (hcov U)]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro i _
  exact hAz _

/-- Evaluation of dTₖ. For each omitted argument, alternate the covariant
product rule on the remaining list. No transgression assumption is used. -/
theorem numerator_derivative (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) :
    DifferentialForm.exteriorDerivative (numerator k g o) p X =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val • ((1 / (2^k : ℝ)) *
        ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
          productRule k g o p (X i) ((i.removeNth X) ∘ σ)) := by
  let z := extChartAt SModel p p
  have hB : DifferentiableAt ℝ (component k g o p) z :=
    ((DifferentialForm.localRep_contDiffOn (numerator k g o) p).contDiffAt
      ((isOpen_extChartAt_target (I := SModel) p).mem_nhds
        (mem_extChartAt_target p))).differentiableAt (by simp)
  erw [numerator_exteriorDerivative_local]
  erw [extDeriv_apply hB]
  apply Finset.sum_congr rfl
  intro i _
  let V : Fin n → SFiber := i.removeNth X
  let b (σ : Equiv.Perm (Fin n)) (y : SFiber) := Equiv.Perm.sign σ • chartProduct k g o p (V ∘ σ) y
  have hd (σ : Equiv.Perm (Fin n)) : DifferentiableAt ℝ (b σ) z := by
    have h := (chartProduct_derivative k g o p (V ∘ σ)).1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
    · simpa [b, hs, show z = extChartAt SModel p p from rfl] using h
    · simpa [b, hs, show z = extChartAt SModel p p from rfl] using h.neg
  have hb : DifferentiableAt ℝ (fun y => ∑ σ, b σ y) z :=
    DifferentiableAt.fun_sum (fun σ _ => hd σ)
  change (-1 : ℤ)^i.val • fderiv ℝ (fun y => component k g o p y V) z (X i) = _
  rw [(component_eq k g o p V).fderiv_eq, fderiv_const_mul hb,
    fderiv_fun_sum (fun σ _ => hd σ)]
  simp only [smul_apply, smul_eq_mul, sum_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  have hh := (chartProduct_derivative k g o p (V ∘ σ)).2 (X i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa [b, hs, z, V] using hh
  · simpa [b, hs, z, V] using congrArg Neg.neg hh

end IndexTheory.EvenRank
