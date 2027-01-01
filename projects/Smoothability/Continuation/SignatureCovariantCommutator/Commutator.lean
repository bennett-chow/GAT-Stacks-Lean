import Continuation.SignatureCovariantTensor.All
import Continuation.SignatureCurvatureAction.All
import Continuation.SignatureCovariantCommutator.SlotAlgebra
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-! Ricci commutation for the actual original total covariant tensor derivative. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.SlotAlgebra
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.TensorMultilinear
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem eval_smooth {s : ℕ} (A : Tensor0SField ∞ s (I := I) (M := M))
    (V : Fin s → (p : M) → TangentSpace I p)
    (hV : ∀ a, ContMDiff I I.tangent ∞ (T% (V a))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun p => A p (fun a => V a p)) := by
  intro p
  exact contMDiffAt_section_apply (fun p => A p) (A.contMDiff p) V (fun a => hV a p)

private theorem derivative_eval {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (V : Fin s → (p : M) → TangentSpace I p) {x : M}
    (hV : ∀ a, MDifferentiableAt I I.tangent (T% (V a)) x)
    (X : TangentSpace I x) :
    mvfderiv I (fun p => A p (fun a => V a p)) x X =
      totalNabla0SFun s cov A x (Fin.cons X (fun a => V a x)) +
        ∑ a, A x (Function.update (fun b => V b x) a (cov (V a) x X)) := by
  rw [totalNabla0SFun_apply_differentiable_slots s cov A V hV X]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem derivative_sum {ι : Type*} (t : Finset ι) (f : ι → M → ℝ)
    {x : M} (X : TangentSpace I x)
    (hf : ∀ i ∈ t, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) x) :
    mvfderiv I (fun p => ∑ i ∈ t, f i p) x X = ∑ i ∈ t, mvfderiv I (f i) x X := by
  have h := (HasMFDerivAt.sum (fun i hi => (hf i hi).hasMFDerivAt)).mfderiv
  have heq : (fun p => ∑ i ∈ t, f i p) = ∑ i ∈ t, f i := by
    funext p
    exact (Finset.sum_apply p t f).symm
  rw [heq]
  unfold mvfderiv
  rw [h]
  let d : ι → TangentSpace I x →L[ℝ] ℝ := fun i => by
    exact mfderiv I 𝓘(ℝ, ℝ) (f i) x
  change (∑ i ∈ t, d i) X = ∑ i ∈ t, d i X
  exact _root_.sum_apply _ _ _

private theorem second_eval {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (X Y : (p : M) → TangentSpace I p)
    (V : Fin s → (p : M) → TangentSpace I p)
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hV : ∀ a, ContMDiff I I.tangent ∞ (T% (V a))) (x : M) :
    let B := totalNabla0S s cov A (totalNabla0S_regularity s cov hcov A)
    let CY := fun a p => cov (V a) p (Y p)
    let CX := fun a p => cov (V a) p (X p)
    totalNabla0SFun (s + 1) cov B x (Fin.cons (X x) (Fin.cons (Y x) (fun a => V a x))) =
      mvfderiv I (fun p => mvfderiv I (fun q => A q (fun a => V a q)) p (Y p)) x (X x) -
      B x (Fin.cons (cov Y x (X x)) (fun a => V a x)) -
      (∑ a, B x (Fin.cons (X x) (Function.update (fun b => V b x) a (CY a x)))) -
      (∑ a, B x (Fin.cons (Y x) (Function.update (fun b => V b x) a (CX a x)))) -
      ∑ a, ∑ b, A x (Function.update (Function.update (fun c => V c x) a (CY a x)) b
        (cov (Function.update V a (CY a) b) x (X x))) := by
  classical
  let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    ⟨hcov isOpen_univ⟩
  dsimp only
  let B := totalNabla0S s cov A (totalNabla0S_regularity s cov hcov A)
  let CY : Fin s → (p : M) → TangentSpace I p := fun a p => cov (V a) p (Y p)
  let CX : Fin s → (p : M) → TangentSpace I p := fun a p => cov (V a) p (X p)
  let W : Fin (s + 1) → (p : M) → TangentSpace I p := Fin.cons Y V
  have hW (a : Fin (s + 1)) : MDifferentiableAt I I.tangent (T% (W a)) x := by
    refine Fin.cases ?_ (fun i => ?_) a
    · exact hY.mdifferentiable (by simp) x
    · exact (hV i).mdifferentiable (by simp) x
  have hCY (a : Fin s) : ContMDiff I I.tangent ∞ (T% (CY a)) :=
    cov.contMDiff_apply hY (by simpa using hV a)
  have hU (a b : Fin s) : ContMDiff I I.tangent ∞
      (T% (Function.update V a (CY a) b)) := by
    by_cases hb : b = a
    · subst b
      simpa only [Function.update_self] using hCY a
    · simpa only [Function.update_of_ne hb] using hV b
  have hC (a : Fin s) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun p => A p (fun b => Function.update V a (CY a) b p)) :=
    eval_smooth A _ (hU a)
  have hslots (p : M) : (fun a => W a p) = Fin.cons (Y p) (fun a => V a p) := by
    funext a
    exact Fin.cases rfl (fun _ => rfl) a
  have hupdated (a : Fin s) (p : M) :
      (fun b => Function.update V a (CY a) b p) =
        Function.update (fun b => V b p) a (CY a p) := by
    funext b
    by_cases hb : b = a <;> simp [hb]
  have hfun : (fun p => B p (fun a => W a p)) = fun p =>
      mvfderiv I (fun q => A q (fun a => V a q)) p (Y p) -
        ∑ a, A p (fun b => Function.update V a (CY a) b p) := by
    funext p
    rw [hslots]
    change totalNabla0SFun s cov A p (Fin.cons (Y p) (fun a => V a p)) = _
    rw [totalNabla0SFun_apply_differentiable_slots s cov A V
      (fun a => (hV a).mdifferentiable (by simp) p)]
    simp only [hupdated]
    rfl
  have hbase := (eval_smooth A V hV).contMDiff_mvfderiv_apply (m := ∞) (by simp)
  have hdY : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun p => mvfderiv I (fun q => A q (fun a => V a q)) p (Y p)) x :=
    (hbase.comp hY).mdifferentiable (by simp) x
  have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun p => ∑ a, A p (fun b => Function.update V a (CY a) b p)) x := by
    exact (contMDiff_finsetSum (fun a _ => hC a)).mdifferentiable (by simp) x
  have hd : mvfderiv I (fun p => B p (fun a => W a p)) x (X x) =
      mvfderiv I (fun p => mvfderiv I (fun q => A q (fun a => V a q)) p (Y p)) x (X x) -
        ∑ a, mvfderiv I (fun p => A p (fun b => Function.update V a (CY a) b p)) x (X x) := by
    rw [hfun]
    change mvfderiv I ((fun p => mvfderiv I (fun q => A q (fun a => V a q)) p (Y p)) -
      (fun p => ∑ a, A p (fun b => Function.update V a (CY a) b p))) x (X x) = _
    rw [mvfderiv_sub hdY hsum]
    change _ - mvfderiv I (fun p => ∑ a, A p (fun b => Function.update V a (CY a) b p))
      x (X x) = _
    rw [derivative_sum Finset.univ _ (X x) (fun a _ => (hC a).mdifferentiable (by simp) x)]
    rfl
  have hfirst (a : Fin s) := derivative_eval cov A (Function.update V a (CY a))
    (fun b => (hU a b).mdifferentiable (by simp) x) (X x)
  have hsecond := totalNabla0SFun_apply_differentiable_slots (s + 1) cov B W hW (X x)
  rw [hslots, hd] at hsecond
  have hcorr : (∑ a, B x (Function.update (Fin.cons (Y x) (fun b => V b x)) a
      (cov (W a) x (X x)))) =
      B x (Fin.cons (cov Y x (X x)) (fun a => V a x)) +
        ∑ a, B x (Fin.cons (Y x) (Function.update (fun b => V b x) a (CX a x))) := by
    exact sum_update_finCons (fun v => B x v) (Y x) (fun a => V a x)
      (fun a => cov (W a) x (X x))
  rw [hcorr] at hsecond
  simp_rw [hfirst] at hsecond
  simp only [hupdated] at hsecond
  rw [Finset.sum_add_distrib] at hsecond
  rw [hsecond]
  dsimp only [B, CY, CX]
  simp only [totalNabla0S_apply]
  abel

omit [FiniteDimensional ℝ E] in
private theorem update_sub {s : ℕ} {x : M} (A : Tensor0SSpace s I x)
    (v : Fin s → TangentSpace I x) (a : Fin s) (u w : TangentSpace I x) :
    A (Function.update v a (u - w)) = A (Function.update v a u) - A (Function.update v a w) := by
  exact MultilinearMap.map_update_sub
    (show ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I x) ℝ from A).toMultilinearMap
    v a u w

omit [FiniteDimensional ℝ E] in
private theorem cons_sub {s : ℕ} {x : M} (A : Tensor0SSpace (s + 1) I x)
    (v : Fin s → TangentSpace I x) (u w : TangentSpace I x) :
    A (Fin.cons (u - w) v) = A (Fin.cons u v) - A (Fin.cons w v) := by
  simpa only [Fin.update_cons_zero] using update_sub A (Fin.cons u v) 0 u w

private theorem commutator_smooth_slots {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (X Y : (p : M) → TangentSpace I p)
    (V : Fin s → (p : M) → TangentSpace I p)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hV : ∀ a, ContMDiff I I.tangent ∞ (T% (V a))) (x : M) :
    let B := totalNabla0S s cov A (totalNabla0S_regularity s cov hcov A)
    totalNabla0SFun (s + 1) cov B x (Fin.cons (X x) (Fin.cons (Y x) (fun a => V a x))) -
      totalNabla0SFun (s + 1) cov B x (Fin.cons (Y x) (Fin.cons (X x) (fun a => V a x))) =
      -(∑ a, A x (Function.update (fun b => V b x) a (cov.curvatureOperator X Y (V a) x))) -
        B x (Fin.cons (cov.torsion x (X x) (Y x)) (fun a => V a x)) := by
  classical
  let B := totalNabla0S s cov A (totalNabla0S_regularity s cov hcov A)
  let v : Fin s → TangentSpace I x := fun a => V a x
  let CY : Fin s → (p : M) → TangentSpace I p := fun a p => cov (V a) p (Y p)
  let CX : Fin s → (p : M) → TangentSpace I p := fun a p => cov (V a) p (X p)
  let bracket := VectorField.mlieBracket I X Y x
  have hDouble (D : Fin s → (p : M) → TangentSpace I p)
      (U : (p : M) → TangentSpace I p) :
      (∑ a, ∑ b, A x (Function.update (Function.update v a (D a x)) b
        (cov (Function.update V a (D a) b) x (U x)))) =
      ∑ a, ∑ b, A x (Function.update (Function.update v a (D a x)) b
        (if b = a then cov (D a) x (U x) else cov (V b) x (U x))) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = a
    · subst b
      simp only [Function.update_self, ite_true]
    · simp only [Function.update_of_ne hb, ite_eq_right hb]
  have hcancel :
      -(∑ a, ∑ b, A x (Function.update (Function.update v a (CY a x)) b
        (cov (Function.update V a (CY a) b) x (X x)))) +
      (∑ a, ∑ b, A x (Function.update (Function.update v a (CX a x)) b
        (cov (Function.update V a (CX a) b) x (Y x)))) =
      -(∑ a, A x (Function.update v a (cov (CY a) x (X x)))) +
        ∑ a, A x (Function.update v a (cov (CX a) x (Y x))) := by
    rw [hDouble, hDouble]
    exact double_update_sum_cancel_diag (fun w => A x w) v (fun a => CX a x)
      (fun a => CY a x) (fun a => cov (CY a) x (X x)) (fun a => cov (CX a) x (Y x))
  have hcurv :
      -(∑ a, A x (Function.update v a (cov (CY a) x (X x)))) +
      (∑ a, A x (Function.update v a (cov (CX a) x (Y x)))) +
      (∑ a, A x (Function.update v a (cov (V a) x bracket))) =
      -(∑ a, A x (Function.update v a (cov.curvatureOperator X Y (V a) x))) := by
    simp only [cov.curvatureOperator_apply, update_sub, Finset.sum_sub_distrib]
    dsimp only [CY, CX, bracket]
    abel
  have hX' := hX.mdifferentiable (by simp) x
  have hY' := hY.mdifferentiable (by simp) x
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hbracket := mvfderiv_mlieBracket ((eval_smooth A V hV) x)
    (by simp [minSmoothness_of_isRCLikeNormedField]) hX' hY'
  have heval := derivative_eval cov A V
    (fun a => (hV a).mdifferentiable (by simp) x) bracket
  have hbase :
      mvfderiv I (fun p => mvfderiv I (fun q => A q (fun a => V a q)) p (Y p)) x (X x) -
      mvfderiv I (fun p => mvfderiv I (fun q => A q (fun a => V a q)) p (X p)) x (Y x) =
      B x (Fin.cons bracket v) + ∑ a, A x (Function.update v a (cov (V a) x bracket)) := by
    rw [← hbracket]
    exact heval
  have htorsion :
      B x (Fin.cons bracket v) - B x (Fin.cons (cov Y x (X x)) v) +
        B x (Fin.cons (cov X x (Y x)) v) =
        -B x (Fin.cons (cov.torsion x (X x) (Y x)) v) := by
    rw [cov.torsion_apply hX' hY', cons_sub, cons_sub]
    dsimp only [bracket]
    abel
  have hXY := second_eval cov hcov A X Y V hY hV x
  have hYX := second_eval cov hcov A Y X V hX hV x
  dsimp only at hXY hYX ⊢
  rw [hXY, hYX]
  change _ = -(∑ a, A x (Function.update v a (cov.curvatureOperator X Y (V a) x))) -
    B x (Fin.cons (cov.torsion x (X x) (Y x)) v)
  have hbase' := eq_add_of_sub_eq hbase
  rw [hbase']
  dsimp only [B, v, CY, CX, bracket] at hcancel hcurv htorsion ⊢
  simp only [totalNabla0S_apply] at htorsion ⊢
  linarith [hcancel, hcurv, htorsion]

/-- The commutator of the original total tensor derivatives is the original curvature
slot action minus the first derivative in the torsion direction, in every rank. -/
theorem totalNabla0S_commutator_with_torsion [T2Space M] {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (A : Tensor0SField ∞ s (I := I) (M := M)) (x : M)
    (X Y : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    let B := totalNabla0S s cov A (totalNabla0S_regularity s cov hcov A)
    totalNabla0SFun (s + 1) cov B x (Fin.cons X (Fin.cons Y v)) -
      totalNabla0SFun (s + 1) cov B x (Fin.cons Y (Fin.cons X v)) =
      curvatureAction0SAt (CovariantDerivative.rm13Section cov hcov) (A x) X Y v -
        B x (Fin.cons (cov.torsion x X Y) v) := by
  let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    ⟨hcov isOpen_univ⟩
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E X
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E Y
  choose V hV hvalue using fun a => FiberBundle.exists_contMDiff_section_eq I E (v a)
  have h := commutator_smooth_slots cov hcov A X Y V hX hY hV x
  dsimp only at h ⊢
  simp_rw [← cov.curvatureTensor_apply x hX hY (hV _)] at h
  rw [curvatureAction0SAt_rm13Section]
  simpa only [hvalue] using h

end DifferentialGeometry.Tensor0SBundle
