import Continuation.SignatureCovariantTensor.Total
import Continuation.SignatureCovariantTensor.ModelManifold

/-! The intrinsic evaluation formula for the original total covariant derivative. -/

noncomputable section
open Bundle Set Filter DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] [IsManifold I 2 M] in
private theorem center_trivialization (x : M) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x v = v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
    (x₀ := x) (x := x) (mem_chart_source H x), mfderiv_extChartAt_self]
  rfl

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] [IsManifold I 2 M] in
private theorem center_symm (x : M) (v : E) :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 x v = v := by
  have h := (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt
    (R := 𝕜) (FiberBundle.mem_baseSet_trivializationAt' x) v
  rwa [center_trivialization (I := I) x (show TangentSpace I x from v)] at h

private theorem total_apply_fixedChart (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Tensor0SField ∞ s (I := I) (M := M)) (x : M)
    (X : E) (slots : Fin s → E) :
    totalNabla0SFun s cov α x (Fin.cons X slots) =
      mvfderiv I (fun p => tensor0SModelAt s x p (α p)) x X slots -
        ∑ a, α x (Function.update slots a
          (connectionEndomorphismInChartL cov x (extChartAt I x x) X (slots a))) := by
  let := tensor0SBundleTopology (I := I) (M := M) s
  let : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h := totalNabla0SFun_apply_tangentConstInChart (I := I) s cov α x X slots
  simp only [tangentConstInChart_apply, center_symm,
    covariantDeriv_tensor0SModelAt_apply_slots, tensor0SModelAt_apply] at h
  have hc : MDifferentiableAt I 𝓘(𝕜, Tensor0SModel s 𝕜 E)
      (fun p => tensor0SModelAt s x p (α p)) x := by
    exact ((trivializationAt (Tensor0SModel s 𝕜 E)
      (fun p => Tensor0SSpace s I p) x).mdifferentiableAt_section_iff
        I (fun p => α p) (FiberBundle.mem_baseSet_trivializationAt' x)).mp
      α.mdifferentiableAt
  have hd : mvfderiv I (fun p => tensor0SModelAt s x p (α p)) x X =
      fderivWithin 𝕜 (tensor0SModelInChart s x (fun p => α p)) (range I)
        (extChartAt I x x) X := by
    unfold mvfderiv
    rw [hc.mfderiv]
    rfl
  rw [hd]
  convert h using 1
  rfl

/-- Evaluating the original total covariant derivative on differentiable tangent
fields gives the derivative of the contraction minus one connection term per slot. -/
theorem totalNabla0SFun_apply_differentiable_slots (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Tensor0SField ∞ s (I := I) (M := M))
    (V : Fin s → (p : M) → TangentSpace I p) {x : M}
    (hV : ∀ a, MDifferentiableAt I I.tangent (T% (V a)) x)
    (X : TangentSpace I x) :
    totalNabla0SFun s cov α x (Fin.cons X (fun a => V a x)) =
      mvfderiv I (fun p => α p (fun a => V a p)) x X -
        ∑ a, α x (Function.update (fun b => V b x) a (cov (V a) x X)) := by
  let := tensor0SBundleTopology (I := I) (M := M) s
  let e := trivializationAt E (TangentSpace I) x
  let A : M → Tensor0SModel s 𝕜 E := fun p => tensor0SModelAt s x p (α p)
  let v : Fin s → M → E := fun a p => e.continuousLinearMapAt 𝕜 p (V a p)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hA : MDifferentiableAt I 𝓘(𝕜, Tensor0SModel s 𝕜 E) A x :=
    ((trivializationAt (Tensor0SModel s 𝕜 E)
      (fun p => Tensor0SSpace s I p) x).mdifferentiableAt_section_iff
        I (fun p => α p) (FiberBundle.mem_baseSet_trivializationAt' x)).mp
      α.mdifferentiableAt
  have hv (a : Fin s) : MDifferentiableAt I 𝓘(𝕜, E) (v a) x := by
    have hc := (e.mdifferentiableAt_section_iff I (V a) hx).mp (hV a)
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e hp (V a p)
  have heq : (fun p => A p (fun a => v a p)) =ᶠ[𝓝 x]
      (fun p => α p (fun a => V a p)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
    rw [tensor0SModelAt_apply]
    congr 1
    funext a
    exact e.symmL_continuousLinearMapAt (R := 𝕜) hp (V a p)
  have hprod := mvfderiv_tensor0SModel_eval_slots hA hv X
  have hder : mvfderiv I (fun p => A p (fun a => v a p)) x X =
      mvfderiv I (fun p => α p (fun a => V a p)) x X := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  rw [hder] at hprod
  have hvx (a : Fin s) : v a x = V a x := center_trivialization x _
  have hAx (w : Fin s → E) : A x w = α x w := by
    dsimp only [A]
    rw [tensor0SModelAt_apply]
    simp only [center_symm]
  simp only [hvx, hAx] at hprod
  rw [total_apply_fixedChart (I := I) s cov α x X (fun a => V a x), hprod]
  have hc (a : Fin s) := covariantDerivative_eq_center_model cov (hV a) X
  have hs : (∑ a, α x (Function.update (fun b => V b x) a (cov (V a) x X))) =
      (∑ a, α x (Function.update (fun b => V b x) a (mvfderiv I (v a) x X))) +
      ∑ a, α x (Function.update (fun b => V b x) a
        (connectionEndomorphismInChartL cov x (extChartAt I x x) X (V a x))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [hc a]
    exact (α x).map_update_add (fun b => V b x) a
      (show TangentSpace I x from mvfderiv I (v a) x X)
      (show TangentSpace I x from
        connectionEndomorphismInChartL cov x (extChartAt I x x) X (V a x))
  rw [hs]
  let d : 𝕜 := mvfderiv I A x X (fun a => V a x)
  let b : 𝕜 := ∑ a, α x (Function.update (fun i => V i x) a
    (show TangentSpace I x from mvfderiv I (v a) x X))
  let c : 𝕜 := ∑ a, α x (Function.update (fun i => V i x) a
    (show TangentSpace I x from
      connectionEndomorphismInChartL cov x (extChartAt I x x) X (V a x)))
  change d - c = (d + b) - (b + c)
  abel

end DifferentialGeometry.Tensor0SBundle
