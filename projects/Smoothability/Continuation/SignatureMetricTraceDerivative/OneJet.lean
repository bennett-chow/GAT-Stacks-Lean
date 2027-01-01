import Continuation.SignatureRoughLaplacian.All
import Continuation.DeterminantCurvature.Curvature.Frame

/-! Actual smooth tangent sections with prescribed covariant first jet. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.TensorLieDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- A prescribed value and covariant first derivative are realized by a genuine
smooth section for the given connection, including at boundary points. -/
theorem exists_cov_eq_at
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x) :
    ∃ V : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      V x = v ∧ cov (fun y => V y) x = B := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let Γ := connectionEndomorphismInChartL cov x (extChartAt I x x)
  let A : E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E v).comp Γ
  let B' : E →L[ℝ] E := B
  let z : E → E := fun y => (show E from v) + (B' - A) (y - extChartAt I x x)
  let Vloc : ∀ y : M, TangentSpace I y := fun y => e.symmL ℝ y (z (extChartAt I x y))
  have hz : ContDiff ℝ ∞ z :=
    contDiff_const.add ((B' - A).contDiff.comp (contDiff_id.sub contDiff_const))
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (x := x) (n := ∞))
  have hzM := hz.contMDiff.comp_contMDiffOn hc
  have hVloc : ContMDiffOn I I.tangent ∞ (T% Vloc) e.baseSet := by
    apply e.contMDiffOn_section_baseSet_iff.mpr
    refine hzM.congr fun y hy => ?_
    change (e ⟨y, e.symmL ℝ y (z (extChartAt I x y))⟩).2 = z (extChartAt I x y)
    rw [e.symmL_apply hy]
    exact congrArg Prod.snd (e.apply_mk_symm hy _)
  have hcenter (w : E) : e.symmL ℝ x w = w := by
    have h := e.symmL_continuousLinearMapAt (R := ℝ) hx (show TangentSpace I x from w)
    have he : e.continuousLinearMapAt ℝ x (show TangentSpace I x from w) = w := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
        (x₀ := x) (x := x) (mem_chart_source H x), mfderiv_extChartAt_self]
      rfl
    rwa [he] at h
  have hval : Vloc x = v := by
    change e.symmL ℝ x (z (extChartAt I x x)) = v
    rw [hcenter]
    change (show E from v) + (B' - A) (extChartAt I x x - extChartAt I x x) = v
    rw [sub_self, map_zero, add_zero]
  have hmodel : (fun y => e.continuousLinearMapAt ℝ y (Vloc y)) =ᶠ[𝓝 x]
      (z ∘ extChartAt I x) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact e.continuousLinearMapAt_symmL hy _
  have hzderiv : HasFDerivAt z (B' - A) (extChartAt I x x) := by
    have hconst : HasFDerivAt (fun _ : E => (show E from v)) (0 : E →L[ℝ] E)
        (extChartAt I x x) := hasFDerivAt_const ..
    have hlin : HasFDerivAt (fun y : E => (B' - A) (y - extChartAt I x x))
        (B' - A) (extChartAt I x x) :=
      (B' - A).hasFDerivAt.comp (extChartAt I x x)
        ((hasFDerivAt_id (extChartAt I x x)).sub_const (extChartAt I x x))
    have hadd : HasFDerivAt z (0 + (B' - A)) (extChartAt I x x) := hconst.add hlin
    simpa only [zero_add] using hadd
  have hcAt := (hc x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)
  have hmodelderiv (X : TangentSpace I x) :
      mvfderiv I (fun y => e.continuousLinearMapAt ℝ y (Vloc y)) x X = (B' - A) X := by
    rw [mvfderiv, hmodel.mfderiv_eq]
    change mvfderiv I (z ∘ extChartAt I x) x X = _
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hzderiv.differentiableAt
      (hcAt.mdifferentiableAt (by simp)), hzderiv.fderiv]
    rw [mvfderiv, mfderiv_extChartAt_self]
    rfl
  have hdiff := ((hVloc x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hcov : cov Vloc x = B := by
    ext X
    rw [covariantDerivative_eq_center_model cov hdiff, hmodelderiv, hval]
    change (B' X - Γ X v) + Γ X v = B' X
    exact sub_add_cancel _ _
  obtain ⟨Vglob, hVglob⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := ⊤) (ι := Unit)
    (s := fun _ => Vloc) (fun _ => hVloc) e.open_baseSet hx
  let V := Vglob ()
  have hev : (fun y => V y) =ᶠ[𝓝 x] Vloc := hVglob.mono fun _ h => h ()
  refine ⟨V, hev.self_of_nhds.trans hval, ?_⟩
  exact (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    V.mdifferentiableAt hdiff (by simp) hev).trans hcov

theorem exists_cov_zero_at
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    ∃ V : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      V x = v ∧ cov (fun y => V y) x = 0 :=
  exists_cov_eq_at cov x v 0

theorem exists_cov_zero_at_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    ∃ V : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      V x = v ∧ ∀ W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
        cov (fun y => V y) x (W x) = 0 := by
  obtain ⟨V, hV, hcov⟩ := exists_cov_zero_at cov x v
  exact ⟨V, hV, fun W => by rw [hcov]; rfl⟩

end DifferentialGeometry.TensorLieDeriv
