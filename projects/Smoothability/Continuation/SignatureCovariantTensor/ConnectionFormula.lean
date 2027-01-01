import Continuation.SignatureCovariantTensor.ConnectionChart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! The original connection chart evaluated as the actual covariant derivative. -/

noncomputable section
open Bundle Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.TensorLieDeriv
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [IsManifold I 2 M]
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

/-- The original chart connection at its center is the actual derivative of the
original constant-in-chart tangent section. -/
theorem connectionEndomorphismInChartL_apply_center_const
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (X v : E) :
    connectionEndomorphismInChartL cov x (extChartAt I x x) X v =
      cov (tangentConstInChart x v) x X := by
  rw [connectionEndomorphismInChartL_apply_of_mem cov x (mem_extChartAt_target x),
    extChartAt_to_inv, center_symm, center_trivialization]

/-- The original chart connection supplies the correction to ordinary differentiation
of tangent components in the fixed chart. No connection regularity is required. -/
theorem covariantDerivative_eq_center_model
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {V : (p : M) → TangentSpace I p} {x : M}
    (hV : MDifferentiableAt I I.tangent (T% V) x) (X : TangentSpace I x) :
    cov V x X =
      mvfderiv I (fun p =>
        (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 p (V p)) x X +
        connectionEndomorphismInChartL cov x (extChartAt I x x) X (V x) := by
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis 𝕜 E
  let f : M → E := fun p => e.continuousLinearMapAt 𝕜 p (V p)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hf : MDifferentiableAt I 𝓘(𝕜, E) f x := by
    have hc := (e.mdifferentiableAt_section_iff I V hx).mp hV
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e hp (V p)
  have hframe (i : Fin (Module.finrank 𝕜 E)) :
      e.localFrame b i = tangentConstInChart x (b i) := by
    funext p
    by_cases hp : p ∈ e.baseSet
    · exact (TauCeti.Manifold.symmL_basis_eq_localFrame b hp i).symm
    · rw [e.localFrame_apply_of_notMem b hp, tangentConstInChart_apply,
        e.symmL_apply_of_notMem hp]
  have hcoeff (p : M) (hp : p ∈ e.baseSet) (i : Fin (Module.finrank 𝕜 E)) :
      e.localFrameCoeff I b i p (V p) = b.coord i (f p) := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hp]
    simp [Bundle.Trivialization.basisAt, Module.Basis.map_repr, f,
      Bundle.Trivialization.continuousLinearMapAt_apply,
      e.coe_linearMapAt_of_mem (R := 𝕜) hp]
  have hderiv (i : Fin (Module.finrank 𝕜 E)) :
      mvfderiv I ((LinearMap.piApply (e.localFrameCoeff I b i)) V) x X =
        b.coord i (mvfderiv I f x X) := by
    have heq : ((LinearMap.piApply (e.localFrameCoeff I b i)) V) =ᶠ[𝓝 x]
        (fun p => b.coord i (f p)) := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
      exact hcoeff p hp i
    rw [mvfderiv, heq.mfderiv_eq]
    change mvfderiv I ((b.coord i).toContinuousLinearMap ∘ f) x X = _
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (b.coord i).toContinuousLinearMap.differentiableAt hf,
      (b.coord i).toContinuousLinearMap.fderiv]
    rfl
  have hΓ (i : Fin (Module.finrank 𝕜 E)) :
      cov (e.localFrame b i) x X =
        connectionEndomorphismInChartL cov x (extChartAt I x x) X (b i) := by
    rw [hframe]
    exact (connectionEndomorphismInChartL_apply_center_const (I := I) cov x X (b i)).symm
  have h' := congrArg (fun L => e.continuousLinearMapAt 𝕜 x (L X))
    (TauCeti.Manifold.covariantDerivative_eq_frameCovariantDerivative_add_sum
      b cov.isCovariantDerivativeOn hx hV)
  simp only [_root_.add_apply, TauCeti.Manifold.frameCovariantDerivative_apply,
    _root_.sum_apply, _root_.smul_apply, hderiv, hcoeff x hx, map_add, map_sum, map_smul,
    TauCeti.Manifold.continuousLinearMapAt_localFrame b hx] at h'
  have hΓ' (i : Fin (Module.finrank 𝕜 E)) :
      e.continuousLinearMapAt 𝕜 x (cov (e.localFrame b i) x X) =
        connectionEndomorphismInChartL cov x (extChartAt I x x) X (b i) := by
    exact (center_trivialization (I := I) x _).trans (hΓ i)
  simp only [hΓ', Module.Basis.coord_apply] at h'
  rw [b.sum_repr] at h'
  simp_rw [← map_smul] at h'
  rw [← map_sum, b.sum_repr] at h'
  change (show E from cov V x X) = _
  simpa only [f, e, center_trivialization] using h'

end DifferentialGeometry.TensorLieDeriv
