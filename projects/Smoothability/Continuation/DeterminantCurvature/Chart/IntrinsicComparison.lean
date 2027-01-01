import Continuation.DeterminantCurvature.Chart.InverseChartComparison

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The connection coefficient pulls back by the ordinary chain rule. -/
theorem chartConnectionForm_comp
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {b : V → M} {f : W → V} {x : W}
    (hb : MDifferentiableAt 𝓘(ℝ, V) I b (f x)) (hf : DifferentiableAt ℝ f x) :
    chartConnectionForm cov e (b ∘ f) x =
      pullbackConnectionForm (chartConnectionForm cov e b) f x := by
  ext X u
  simp only [chartConnectionForm, pullbackConnectionForm, ContinuousLinearMap.comp_apply,
    Function.comp_apply]
  rw [mfderiv_comp x hb hf.mdifferentiableAt, ContinuousLinearMap.comp_apply,
    mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Connection coefficients depend only on the germ of the parameter map. -/
theorem chartConnectionForm_congr_of_eventuallyEq
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f f' : V → M} {x : V} (h : f =ᶠ[𝓝 x] f') :
    chartConnectionForm cov e f x = chartConnectionForm cov e f' x := by
  ext X u
  simp only [chartConnectionForm, ContinuousLinearMap.comp_apply]
  rw [h.mfderiv_eq]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h.self_of_nhds]
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Parametrized curvature depends only on the germ of the parameter map. -/
theorem chartConnectionCurvature_congr_of_eventuallyEq
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f f' : V → M} {x : V} (h : f =ᶠ[𝓝 x] f')
    (X Y : V) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e f) x X Y u =
      connectionFormCurvature (chartConnectionForm cov e f') x X Y u := by
  have heq : chartConnectionForm cov e f =ᶠ[𝓝 x] chartConnectionForm cov e f' :=
    h.eventuallyEq_nhds.mono fun _ hy => chartConnectionForm_congr_of_eventuallyEq cov e hy
  simp only [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]

/-- Curvature of chart coefficients is natural under a twice differentiable
change of parameters. -/
theorem chartConnectionCurvature_comp
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {b : V → M} {f : W → V} {x : W}
    (hb : ContMDiffAt 𝓘(ℝ, V) I ∞ b (f x)) (hf : ContDiffAt ℝ 2 f x)
    (he : b (f x) ∈ e.baseSet) (X Y : W) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e (b ∘ f)) x X Y u =
      connectionFormCurvature (chartConnectionForm cov e b)
        (f x) (fderiv ℝ f x X) (fderiv ℝ f x Y) u := by
  have hbnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hb.of_le (by simp))
  have hfnear := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)
  have heq : chartConnectionForm cov e (b ∘ f) =ᶠ[𝓝 x]
      pullbackConnectionForm (chartConnectionForm cov e b) f := by
    filter_upwards [hf.continuousAt.tendsto.eventually hbnear, hfnear] with y hby hfy
    exact chartConnectionForm_comp cov e (hby.mdifferentiableAt (by simp))
      (hfy.differentiableAt (by simp))
  have hc : connectionFormCurvature (chartConnectionForm cov e (b ∘ f)) x X Y u =
      connectionFormCurvature (pullbackConnectionForm (chartConnectionForm cov e b) f) x X Y u := by
    simp only [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]
  rw [hc]
  exact connectionFormCurvature_pullback
    ((contDiffAt_chartConnectionForm cov hcov e hb he).differentiableAt (by simp)) hf X Y u


omit [FiniteDimensional ℝ V] in
/-- Chart coefficients along any locally smooth parametrization recover the
intrinsic curvature operator, evaluated on the derivative of the map. -/
theorem chartConnectionCurvature_eq_riemannOp [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (he : f x ∈ e.baseSet)
    (X Y : V) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e f) x X Y u =
      e.continuousLinearMapAt ℝ (f x)
        (riemannOp cov (f x)
          (mfderiv 𝓘(ℝ, V) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X))
          (mfderiv 𝓘(ℝ, V) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Y))
          (e.symmL ℝ (f x) u)) := by
  let a := f x
  let c : V → E := (extChartAt I a) ∘ f
  let b : E → M := (extChartAt I a).symm
  have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) a := contMDiffAt_extChartAt
  have hc : ContDiffAt ℝ ∞ c x := (hchart.comp x hf).contDiffAt
  have hct : c x ∈ (extChartAt I a).target := mem_extChartAt_target a
  have hbx : b (c x) = f x := (extChartAt I a).left_inv (mem_extChartAt_source a)
  have hb : ContMDiffAt 𝓘(ℝ, E) I ∞ b (c x) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hct)
  have hbbase : b (c x) ∈ e.baseSet := hbx ▸ he
  have heq : f =ᶠ[𝓝 x] b ∘ c := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) a).mem_nhds (mem_extChartAt_source a))] with y hy
    exact ((extChartAt I a).left_inv hy).symm
  have hd := mfderiv_comp x (hchart.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) c x =
    (mfderiv I 𝓘(ℝ, E) (extChartAt I a) a).comp (mfderiv 𝓘(ℝ, V) I f x) at hd
  have hdir (Z : V) :
      (tangentSpaceModelContinuousLinearEquiv (I := I) a).symm (fderiv ℝ c x Z) =
        mfderiv 𝓘(ℝ, V) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Z) := by
    have hdZ := congrArg (fun L => L
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Z)) hd
    rw [mfderiv_eq_fderiv, mfderiv_extChartAt_self] at hdZ
    change (tangentSpaceModelContinuousLinearEquiv (I := I) a).symm (fderiv ℝ c x Z) =
      mfderiv 𝓘(ℝ, V) I f x
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm Z) at hdZ
    exact hdZ
  calc
    connectionFormCurvature (chartConnectionForm cov e f) x X Y u =
        connectionFormCurvature (chartConnectionForm cov e (b ∘ c)) x X Y u :=
      chartConnectionCurvature_congr_of_eventuallyEq cov e heq X Y u
    _ = connectionFormCurvature (chartConnectionForm cov e b)
        (c x) (fderiv ℝ c x X) (fderiv ℝ c x Y) u :=
      chartConnectionCurvature_comp cov hcov e hb (hc.of_le (by norm_num)) hbbase X Y u
    _ = e.continuousLinearMapAt ℝ a
        (riemannOp cov a ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm
          (fderiv ℝ c x X)) ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm
          (fderiv ℝ c x Y)) (e.symmL ℝ a u)) :=
      chartConnectionCurvature_inverseChart_eq_riemannOp cov e a he
        (fderiv ℝ c x X) (fderiv ℝ c x Y) u
    _ = _ := by rw [hdir X, hdir Y]

end
end IndexTheory.Index
