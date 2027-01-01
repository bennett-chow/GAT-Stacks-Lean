import IndexTheory.Index.MetricFrameAdapter

/-!
# Local chart connection on an arbitrary manifold

The parameter map is only required to be smooth at the point in question.
In particular it can be a local inverse chart, without extending that chart
smoothly to the whole model vector space. Bundle trivializations are only used
on their actual base sets.
-/

namespace IndexTheory.Index

noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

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

/-- The genuine connection form transported along a local parametrization.
The differential in the base direction is included explicitly. -/
def chartConnectionForm (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (f : V → M) (x : V) : V →L[ℝ] F →L[ℝ] F :=
  (cov.connectionForm e (f x)).comp ((mfderiv 𝓘(ℝ, V) I f x).comp
    (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm.toContinuousLinearMap)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_parametrizedTangent
    {f : V → M} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (X : V) :
    ContMDiffAt 𝓘(ℝ, V) I.tangent ∞
      (fun y => (⟨f y, mfderiv 𝓘(ℝ, V) I f y
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) y).symm X)⟩ : TangentBundle I M)) x := by
  have hs : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun y : V => (⟨y, (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, V)) y).symm X⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    hs.contMDiffAt hf

/-- Local smoothness of actual chart coefficients, with no global smoothness
or global-chart-extension hypothesis on the parametrization. -/
theorem contDiffAt_chartConnectionForm
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (chartConnectionForm cov e f) x := by
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hA := (cov.contMDiffOn_connectionForm hcov e).contMDiffAt
    ((e.open_baseSet.preimage
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))).mem_nhds
        (show (⟨f x, mfderiv 𝓘(ℝ, V) I f x
          ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, V)) x).symm X)⟩ : TangentBundle I M) ∈
              TotalSpace.proj ⁻¹' e.baseSet from hx))
  exact hA.comp x (contMDiffAt_parametrizedTangent hf X)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] in
/-- The actual connection transition law after pulling its base direction
through a local parametrization. Only differentiability at this point is used. -/
theorem chartConnectionForm_coordChange
    (cov : CovariantDerivative I F B)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {f : V → M} {x : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f x)
    (hx : f x ∈ e.baseSet) (hx' : f x ∈ e'.baseSet) (X : V) (u : F) :
    fderiv ℝ (fun y => (e'.coordChangeL ℝ e (f y)).toContinuousLinearMap) x X u +
      chartConnectionForm cov e f x X (e'.coordChangeL ℝ e (f x) u) =
        e'.coordChangeL ℝ e (f x) (chartConnectionForm cov e' f x X u) := by
  have hg := (contMDiffAt_coordChangeL (IB := I)
    (n := (∞ : WithTop ℕ∞)) hx' hx).mdifferentiableAt (by simp)
  have hcomp := (hg.comp x hf).differentiableAt
  have hd := (hcomp.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe] at hd
  have hchain := mvfderiv_comp_apply x (hg.clm_apply (mdifferentiableAt_const (c := u))) hf
    ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm X)
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe] at hchain
  rw [DifferentialGeometry.mvfderiv_model_apply_eq_fderiv, hd] at hchain
  have h := cov.connectionForm_coordChange e e' hx hx'
    (mfderiv 𝓘(ℝ, V) I f x
      ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, V)) x).symm X)) u
  rw [← hchain] at h
  simpa only [chartConnectionForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.coe_coe, add_apply, zero_apply, map_zero, zero_add] using h.symm

/-- Curvature covariance for a genuine connection on an arbitrary manifold,
computed through a parametrization smooth only at the point of interest. -/
theorem chartConnectionCurvature_coordChange
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ e.baseSet) (hx' : f x ∈ e'.baseSet) (X Y : V) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e' f) x X Y u =
      (e'.coordChangeL ℝ e (f x)).symm
        (connectionFormCurvature (chartConnectionForm cov e f) x X Y
          (e'.coordChangeL ℝ e (f x) u)) := by
  have hg := (contMDiffAt_coordChangeL (IB := I)
    (n := (∞ : WithTop ℕ∞)) hx' hx).comp x hf
  apply connectionFormCurvature_gauge
    ((contDiffAt_chartConnectionForm cov hcov e' hf hx').differentiableAt (by simp))
    ((contDiffAt_chartConnectionForm cov hcov e hf hx).differentiableAt (by simp))
    (hg.contDiffAt.of_le (by simp))
  have hf₁ : ContMDiffAt 𝓘(ℝ, V) I 1 f x := hf.of_le (by simp)
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : WithTop ℕ∞) ≠ ∞)).mp hf₁
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx),
    hf.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hx'), hfn] with y hy hy' hfy
  exact chartConnectionForm_coordChange cov e e' (hfy.mdifferentiableAt (by norm_num)) hy hy'

/-- Matrix coefficients of the genuine local curvature in a fixed model basis.
The frame may vary: its variation is already included in `chartConnectionForm`.
-/
def chartCurvatureMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ F) (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (f : V → M) (x X Y : V) : Matrix n n ℝ :=
  LinearMap.toMatrix b b
    (connectionFormCurvatureEnd (chartConnectionForm cov e f) x X Y).toLinearMap

/-- The usual matrix conjugation law follows from the actual overlap theorem.
Both matrices of the transition are derived from the same bundle transition. -/
theorem chartCurvatureMatrix_coordChange 
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ F)
    (cov : CovariantDerivative I F B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ e.baseSet) (hx' : f x ∈ e'.baseSet) (X Y : V) :
    chartCurvatureMatrix b cov e' f x X Y =
      LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).symm.toLinearMap *
        chartCurvatureMatrix b cov e f x X Y *
          LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).toLinearMap := by
  simp only [chartCurvatureMatrix, ← LinearMap.toMatrix_mul]
  congr 1
  ext u
  exact chartConnectionCurvature_coordChange cov hcov e e' hf hx hx' X Y u

/-- Frame independence of the trace pairing of two actual curvature values.
Alternating the four vector arguments gives the trace of `Ω ∧ Ω`. -/
theorem chartCurvatureMatrix_trace_pair_coordChange 
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ F)
    (cov : CovariantDerivative I F B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ e.baseSet) (hx' : f x ∈ e'.baseSet) (X Y Z T : V) :
    (chartCurvatureMatrix b cov e' f x X Y * chartCurvatureMatrix b cov e' f x Z T).trace =
      (chartCurvatureMatrix b cov e f x X Y * chartCurvatureMatrix b cov e f x Z T).trace := by
  let P := LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).toLinearMap
  let Q := LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_mul]
    change LinearMap.toMatrix b b
      ((e'.coordChangeL ℝ e (f x)).toLinearMap *
        (e'.coordChangeL ℝ e (f x)).symm.toLinearMap) = 1
    rw [show (e'.coordChangeL ℝ e (f x)).toLinearMap *
        (e'.coordChangeL ℝ e (f x)).symm.toLinearMap = 1 by
      ext u
      exact ContinuousLinearEquiv.apply_symm_apply _ u,
      LinearMap.toMatrix_one]
  rw [chartCurvatureMatrix_coordChange b cov hcov e e' hf hx hx',
    chartCurvatureMatrix_coordChange b cov hcov e e' hf hx hx']
  change (Q * _ * P * (Q * _ * P)).trace = _
  rw [mul_assoc, ← mul_assoc P, ← mul_assoc P, hPQ, one_mul,
    ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hPQ, one_mul]

/-- Actual scalar curvature two-forms in a local frame, evaluated in the model
fiber basis. These are pointwise continuous alternating forms; global smooth
section gluing is a further step. -/
def chartCurvatureTwoFormMatrix {n : Type*}
    (b : Module.Basis n ℝ F) (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (f : V → M) (x : V) : Matrix n n (V [⋀^Fin 2]→L[ℝ] ℝ) :=
  fun i j => ((b.coord i).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ F (b j))).compContinuousAlternatingMap
      (connectionFormCurvatureTwoForm (chartConnectionForm cov e f) x)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] in
@[simp] theorem chartCurvatureTwoFormMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ F) (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (f : V → M) (x : V) (i j : n) (v : Fin 2 → V) :
    chartCurvatureTwoFormMatrix b cov e f x i j v =
      chartCurvatureMatrix b cov e f x (v 0) (v 1) i j := by
  change (b.coord i) (connectionFormCurvatureTwoForm
    (chartConnectionForm cov e f) x v (b j)) = _
  rw [connectionFormCurvatureTwoForm_apply]
  simp only [chartCurvatureMatrix, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
    ContinuousLinearMap.coe_coe, connectionFormCurvatureEnd_apply]

/-- The two-form matrix obeys the precise module-valued matrix law consumed by
the existing Pontryagin invariant-polynomial API. -/
theorem chartCurvatureTwoFormMatrix_coordChange 
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℝ F)
    (cov : CovariantDerivative I F B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ e.baseSet) (hx' : f x ∈ e'.baseSet) :
    chartCurvatureTwoFormMatrix b cov e' f x =
      scalarMatrixLeft (LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).symm.toLinearMap)
        (scalarMatrixRight (chartCurvatureTwoFormMatrix b cov e f x)
          (LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).toLinearMap)) := by
  ext i j v
  have h := congrArg (fun A : Matrix n n ℝ => A i j)
    (chartCurvatureMatrix_coordChange b cov hcov e e' hf hx hx' (v 0) (v 1))
  rw [Matrix.mul_assoc] at h
  simpa [scalarMatrixLeft, scalarMatrixRight, Matrix.mul_apply,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

private def chartFiberTwoFormWedgeBilinear : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
    (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin 4]→L[ℝ] ℝ) where
  toFun α :=
    { toFun := fun β => ContinuousAlternatingMap.wedgeProduct α β
        (ContinuousLinearMap.mul ℝ ℝ)
      map_add' := fun β γ => ContinuousAlternatingMap.wedge_add α β γ _
      map_smul' := fun c β => ContinuousAlternatingMap.wedge_smul c α β _ }
  map_add' α β := by
    ext γ : 1
    exact ContinuousAlternatingMap.add_wedge α β γ _
  map_smul' c α := by
    ext β : 1
    exact ContinuousAlternatingMap.smul_wedge c α β _

/-- The first Pontryagin four-form polynomial at a point, now applied to the
curvature of an actual local connection. This is the same `-1/(8π²)`
normalization and exterior product as `pontryaginForm4`. -/
def chartPontryaginFourFormAt (b : Module.Basis (Fin 4) ℝ F)
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (f : V → M) (x : V) : V [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (8 * Real.pi ^ 2))) • bilinearMatrixTrace chartFiberTwoFormWedgeBilinear
    (chartCurvatureTwoFormMatrix b cov e f x) (chartCurvatureTwoFormMatrix b cov e f x)

/-- Actual local connection curvatures give equal Pontryagin four-forms on
overlaps. The conclusion combines the differentiated transition law with the
existing invariant-polynomial proof. Smooth global section descent and
comparison with the topological Pontryagin class remain separate. -/
theorem chartPontryaginFourFormAt_coordChange 
    (b : Module.Basis (Fin 4) ℝ F) (cov : CovariantDerivative I F B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ e.baseSet) (hx' : f x ∈ e'.baseSet) :
    chartPontryaginFourFormAt b cov e' f x = chartPontryaginFourFormAt b cov e f x := by
  let P := LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).toLinearMap
  let Q := LinearMap.toMatrix b b (e'.coordChangeL ℝ e (f x)).symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_mul]
    change LinearMap.toMatrix b b
      ((e'.coordChangeL ℝ e (f x)).toLinearMap *
        (e'.coordChangeL ℝ e (f x)).symm.toLinearMap) = 1
    rw [show (e'.coordChangeL ℝ e (f x)).toLinearMap *
        (e'.coordChangeL ℝ e (f x)).symm.toLinearMap = 1 by
      ext u
      exact ContinuousLinearEquiv.apply_symm_apply _ u,
      LinearMap.toMatrix_one]
  unfold chartPontryaginFourFormAt
  rw [chartCurvatureTwoFormMatrix_coordChange b cov hcov e e' hf hx hx']
  congr 1
  exact bilinearMatrixTrace_conjugate chartFiberTwoFormWedgeBilinear P Q hPQ _


omit [FiniteDimensional ℝ V] in
/-- An actual inverse chart supplies the local smoothness hypothesis on a
boundaryless manifold. No smooth extension off its target is needed. -/
theorem contDiffAt_inverseChartConnectionForm [I.Boundaryless]
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (p : M) {y : E}
    (hy : y ∈ (extChartAt I p).target)
    (he : (extChartAt I p).symm y ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (chartConnectionForm cov e (extChartAt I p).symm) y :=
  contDiffAt_chartConnectionForm cov hcov e
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)) he

omit [FiniteDimensional ℝ V] in
/-- The Pontryagin overlap law in an actual inverse chart of a boundaryless
manifold. Both frame domains are restricted to their genuine overlap. -/
theorem inverseChartPontryaginFourFormAt_coordChange [I.Boundaryless]
    (b : Module.Basis (Fin 4) ℝ F)
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] (p : M) {y : E}
    (hy : y ∈ (extChartAt I p).target)
    (he : (extChartAt I p).symm y ∈ e.baseSet)
    (he' : (extChartAt I p).symm y ∈ e'.baseSet) :
    chartPontryaginFourFormAt b cov e' (extChartAt I p).symm y =
      chartPontryaginFourFormAt b cov e (extChartAt I p).symm y :=
  chartPontryaginFourFormAt_coordChange b cov hcov e e'
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)) he he'

end
end IndexTheory.Index
