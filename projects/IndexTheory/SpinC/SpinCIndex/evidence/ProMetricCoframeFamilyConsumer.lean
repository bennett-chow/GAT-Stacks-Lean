import IndexTheory.Index.LocalMetricFrame

/-! The original metric frame as a joint map between M times its model and TM.
Pointwise smooth inverse columns suffice by finite-dimensional linearity.
These are the SAME prescribed coframes, not newly selected pointwise frames. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (q : ∀ p, MetricTangentCoframe g p)

/-- The original frame sends a model vector to the tangent fiber at its center. -/
def originalFrameInverse (z : M × E) : TangentBundle I M :=
  ⟨z.1, ((q z.1).toContinuousLinearEquiv g).symm z.2⟩

/-- Coordinates in the SAME original metric coframe, retaining the base point. -/
def originalFrameForward (v : TangentBundle I M) : M × E :=
  (v.proj, (q v.proj).toContinuousLinearEquiv g v.2)

/-- Joint smoothness is derived from actual inverse-column smoothness. -/
theorem originalFrameInverse_contMDiffOn {U : Set M}
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U) :
    ContMDiffOn (I.prod 𝓘(ℝ, E)) I.tangent ∞ (originalFrameInverse g q) (U ×ˢ univ) := by
  exact ContinuousLinearMap.contMDiffOn_bundle_apply_of_pointwise
    (φ := fun p => ((q p).toContinuousLinearEquiv g).symm.toContinuousLinearMap) hq

/-- The actual metric coframe gives a smooth forward joint evaluation map. -/
theorem originalFrameForward_contMDiffOn {U : Set M}
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U) :
    ContMDiffOn I.tangent (I.prod 𝓘(ℝ, E)) ∞ (originalFrameForward g q)
      (TotalSpace.proj ⁻¹' U) := by
  let : ∀ p : M, NormedAddCommGroup (TangentSpace I p) := metricTangentNormedAddCommGroup g
  let : ∀ p : M, InnerProductSpace ℝ (TangentSpace I p) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact LinearIsometryEquiv.contMDiffOn_coframe hq

omit [FiniteDimensional ℝ E] in
/-- The two maps retain the actual model vector, including outside the smooth domain. -/
theorem originalFrame_left_inverse :
    Function.LeftInverse (originalFrameForward g q) (originalFrameInverse g q) := by
  rintro ⟨p, w⟩
  exact Prod.ext rfl (((q p).toContinuousLinearEquiv g).apply_symm_apply w)

omit [FiniteDimensional ℝ E] in
/-- The actual base point and tangent vector are both preserved by the inverse law. -/
theorem originalFrame_right_inverse :
    Function.RightInverse (originalFrameForward g q) (originalFrameInverse g q) := by
  intro v
  cases v with
  | mk p w =>
    exact congrArg (fun u : TangentSpace I p => (⟨p, u⟩ : TangentBundle I M))
      (((q p).toContinuousLinearEquiv g).symm_apply_apply w)

/-- A genuine joint partial diffeomorphism for the SAME prescribed metric
frame on its actual open domain. Both maps and inverse laws are constructed. -/
def originalMetricFrameChart {U : Set M} (hU : IsOpen U)
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U) :
    PartialDiffeomorph (I.prod 𝓘(ℝ, E)) I.tangent (M × E) (TangentBundle I M) ∞ where
  toPartialEquiv := {
    toFun := originalFrameInverse g q
    invFun := originalFrameForward g q
    source := U ×ˢ univ
    target := TotalSpace.proj ⁻¹' U
    map_source' := fun _ hz => hz.1
    map_target' := fun _ hv => ⟨hv, mem_univ _⟩
    left_inv' := fun z _ => originalFrame_left_inverse g q z
    right_inv' := fun v _ => originalFrame_right_inverse g q v }
  open_source := hU.prod isOpen_univ
  open_target := hU.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  contMDiffOn_toFun := originalFrameInverse_contMDiffOn g q hq
  contMDiffOn_invFun := originalFrameForward_contMDiffOn g q hq

#check @originalFrameInverse
#check @originalFrameForward
#check @originalFrameInverse_contMDiffOn
#check @originalFrameForward_contMDiffOn
#check @originalFrame_left_inverse
#check @originalFrame_right_inverse
#check @originalMetricFrameChart
#print axioms originalFrameInverse
#print axioms originalFrameForward
#print axioms originalFrameInverse_contMDiffOn
#print axioms originalFrameForward_contMDiffOn
#print axioms originalFrame_left_inverse
#print axioms originalFrame_right_inverse
#print axioms originalMetricFrameChart

end IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
