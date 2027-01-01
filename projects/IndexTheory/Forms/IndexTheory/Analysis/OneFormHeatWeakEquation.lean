import IndexTheory.Analysis.OneFormHeatKernel
import IndexTheory.Analysis.OneFormHeatColumnRemainder
import IndexTheory.Analysis.OneFormHeatTrace

/-! # Weak heat evolution and the initial limit of the genuine one-form heat kernel -/

noncomputable section
open Bundle Manifold MeasureTheory
open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem oneInitialPairing_fiber_inner (x : M)
    (v w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner v w = metricExteriorInnerAt g x v w :=
  oneFormMetricData_inner_eq_metricExteriorInnerAt g x v w

/-- **Kernel representation of the heat flow, paired against a form**:
`∫ ⟨h(x), E¹_r(x, y) b⟩ dx = ⟨b, (e^{−rΔ} h)(y)⟩`. -/
theorem integral_metricExteriorInnerAt_oneFormHeatKernel {r : ℝ} (hr : 0 < r) (h : DifferentialForm I M 1)
    (y : M) (b : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) :
    ∫ x, metricExteriorInnerAt g x (h x) (oneFormHeatKernel g o r hr x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g =
      metricExteriorInnerAt g y b
        ((smoothOneFormHeatSemigroup g o r hr (smoothFormToAlternatingL2 g 1 h)) y) := by
  have hpt : ∀ x, metricExteriorInnerAt g x (h x) (oneFormHeatKernel g o r hr x y b) =
      (1 : ℝ) * (oneFormMetricData g y).innerCLM b (oneFormHeatKernel g o r hr y x (h x)) := by
    intro x
    rw [MetricFiberData.innerCLM_apply, metricExteriorInnerAt_symm]
    have h1 := oneInitialPairing_fiber_inner g x (oneFormHeatKernel g o r hr x y b) (h x)
    have h2 : (oneFormMetricData g x).inner (oneFormHeatKernel g o r hr x y b) (h x) =
        (oneFormMetricData g y).inner b (oneFormHeatKernel g o r hr y x (h x)) := by
      rw [oneFormHeatKernel_inner, (oneFormMetricData g y).inner_comm, oneFormHeatKernel_inner,
        real_inner_comm]
    linarith
  simp_rw [hpt]
  rw [integral_const_mul, ((oneFormMetricData g y).innerCLM b).integral_comp_comm
    (integrable_oneFormHeatKernel_apply g o r hr y h), oneFormHeatKernel_integral,
    MetricFiberData.innerCLM_apply, oneInitialPairing_fiber_inner]
  ring


/-- Smooth one-form heat flow converges pointwise to its initial smooth form. -/
theorem tendsto_smoothOneFormHeatSemigroup_initial
    (α : DifferentialForm I M 1) (x : M) :
    Tendsto (fun t => if ht : 0 < t then
      smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α) x else 0)
      (𝓝[>] 0) (𝓝 (α x)) := by
  have h := tendsto_oneFormHeat_terminal g o (fun _ => α) 0
    continuousWithinAt_const x
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      change -t < (0 : ℝ)
      linarith
  simpa only [Function.comp_def, zero_sub, neg_neg] using h.comp hneg

/-- The genuine one-form heat kernel has the weak initial value given by evaluation. -/
theorem tendsto_integral_metricExteriorInnerAt_oneFormHeatKernel
    (α : DifferentialForm I M 1) (y : M)
    (b : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) :
    Tendsto (fun t => if ht : 0 < t then
      ∫ x, metricExteriorInnerAt g x (α x) (oneFormHeatKernel g o t ht x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g else 0)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y b (α y))) := by
  have h := (((oneFormMetricData g y).innerCLM b).continuous.tendsto (α y)).comp
    (tendsto_smoothOneFormHeatSemigroup_initial g o α y)
  have h' := h.const_mul (1 : ℝ)
  rw [MetricFiberData.innerCLM_apply, oneInitialPairing_fiber_inner] at h'
  have he : (1 : ℝ) * (metricExteriorInnerAt g y b (α y)) =
      metricExteriorInnerAt g y b (α y) := by ring
  rw [he] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [Function.comp_apply]
  rw [dite_eq_left ht, dite_eq_left ht,
    integral_metricExteriorInnerAt_oneFormHeatKernel g o ht,
    MetricFiberData.innerCLM_apply, oneInitialPairing_fiber_inner]
  ring

/-- The L² Hodge Laplacian commutes with the heat semigroup on its domain. -/
theorem hodgeLaplacianOneFormL2_heatSemigroup_comm {s : ℝ} (hs : 0 < s)
    (u : (hodgeLaplacianOneFormL2 g).domain) :
    hodgeLaplacianOneFormL2 g ⟨oneFormHeatSemigroup g o s u,
        oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o hs u⟩ =
      oneFormHeatSemigroup g o s (hodgeLaplacianOneFormL2 g u) := by
  obtain ⟨v, hv⟩ := (show (u : (tensorL2AlternatingProjection g 1).range) ∈
      (oneFormCurvatureShiftedResolvent g).range by
    rw [← hodgeLaplacianOneFormL2_domain]; exact u.property)
  have hc : oneFormHeatSemigroup g o s (oneFormCurvatureShiftedResolvent g v) =
      oneFormCurvatureShiftedResolvent g (oneFormHeatSemigroup g o s v) := by
    have := congrArg (fun L => L v) (oneFormHeatSemigroup_commute_resolvent g o hs.le).eq
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
  have hu : u = ⟨oneFormCurvatureShiftedResolvent g v,
      by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
  have hSu : (⟨oneFormHeatSemigroup g o s u,
      oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o hs u⟩ :
        (hodgeLaplacianOneFormL2 g).domain) =
      ⟨oneFormCurvatureShiftedResolvent g (oneFormHeatSemigroup g o s v),
        by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨_, rfl⟩⟩ := by
    apply Subtype.ext
    change oneFormHeatSemigroup g o s u = _
    exact (congrArg (oneFormHeatSemigroup g o s) hv.symm).trans hc
  rw [hSu, hodgeLaplacianOneFormL2_apply_resolvent, hu, hodgeLaplacianOneFormL2_apply_resolvent,
    map_sub, map_smul, hc]

/-- **The Hodge Laplacian commutes with the smooth heat flow of a smooth form.** -/
theorem metricHodgeLaplacianOneForm_smoothOneFormHeatSemigroup {s : ℝ} (hs : 0 < s) (h : DifferentialForm I M 1) :
    metricHodgeLaplacianOneForm g o
        (smoothOneFormHeatSemigroup g o s hs (smoothFormToAlternatingL2 g 1 h)) =
      smoothOneFormHeatSemigroup g o s hs
        (smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o h)) := by
  apply smoothFormToAlternatingL2_injective g 1
  have he : (⟨smoothFormToAlternatingL2 g 1
      (smoothOneFormHeatSemigroup g o s hs (smoothFormToAlternatingL2 g 1 h)),
      smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o _⟩ :
        (hodgeLaplacianOneFormL2 g).domain) =
      ⟨oneFormHeatSemigroup g o s (⟨smoothFormToAlternatingL2 g 1 h,
          smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o h⟩ :
            (hodgeLaplacianOneFormL2 g).domain),
        oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o hs _⟩ :=
    Subtype.ext (smoothOneFormHeatSemigroup_toL2 g o s hs _)
  calc
    _ = hodgeLaplacianOneFormL2 g
        ⟨smoothFormToAlternatingL2 g 1
          (smoothOneFormHeatSemigroup g o s hs (smoothFormToAlternatingL2 g 1 h)),
          smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o _⟩ :=
      (hodgeLaplacianOneFormL2_smoothFormToAlternatingL2 g o _).symm
    _ = _ := congrArg (hodgeLaplacianOneFormL2 g) he
    _ = _ := hodgeLaplacianOneFormL2_heatSemigroup_comm g o hs _
    _ = oneFormHeatSemigroup g o s
        (smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o h)) :=
      congrArg (oneFormHeatSemigroup g o s)
        (hodgeLaplacianOneFormL2_smoothFormToAlternatingL2 g o h)
    _ = _ := (smoothOneFormHeatSemigroup_toL2 g o s hs _).symm



/-- Pairing the true heat kernel with a smooth test form satisfies the weak Hodge heat equation. -/
theorem hasDerivAt_integral_metricExteriorInnerAt_oneFormHeatKernel
    (α : DifferentialForm I M 1) (y : M)
    (b : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => if hs : 0 < s then
      ∫ x, metricExteriorInnerAt g x (α x) (oneFormHeatKernel g o s hs x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g else 0)
      (-(∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianOneForm g o α) x)
        (oneFormHeatKernel g o t ht x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) t := by
  have hd := ((oneFormMetricData g y).innerCLM b).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_smoothOneFormHeatSemigroup g o t ht
      (smoothFormToAlternatingL2 g 1 α) y)
  have h := hd.const_mul (1 : ℝ)
  have hder : (1 : ℝ) * (oneFormMetricData g y).innerCLM b
      (-(metricHodgeLaplacianOneForm g o
        (smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α))) y) =
      -(∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianOneForm g o α) x)
        (oneFormHeatKernel g o t ht x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [map_neg, MetricFiberData.innerCLM_apply, oneInitialPairing_fiber_inner,
      metricHodgeLaplacianOneForm_smoothOneFormHeatSemigroup g o ht α,
      integral_metricExteriorInnerAt_oneFormHeatKernel g o ht]
    ring
  rw [hder] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp only [Function.comp_apply]
  rw [dite_eq_left hs, dite_eq_left hs,
    integral_metricExteriorInnerAt_oneFormHeatKernel g o hs,
    MetricFiberData.innerCLM_apply, oneInitialPairing_fiber_inner]
  ring

end IndexTheory.Analysis
