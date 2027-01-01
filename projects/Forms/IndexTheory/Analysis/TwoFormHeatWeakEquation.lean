import IndexTheory.Analysis.TwoFormHeatKernel
import IndexTheory.Analysis.TwoFormHeatColumnRemainder
import IndexTheory.Analysis.TwoFormHeatTimeRegularity

/-! # Weak heat evolution and the initial limit of the genuine two-form heat kernel -/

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
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem initialPairing_fiber_inner (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- **Kernel representation of the heat flow, paired against a form**:
`∫ ⟨h(x), E²_r(x, y) b⟩ dx = ⟨b, (e^{−rΔ} h)(y)⟩`. -/
theorem integral_metricExteriorInnerAt_twoFormHeatKernel {r : ℝ} (hr : 0 < r) (h : DifferentialForm I M 2)
    (y : M) (b : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    ∫ x, metricExteriorInnerAt g x (h x) (twoFormHeatKernel g o r hr x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g =
      metricExteriorInnerAt g y b
        ((smoothTwoFormHeatSemigroup g o r hr (smoothFormToAlternatingL2 g 2 h)) y) := by
  have hpt : ∀ x, metricExteriorInnerAt g x (h x) (twoFormHeatKernel g o r hr x y b) =
      (1 / 2 : ℝ) * (twoFormMetricData g y).innerCLM b (twoFormHeatKernel g o r hr y x (h x)) := by
    intro x
    rw [MetricFiberData.innerCLM_apply, metricExteriorInnerAt_symm]
    have h1 := initialPairing_fiber_inner g x (twoFormHeatKernel g o r hr x y b) (h x)
    have h2 : (twoFormMetricData g x).inner (twoFormHeatKernel g o r hr x y b) (h x) =
        (twoFormMetricData g y).inner b (twoFormHeatKernel g o r hr y x (h x)) := by
      rw [twoFormHeatKernel_inner, (twoFormMetricData g y).inner_comm, twoFormHeatKernel_inner,
        real_inner_comm]
    linarith
  simp_rw [hpt]
  rw [integral_const_mul, ((twoFormMetricData g y).innerCLM b).integral_comp_comm
    (integrable_twoFormHeatKernel_apply g o r hr y h), twoFormHeatKernel_integral,
    MetricFiberData.innerCLM_apply, initialPairing_fiber_inner]
  ring


/-- Smooth two-form heat flow converges pointwise to its initial smooth form. -/
theorem tendsto_smoothTwoFormHeatSemigroup_initial
    (α : DifferentialForm I M 2) (x : M) :
    Tendsto (fun t => if ht : 0 < t then
      smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α) x else 0)
      (𝓝[>] 0) (𝓝 (α x)) := by
  have h := tendsto_twoFormHeat_terminal g o (fun _ => α) 0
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

/-- The genuine two-form heat kernel has the weak initial value given by evaluation. -/
theorem tendsto_integral_metricExteriorInnerAt_twoFormHeatKernel
    (α : DifferentialForm I M 2) (y : M)
    (b : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    Tendsto (fun t => if ht : 0 < t then
      ∫ x, metricExteriorInnerAt g x (α x) (twoFormHeatKernel g o t ht x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g else 0)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y b (α y))) := by
  have h := (((twoFormMetricData g y).innerCLM b).continuous.tendsto (α y)).comp
    (tendsto_smoothTwoFormHeatSemigroup_initial g o α y)
  have h' := h.const_mul (1 / 2 : ℝ)
  rw [MetricFiberData.innerCLM_apply, initialPairing_fiber_inner] at h'
  have he : (1 / 2 : ℝ) * (2 * metricExteriorInnerAt g y b (α y)) =
      metricExteriorInnerAt g y b (α y) := by ring
  rw [he] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [Function.comp_apply]
  rw [dite_eq_left ht, dite_eq_left ht,
    integral_metricExteriorInnerAt_twoFormHeatKernel g o ht,
    MetricFiberData.innerCLM_apply, initialPairing_fiber_inner]
  ring

/-- The L² Hodge Laplacian commutes with the heat semigroup on its domain. -/
theorem hodgeLaplacianTwoFormL2_heatSemigroup_comm {s : ℝ} (hs : 0 < s)
    (u : (hodgeLaplacianTwoFormL2 g).domain) :
    hodgeLaplacianTwoFormL2 g ⟨twoFormHeatSemigroup g o s u,
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o hs u⟩ =
      twoFormHeatSemigroup g o s (hodgeLaplacianTwoFormL2 g u) := by
  obtain ⟨v, hv⟩ := (show (u : (tensorL2AlternatingProjection g 2).range) ∈
      (twoFormCurvatureShiftedResolvent g).range by
    rw [← hodgeLaplacianTwoFormL2_domain]; exact u.property)
  have hc : twoFormHeatSemigroup g o s (twoFormCurvatureShiftedResolvent g v) =
      twoFormCurvatureShiftedResolvent g (twoFormHeatSemigroup g o s v) := by
    have := congrArg (fun L => L v) (twoFormHeatSemigroup_commute_resolvent g o hs.le).eq
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
  have hu : u = ⟨twoFormCurvatureShiftedResolvent g v,
      by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
  have hSu : (⟨twoFormHeatSemigroup g o s u,
      twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o hs u⟩ :
        (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨twoFormCurvatureShiftedResolvent g (twoFormHeatSemigroup g o s v),
        by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨_, rfl⟩⟩ := by
    apply Subtype.ext
    change twoFormHeatSemigroup g o s u = _
    exact (congrArg (twoFormHeatSemigroup g o s) hv.symm).trans hc
  rw [hSu, hodgeLaplacianTwoFormL2_apply_resolvent, hu, hodgeLaplacianTwoFormL2_apply_resolvent,
    map_sub, map_smul, hc]

/-- **The Hodge Laplacian commutes with the smooth heat flow of a smooth form.** -/
theorem metricHodgeLaplacianTwoForm_smoothTwoFormHeatSemigroup {s : ℝ} (hs : 0 < s) (h : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o
        (smoothTwoFormHeatSemigroup g o s hs (smoothFormToAlternatingL2 g 2 h)) =
      smoothTwoFormHeatSemigroup g o s hs
        (smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o h)) := by
  apply smoothFormToAlternatingL2_injective g 2
  have he : (⟨smoothFormToAlternatingL2 g 2
      (smoothTwoFormHeatSemigroup g o s hs (smoothFormToAlternatingL2 g 2 h)),
      smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o _⟩ :
        (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨twoFormHeatSemigroup g o s (⟨smoothFormToAlternatingL2 g 2 h,
          smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o h⟩ :
            (hodgeLaplacianTwoFormL2 g).domain),
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o hs _⟩ :=
    Subtype.ext (smoothTwoFormHeatSemigroup_toL2 g o s hs _)
  calc
    _ = hodgeLaplacianTwoFormL2 g
        ⟨smoothFormToAlternatingL2 g 2
          (smoothTwoFormHeatSemigroup g o s hs (smoothFormToAlternatingL2 g 2 h)),
          smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o _⟩ :=
      (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o _).symm
    _ = _ := congrArg (hodgeLaplacianTwoFormL2 g) he
    _ = _ := hodgeLaplacianTwoFormL2_heatSemigroup_comm g o hs _
    _ = twoFormHeatSemigroup g o s
        (smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o h)) :=
      congrArg (twoFormHeatSemigroup g o s)
        (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o h)
    _ = _ := (smoothTwoFormHeatSemigroup_toL2 g o s hs _).symm



/-- Pairing the true heat kernel with a smooth test form satisfies the weak Hodge heat equation. -/
theorem hasDerivAt_integral_metricExteriorInnerAt_twoFormHeatKernel
    (α : DifferentialForm I M 2) (y : M)
    (b : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => if hs : 0 < s then
      ∫ x, metricExteriorInnerAt g x (α x) (twoFormHeatKernel g o s hs x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g else 0)
      (-(∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianTwoForm g o α) x)
        (twoFormHeatKernel g o t ht x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) t := by
  have hd := ((twoFormMetricData g y).innerCLM b).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_smoothTwoFormHeatSemigroup g o t ht
      (smoothFormToAlternatingL2 g 2 α) y)
  have h := hd.const_mul (1 / 2 : ℝ)
  have hder : (1 / 2 : ℝ) * (twoFormMetricData g y).innerCLM b
      (-(metricHodgeLaplacianTwoForm g o
        (smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α))) y) =
      -(∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianTwoForm g o α) x)
        (twoFormHeatKernel g o t ht x y b)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [map_neg, MetricFiberData.innerCLM_apply, initialPairing_fiber_inner,
      metricHodgeLaplacianTwoForm_smoothTwoFormHeatSemigroup g o ht α,
      integral_metricExteriorInnerAt_twoFormHeatKernel g o ht]
    ring
  rw [hder] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp only [Function.comp_apply]
  rw [dite_eq_left hs, dite_eq_left hs,
    integral_metricExteriorInnerAt_twoFormHeatKernel g o hs,
    MetricFiberData.innerCLM_apply, initialPairing_fiber_inner]
  ring

end IndexTheory.Analysis
