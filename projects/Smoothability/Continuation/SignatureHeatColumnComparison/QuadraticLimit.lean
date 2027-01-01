import Continuation.SignatureGeometricHeatKernel.Column

/-! Passing a shifted-square error estimate to the true heat kernel in the ordered fiber metric. -/
noncomputable section
open Bundle MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- An order-one norm estimate for the original graph correction implies an order-two
squared fiber error for the heat kernel, at every positive time strictly below one. -/
theorem twoFormHeatKernel_sub_model_sq_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (P : ℝ → DifferentialForm I M 2) {t C K : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hmass : ∀ β : DifferentialForm I M 2,
      Tendsto (fun ε => ∫ z, (twoFormMetricData g z).inner (β z) (P ε z)
        ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 ((twoFormMetricData g y).inner (β y) v)))
    (hP : ContinuousAt (fun s => P s x) t) (hK : 0 ≤ K)
    (hR : ∀ z (α : DifferentialForm I M 2),
      smoothFormToAlternatingL2 g 2 α = twoFormCurvatureShiftedResolvent g
        (twoFormCurvatureShiftedResolvent g z) →
      inner0S g x 2 (α x).toContinuousMultilinearMap (α x).toContinuousMultilinearMap ≤
        K * ‖z‖ ^ 2)
    (hcor : ∀ ε s : ℝ, 0 < ε → ε ≤ s → s ≤ 1 →
      ∃ z : (tensorL2AlternatingProjection g 2).range,
        (twoFormCurvatureShiftedResolvent g ^ 2) z =
          twoFormHeatSemigroup g o (s - ε) (smoothFormToAlternatingL2 g 2 (P ε)) -
            smoothFormToAlternatingL2 g 2 (P s) ∧ ‖z‖ ≤ C * (s - ε)) :
    let e := twoFormHeatKernel g o t ht x y v - P t x
    (twoFormMetricData g x).inner e e ≤ K * (C * t) ^ 2 := by
  let j := smoothFormToAlternatingL2 g 2
  let D := twoFormMetricData g x
  let A (ε : ℝ) := smoothTwoFormHeatSemigroup g o t ht (j (P ε))
  let err (ε : ℝ) := A ε x - P (t + ε) x
  have hshift : Tendsto (fun ε : ℝ => t + ε) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous (fun ε : ℝ => t + ε) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have he : Tendsto err (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x y v - P t x)) :=
    (tendsto_twoFormHeat_of_point_mass g o x y v P hmass ht).sub (hP.tendsto.comp hshift)
  have hd := D.continuous_inner.continuousAt.tendsto.comp (he.prodMk_nhds he)
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin, hshift.eventually_lt_const ht1] with ε hε hs
  obtain ⟨z, hz, hn⟩ := hcor ε (t + ε) hε (le_add_of_nonneg_left ht.le) hs.le
  rw [add_sub_cancel_right] at hz hn
  have hrep : j (A ε - P (t + ε)) =
      twoFormCurvatureShiftedResolvent g (twoFormCurvatureShiftedResolvent g z) := by
    rw [map_sub, show j (A ε) = twoFormHeatSemigroup g o t (j (P ε)) from
      smoothFormToAlternatingL2_smoothTwoFormHeatSemigroup g o t ht _]
    exact hz.symm
  calc
    D.inner (err ε) (err ε) ≤ K * ‖z‖ ^ 2 := hR z (A ε - P (t + ε)) hrep
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hK

end IndexTheory.Analysis
