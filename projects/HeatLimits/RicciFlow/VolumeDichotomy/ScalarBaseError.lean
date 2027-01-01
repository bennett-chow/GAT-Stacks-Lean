import RicciFlow.VolumeDichotomy.ScalarBaseDensity
import RicciFlow.VolumeDichotomy.ScalarTailTransitionBounds
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth

/-! # Full scalar cutoff error from zero AVR -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full actual multiplier cutoff error, including its compact low-scalar part. -/
theorem integrated_scalar_base_cutoff_error_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hLW : LiWangMomentStatement g f) {m p C : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ metricScalarAt g x) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (htail : ∀ s ≥ 3, h s = C * s ^ (-p))
    (ξ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hξ : ∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x))) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => scalarBaseCutoffError g f ξ h x * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      (∫ x, |scalarBaseCutoffError g f ξ h x| * gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ D * T ^ (1 - p / 4) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  have hf0 (x : M) : 0 ≤ f x := by
    have hs : 0 ≤ metricScalarAt g x := (hm.trans_le (hlower x)).le
    have hn' := hn.2.2 x
    linarith [normGradSqFun_nonneg g f x]
  obtain ⟨η, D, hD, hη, hηD⟩ := integrated_scalar_tail_cutoff_error_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hLW hm hlower hp hp1 hC
  have hηeq : η = ξ := ContMDiffMap.ext (fun x => (hη x).trans (hξ x).symm)
  subst η
  let S := metricScalarAt g
  let Err := scalarBaseCutoffError g f ξ h
  have higheq : {y | 3 ≤ S y}.indicator Err =
      highScalarTailCutoffError g f ⟨metricScalarAt g, metricScalar_smooth g⟩ ξ p C := by
    funext x
    change (if 3 ≤ S x then Err x else 0) =
      (if 3 ≤ S x then scalarTailCutoffError g f
        ⟨metricScalarAt g, metricScalar_smooth g⟩ ξ p C x else 0)
    by_cases hx : 3 ≤ S x
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact scalarBaseCutoffError_eq_tail g f ξ h x (htail _ hx)
    · rw [ite_eq_right hx, ite_eq_right hx]
  have hξmap : ξ = scalarTailCutoffMap ⟨metricScalarAt g, metricScalar_smooth g⟩
      (ContMDiffMap.const 1 + f) (fun x => by change 0 < 1 + f x; linarith [hf0 x]) := by
    apply ContMDiffMap.ext
    intro x
    have heq := scalarTailCutoffMap_eq
      (⟨metricScalarAt g, metricScalar_smooth g⟩ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
      (ContMDiffMap.const 1 + f) (fun y => by change 0 < 1 + f y; linarith [hf0 y]) x
    exact (hξ x).trans heq.symm
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp
    ((normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn).eventually_gt_atTop 8)
  refine integrated_full_scalar_error_bound (riemannianVolumeMeasure 𝓘(ℝ, E) M g)
    (f : M → ℝ) S Err f.contMDiff.continuous.measurable
    (metricScalar_smooth g).continuous.measurable hf0
    (continuous_scalarBaseCutoffError g f ξ h hh.continuous) hK ?_ hp1.le hD ?_
  · intro x hx hxK
    exact scalarBaseCutoffError_low_scalar_eq_zero g f ξ h hf0 hξmap x hx (hout hxK)
  · simpa only [higheq] using hηD

end RicciFlow.VolumeDichotomy
