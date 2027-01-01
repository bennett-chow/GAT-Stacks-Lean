/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarActionClosure

/-! # The physical gradient controls all weak chart derivatives -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The same local constant controls every physical slice and every coordinate.
The function in the weak derivative is the pullback of the actual scalar class. -/
def nativeChartActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a c : ℝ, Icc a c ⊆ D.regular →
    ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
    closure O ⊆ Chart.chartTargetEuclid (I := I) β →
    let κ := scalarHeatChartInverse (I := I) β
    let ν := (volume : Measure Eucl).restrict O
    ∃ N : ℝ, 1 ≤ N ∧ ∀ t ∈ Icc a c,
      let g := S.family.metric t
      let μ := riemannianVolumeMeasure I M g
      ∀ v : TensorH1Compl g 0 0,
        let f := fun y => scalarH1ToL2 g v (κ y)
        let Z := scalarGlobalGradient g v
        MemLp f 2 ν ∧ ∀ i : Fin (Module.finrank ℝ E), ∃ w : Lp ℝ 2 ν,
          DeGiorgi.HasWeakPartialDeriv i w f O ∧
          ‖w‖ ^ 2 ≤ N * ∫ x, g.inner x (Z x) (Z x) ∂μ

open private chart_uniform_bounds from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private chart_gradient_pairing from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator

/-- Estimate the literal chart partials by the physical energy on the chart source.
Use compact ellipticity before allowing either the clock or the Sobolev element to vary. -/
theorem native_chart_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeChartActionContract S := by
  intro hS a c hr β O ho hc hs κ ν
  have hd (t : ℝ) (ht : t ∈ Icc a c) (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun r => (S.family.metric r).inner x v w)
        (-2 * ricciTensor (S.family.metric t) x v w) t := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using metricDerivAt S hS ⟨t, hr ht⟩ x v w
  obtain ⟨N, hN, _, _, hco, _⟩ := chart_uniform_bounds hS.smoothMetric hr hd β hc hs 0
  have hn : 0 < N := zero_lt_one.trans_le hN
  refine ⟨N, hN, ?_⟩
  intro t ht g μ v f Z
  let Q := chartRestrictionLp g β ho.measurableSet hc hs 2 (scalarH1ToL2 g v)
  have he : (Q : Eucl → ℝ) =ᵐ[ν] f :=
    chartRestrictionLp_coeFn g β ho.measurableSet hc hs 2 (scalarH1ToL2 g v)
  refine ⟨(Lp.memLp Q).ae_eq he, ?_⟩
  intro i
  let w := fun j => scalarChartPartial g β ho hc hs j v
  refine ⟨w i, ?_, ?_⟩
  · intro φ hφ hp hts
    refine Eq.trans (integral_congr_ae ?_)
      (scalarChartPartial_hasWeakPartialDeriv g β ho hc hs v i φ hφ hp hts)
    filter_upwards [he] with y hy
    exact congrArg (· * _) hy.symm
  let E' := fun y => ∑ j, ∑ k, weightedInvGramOnEuclid g β j k y * w j y * w k y
  obtain ⟨hi, hpair⟩ := chart_gradient_pairing g β ho hc hs v v
  have he' : (∫ y, E' y ∂ν) ≤ ∫ x, g.inner x (Z x) (Z x) ∂μ := by
    refine hpair.symm.trans_le (integral_mono_measure Measure.restrict_le_self ?_
      (scalarMinimalEnergy_eq_integral_globalGradient g v v).1)
    exact ae_of_all _ fun x => metric_inner_self_nonneg g x _
  rw [← inv_mul_le_iff₀ hn, ← real_inner_self_eq_norm_sq, real_l2_pair, ← integral_const_mul]
  refine le_trans (integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) (w i) (w i)).const_mul N⁻¹)
    hi ?_) he'
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  change N⁻¹ * (w i y * w i y) ≤ E' y
  rw [← sq]
  exact (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => (w j y) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) (inv_pos.mpr hn).le).trans
        (hco t ht y (subset_closure hy) (fun j => w j y))

end DifferentialGeometry.PDE.RicciFlow
end
