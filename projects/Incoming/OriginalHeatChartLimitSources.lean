/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatProductLimit
import OriginalHeatChartFieldSources

/-! # Strong product limits on actual canonical chart cylinders -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Y" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "P" => ℝ × Y

/-- Retain the same reference path and realize its restriction on every interior cylinder. -/
def nativeHeatChartLimitContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s c T B : ℝ) (f : M → ℝ), α < s → s < c → c < T →
    nativeVarianceGeometry S α T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ (v : ℝ → Lp ℝ 2 μ) (U : ℕ → ℝ → M → ℝ),
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      (∀ n, ∀ t ∈ Icc s c, Measurable (U n t) ∧ ∀ x, |U n t x| ≤ B) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s c,
        (∫ x, (U n t x - v t x) ^ 2 ∂μ) < ε) ∧
      ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ a b : ℝ, s < a → a < b → b < c →
          let τ := volume.restrict (Icc a b)
          let ν := (volume : Measure Y).restrict O
          let μ₀ := τ.prod ν
          ∃ (z : Lp ℝ 2 μ₀) (u : ℕ → Lp ℝ 2 μ₀),
            (∀ᵐ t ∂τ, (fun y => z (t, y)) =ᵐ[ν] fun y => v t (κ y)) ∧
            Tendsto u atTop (𝓝 z) ∧ ∀ᶠ n in atTop,
              let w := fun p : P => U n p.1 (κ p.2)
              (u n : P → ℝ) =ᵐ[μ₀] w ∧ ContDiffOn ℝ ∞ w (Ioo s c ×ˢ O) ∧
              ∀ p ∈ Ioo s c ×ˢ O, nativeChartHeatResidual ρ A w p = 0

open private path_distance from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit

private lemma chart_squared_error (q : SmoothRiemannianMetric II M) (β : M)
    {O : Set Y} (ho : IsOpen O) (hco : IsCompact (closure O))
    (hs : closure O ⊆ Chart.chartTargetEuclid (I := II) β)
    {f : M → ℝ} (hf : MemLp f 2 (riemannianVolumeMeasure II M q))
    (v : Lp ℝ 2 (riemannianVolumeMeasure II M q)) :
    let κ := scalarHeatChartInverse (I := II) β
    let R := chartRestrictionLp q β ho.measurableSet hco hs 2
    (∫ y in O, (f (κ y) - R v y) ^ 2) ≤
      ‖R‖ ^ 2 * ∫ x, (f x - v x) ^ 2 ∂riemannianVolumeMeasure II M q := by
  intro κ R
  let u := hf.toLp f
  have he : (R u : Y → ℝ) =ᵐ[volume.restrict O] fun y => f (κ y) :=
    (chartRestrictionLp_coeFn q β ho.measurableSet hco hs 2 u).trans
      (ae_chartInverse_of_ae q β ho.measurableSet hco hs hf.coeFn_toLp)
  rw [← path_distance (v := R v) he EventuallyEq.rfl,
    ← path_distance (v := v) hf.coeFn_toLp EventuallyEq.rfl, dist_eq_norm, dist_eq_norm,
    ← map_sub, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2

/-- Strong convergence in the very chart where the residual vanishes. -/
theorem native_heat_chart_limit {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeHeatChartLimitContract S := by
  intro hS α s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, U, hv, h0, hvB, hm, hl, hr⟩ :=
    native_heat_sequence_charts S hS α s c T B f hα h hc hg hf hB hb
  refine ⟨v, U, hv, h0, hvB, hm, hl, ?_⟩
  intro β O ho hco hs κ ρ A a b ha _ hb' τ ν μ₀
  obtain ⟨hlog, _⟩ := hg.2 s c hα h hc
  obtain ⟨_, _, _, _, _, _, hV, _⟩ := hlog.2.2
  have hμ : IsFiniteMeasure μ := (hV c (right_mem_Icc.mpr h.le)).1
  have hν : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hco.measure_lt_top).ne
  have hi : Icc a b ⊆ Ioo s c := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb'⟩
  have hi' := hi.trans Ioo_subset_Icc_self
  let q := S.family.metric c
  let R := chartRestrictionLp q β ho.measurableSet hco hs 2
  let w := fun n (p : P) => U n p.1 (κ p.2)
  have hw : ∀ᶠ n in atTop, MemLp (w n) 2 μ₀ := by
    filter_upwards [hr β O ho hco hs] with n hn
    have hcont : ContinuousOn (w n) (Icc a b ×ˢ O) :=
      hn.1.continuousOn.mono (prod_mono hi Subset.rfl)
    have hmeas : AEStronglyMeasurable (w n) μ₀ := by
      unfold μ₀ τ ν
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Icc.prod ho.measurableSet)
    refine MemLp.of_bound hmeas B ?_
    unfold μ₀ τ ν
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod ho.measurableSet)] with p hp
    rw [Real.norm_eq_abs]
    exact (hm n _ (hi' hp.1)).2 _
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      (∫ y, (w n (t, y) - R (v t) y) ^ 2 ∂ν) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hl (ε / (‖R‖ ^ 2 + 1)) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t ht
    have hU : MemLp (U n t) 2 μ :=
      MemLp.of_bound (hm n t (hi' ht)).1.aestronglyMeasurable B
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hm n t (hi' ht)).2 x)
    refine (chart_squared_error q β ho hco hs hU (v t)).trans ?_
    have hs' := (lt_div_iff₀' (by positivity : 0 < ‖R‖ ^ 2 + 1)).mp (hN n hn t (hi' ht))
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (integral_nonneg fun _ => sq_nonneg _)) hs'.le
  obtain ⟨z, u, hz, hu, heq⟩ := native_heat_product_limit ν hν a b (fun t => R (v t)) w
    (R.continuous.comp_continuousOn (hv.mono hi')) hw he
  refine ⟨z, u, ?_, hu, ?_⟩
  · filter_upwards [hz] with t ht
    exact ht.trans (chartRestrictionLp_coeFn q β ho.measurableSet hco hs 2 (v t))
  filter_upwards [heq, hr β O ho hco hs] with n hn hn'
  exact ⟨hn, hn'⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_chart_limit))

end DifferentialGeometry.PDE.RicciFlow
end
