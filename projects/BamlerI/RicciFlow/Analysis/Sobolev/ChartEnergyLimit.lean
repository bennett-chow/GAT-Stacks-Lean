/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ChartGradient
import RicciFlow.Analysis.Entropy.WeightedContinuity
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing

/-!
# Compact-chart convergence of actual weighted gradient energies

Almost-everywhere convergence of actual coordinate derivatives, with one common
bound on a fixed compact chart set, implies convergence and integrability of
weighted Riemannian gradient energies. Applying the result to differences also
proves that the actual weighted squared gradient errors tend to zero.

All differentiability witnesses are explicit and all integrals use the actual
metric volume restricted to the compact chart set. The weight may be signed and
only needs to be integrable on that set. No ambient compactness or completeness
is assumed. Transporting Euclidean a.e. events and constructing the finite
partition approximation remain separate inputs.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniformly bounded coordinate derivatives converging a.e. on a compact chart
set give convergence of actual weighted metric-gradient energies, with integrability
of every approximant and the limit. The weight may be signed. -/
theorem integral_chart_weighted_gradient_energy_tendsto
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (chartAt H α).source)
    {v : ℕ → M → ℝ} {u w : M → ℝ} {B : ℝ≥0}
    (hw : IntegrableOn w K (riemannianVolumeMeasure (I := I) (M := M) g))
    (hv : ∀ n, ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (v n) x)
    (hu : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hB : ∀ n, ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      ‖fderiv ℝ (scalarOnE (I := I) α (v n)) (extChartAt I α x)‖ ≤ B)
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      Tendsto (fun n => fderiv ℝ (scalarOnE (I := I) α (v n)) (extChartAt I α x))
        atTop (𝓝 (fderiv ℝ (scalarOnE (I := I) α u) (extChartAt I α x)))) :
    (∀ n, IntegrableOn (fun x => w x * g.inner x (gradientFun g (v n) x)
      (gradientFun g (v n) x)) K (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
      IntegrableOn (fun x => w x * g.inner x (gradientFun g u x)
        (gradientFun g u x)) K (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      Tendsto (fun n => ∫ x in K, w x * g.inner x (gradientFun g (v n) x)
        (gradientFun g (v n) x) ∂riemannianVolumeMeasure (I := I) (M := M) g) atTop
        (𝓝 (∫ x in K, w x * g.inner x (gradientFun g u x)
          (gradientFun g u x) ∂riemannianVolumeMeasure (I := I) (M := M) g)) := by
  let e (f : M → ℝ) (x : M) := g.inner x (gradientFun g f x) (gradientFun g f x)
  obtain ⟨C, hC, hc⟩ := exists_chart_gradient_energy_bounds g α hK hKs
  have hem (n : ℕ) : AEStronglyMeasurable (e (v n))
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict K) :=
    (measurable_inner_gradientFun g (v n) (v n)).aestronglyMeasurable
  have heb (n : ℕ) : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      ‖e (v n) x‖ ≤ C * (B : ℝ) ^ 2 := by
    filter_upwards [ae_restrict_mem hK.measurableSet, hv n, hB n] with x hx hd hb
    rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x _)]
    apply (hc (v n) x hx hd).1.trans
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) B.coe_nonneg).2 hb) hC
  have hel : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      Tendsto (fun n => e (v n) x) atTop (𝓝 (e u x)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_all_iff.mpr hv, hu, hlim]
      with x hx hvx hux hl
    have he (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
        e f x = chartGradientBilin g α x
          (fderiv ℝ (scalarOnE (I := I) α f) (extChartAt I α x))
          (fderiv ℝ (scalarOnE (I := I) α f) (extChartAt I α x)) :=
      grad_norm_sq_eq_chartGradientBilin g α hf (hKs hx)
    simp only [he (v _) (hvx _), he u hux]
    exact (((chartGradientBilin g α x).continuous.clm_apply continuous_id).tendsto _).comp hl
  exact RicciFlow.Analysis.Entropy.integral_weight_mul_continuous_tendsto_of_bounded
    (v := fun n => e (v n)) (u := e u) (F := id) hw continuous_id hem heb hel


omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem differentiableAt_scalarOnE_of_mdiff
    (α : M) {f : M → ℝ} {x : M} (hx : x ∈ (chartAt H α).source)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    DifferentiableAt ℝ (scalarOnE (I := I) α f) (extChartAt I α x) := by
  rw [mdifferentiableAt_iff_source_of_mem_source hx,
    mdifferentiableWithinAt_iff_differentiableWithinAt,
    I.range_eq_univ, differentiableWithinAt_univ] at hf
  exact hf

/-- Under the same local derivative hypotheses, actual weighted squared gradient
errors are integrable and their integrals tend to zero. For weight one this is the
strong gradient convergence needed for compact-support smoothing. -/
theorem integral_chart_weighted_gradient_error_tendsto_zero
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (chartAt H α).source)
    {v : ℕ → M → ℝ} {u w : M → ℝ} {B : ℝ≥0}
    (hw : IntegrableOn w K (riemannianVolumeMeasure (I := I) (M := M) g))
    (hv : ∀ n, ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (v n) x)
    (hu : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hB : ∀ n, ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      ‖fderiv ℝ (scalarOnE (I := I) α (v n)) (extChartAt I α x)‖ ≤ B)
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K,
      Tendsto (fun n => fderiv ℝ (scalarOnE (I := I) α (v n)) (extChartAt I α x))
        atTop (𝓝 (fderiv ℝ (scalarOnE (I := I) α u) (extChartAt I α x)))) :
    (∀ n, IntegrableOn (fun x => w x * g.inner x
      (gradientFun g (v n) x - gradientFun g u x)
      (gradientFun g (v n) x - gradientFun g u x)) K
        (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
      Tendsto (fun n => ∫ x in K, w x * g.inner x
        (gradientFun g (v n) x - gradientFun g u x)
        (gradientFun g (v n) x - gradientFun g u x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g) atTop (𝓝 0) := by
  let μ := (riemannianVolumeMeasure (I := I) (M := M) g).restrict K
  let q (n : ℕ) (x : M) := v n x - u x
  have hq (n : ℕ) : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ, ℝ) (q n) x := by
    filter_upwards [hv n, hu] with x hx hy
    exact hx.sub hy
  have hd (n : ℕ) : ∀ᵐ x ∂μ,
      fderiv ℝ (scalarOnE (I := I) α (q n)) (extChartAt I α x) =
        fderiv ℝ (scalarOnE (I := I) α (v n)) (extChartAt I α x) -
        fderiv ℝ (scalarOnE (I := I) α u) (extChartAt I α x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet, hv n, hu] with x hx hn hh
    change fderiv ℝ (fun z => scalarOnE (I := I) α (v n) z - scalarOnE (I := I) α u z)
      (extChartAt I α x) = _
    exact fderiv_sub (differentiableAt_scalarOnE_of_mdiff α (hKs hx) hn)
      (differentiableAt_scalarOnE_of_mdiff α (hKs hx) hh)
  have huB : ∀ᵐ x ∂μ,
      ‖fderiv ℝ (scalarOnE (I := I) α u) (extChartAt I α x)‖ ≤ B := by
    filter_upwards [hlim, ae_all_iff.mpr hB] with x hx hb
    exact le_of_tendsto hx.norm (Filter.Eventually.of_forall hb)
  have hqB (n : ℕ) : ∀ᵐ x ∂μ,
      ‖fderiv ℝ (scalarOnE (I := I) α (q n)) (extChartAt I α x)‖ ≤ (2 * B : ℝ≥0) := by
    filter_upwards [hd n, hB n, huB] with x hx hb hu'
    rw [hx]
    calc
      _ ≤ ‖fderiv ℝ (scalarOnE (I := I) α (v n)) (extChartAt I α x)‖ +
          ‖fderiv ℝ (scalarOnE (I := I) α u) (extChartAt I α x)‖ := norm_sub_le _ _
      _ ≤ (B : ℝ) + B := add_le_add hb hu'
      _ = ((2 * B : ℝ≥0) : ℝ) := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring
  have hql : ∀ᵐ x ∂μ,
      Tendsto (fun n => fderiv ℝ (scalarOnE (I := I) α (q n)) (extChartAt I α x))
        atTop (𝓝 (fderiv ℝ (scalarOnE (I := I) α (fun _ : M => (0 : ℝ)))
          (extChartAt I α x))) := by
    filter_upwards [ae_all_iff.mpr hd, hlim] with x hx hl
    simp only [hx]
    change Tendsto _ atTop (𝓝 (fderiv ℝ (fun _ : E => (0 : ℝ)) _))
    simpa only [fderiv_const_apply, sub_self] using
      hl.sub (tendsto_const_nhds (x := fderiv ℝ (scalarOnE (I := I) α u)
        (extChartAt I α x)))
  have hzero : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x :=
    Filter.Eventually.of_forall fun _ => mdifferentiableAt_const
  obtain ⟨hi, _, ht⟩ := integral_chart_weighted_gradient_energy_tendsto g α hK hKs
    hw hq hzero hqB hql
  have heq (n : ℕ) : (fun x => w x * g.inner x (gradientFun g (q n) x)
      (gradientFun g (q n) x)) =ᵐ[μ] (fun x => w x * g.inner x
        (gradientFun g (v n) x - gradientFun g u x)
        (gradientFun g (v n) x - gradientFun g u x)) := by
    filter_upwards [hv n, hu] with x hx hy
    dsimp only [q]
    rw [gradientFun_sub g hx hy]
  refine ⟨fun n => (hi n).congr (heq n), ?_⟩
  have hzeroGrad (x : M) : gradientFun g (fun _ : M => (0 : ℝ)) x = 0 := by
    simp only [gradientFun_const]
  simp only [hzeroGrad, map_zero, mul_zero, integral_zero] at ht
  exact ht.congr' (Filter.Eventually.of_forall fun n => integral_congr_ae (heq n))

end RicciFlow.Analysis.Sobolev
