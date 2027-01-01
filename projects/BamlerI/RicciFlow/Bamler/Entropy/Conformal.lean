/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ConformalHeat
import RicciFlow.Bamler.Entropy.Nash
import DifferentialGeometry.Analysis.Integration.Measure.Conformal

/-!
# Original-reference entropy on an actual conformal flat surface flow

The Ricci equation makes the actual logarithmic volume density a heat solution.
The same canonical kernel therefore transports that logarithm and gives an exact
entropy identity against the fixed background volume. No heat equation for the
factor or entropy identity is assumed. These identities impose no bound on the
original-reference entropy and do not construct a nonconstant candidate flow.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

variable [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At a strict gap, the original conformal source volume produces the actual
fixed-background probability density and its exact pointed Nash entropy. -/
theorem pointedNashEntropy_conformal_flat_density
    (g₀ : SmoothRiemannianMetric I M) (u : ℝ → C^∞⟮I, M; ℝ⟯)
    {a b s t : ℝ} (hn : Module.finrank ℝ E = 2)
    (hflat : ∀ x, scalarCurv g₀ x = 0)
    (hu : ContinuousOn (fun q : ℝ × M => u q.1 q.2) (Icc a b ×ˢ univ))
    (hflow : IsRicciFlowOn (fun r => conformalMetric g₀ (u r)) (Icc a b))
    {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel (fun r => conformalMetric g₀ (u r)) a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    let p := fun y => K x t y s * Real.exp (2 * u s y)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g₀
    (∀ y, 0 < p y) ∧ (∫ y, p y ∂μ) = 1 ∧
      conjugateKernelMeasure (fun r => conformalMetric g₀ (u r)) K t x s =
        μ.withDensity (fun y => ENNReal.ofReal (p y)) ∧
      pointedNashEntropy (fun r => conformalMetric g₀ (u r)) K s t x =
        -(∫ y, p y * Real.log (p y) ∂μ) + 2 * u t x -
          Real.log (4 * Real.pi * (t - s)) - 1 := by
  let g := fun r => conformalMetric g₀ (u r)
  let p := fun y => K x t y s * Real.exp (2 * u s y)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g₀
  have hkcont : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hpcont : Continuous p :=
    hkcont.mul (Real.continuous_exp.comp (continuous_const.mul (u s).contMDiff.continuous))
  have hp : ∀ y, 0 < p y := fun y => mul_pos (hK.positive s t has hst htb x y)
    (Real.exp_pos _)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  have hlogk : Continuous (fun y => Real.log (K x t y s)) :=
    hkcont.log (fun y => (hK.positive s t has hst htb x y).ne')
  have hconvert (f : M → ℝ) :
      (∫ y, f y ∂sliceVolume g s) = ∫ y, Real.exp (2 * u s y) * f y ∂μ := by
    change (∫ y, f y ∂riemannianVolumeMeasure (I := I) (M := M) (conformalMetric g₀ (u s))) = _
    simpa only [hn, Nat.cast_ofNat, smul_eq_mul] using
      integral_conformalMetric_eq_integral_smul_exp g₀ (u s) f
  have hmass : (∫ y, p y ∂μ) = 1 := by
    have hh := hK.mass s t has hst htb x
    rw [hconvert] at hh
    simpa only [p, mul_comm] using hh
  have hmeasure : conjugateKernelMeasure g K t x s =
      μ.withDensity (fun y => ENNReal.ofReal (p y)) := by
    rw [conjugateKernelMeasure_of_lt g K hst]
    change (riemannianVolumeMeasure (I := I) (M := M) (conformalMetric g₀ (u s))).withDensity _ = _
    rw [riemannianVolumeMeasure_conformalMetric, hn]
    norm_num only [Nat.cast_ofNat]
    have hwmeas : Measurable (fun y => ENNReal.ofReal (Real.exp (2 * u s y))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (u s).contMDiff.continuous)).measurable.ennreal_ofReal
    rw [← withDensity_mul _ hwmeas hkcont.measurable.ennreal_ofReal]
    congr 1
    funext y
    change ENNReal.ofReal (Real.exp (2 * u s y)) * ENNReal.ofReal (K x t y s) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact congrArg ENNReal.ofReal (mul_comm _ _)
  have htransport : (∫ y, p y * (2 * u s y) ∂μ) = 2 * u t x := by
    have hh := kernelEvolution_conformal_logDensity g₀ u hn hflat hu hflow hK
      has hst.le htb x
    rw [kernelEvolution, ite_eq_right hst.ne'] at hh
    rw [hconvert] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [p]
    ring
  have hplog : (∫ y, p y * Real.log (p y) ∂μ) =
      (∫ y, p y * Real.log (K x t y s) ∂μ) + 2 * u t x := by
    have hi₁ : Integrable (fun y => p y * Real.log (K x t y s)) μ :=
      (hpcont.mul hlogk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun y => p y * (2 * u s y)) μ :=
      (hpcont.mul (continuous_const.mul (u s).contMDiff.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← htransport, ← integral_add hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [] with y
    have heq : Real.log (p y) = Real.log (K x t y s) + 2 * u s y := by
      change Real.log (K x t y s * Real.exp (2 * u s y)) = _
      rw [Real.log_mul (hK.positive s t has hst htb x y).ne' (Real.exp_ne_zero _),
        Real.log_exp]
    rw [heq]
    ring
  refine ⟨hp, hmass, hmeasure, ?_⟩
  change -(∫ y, K x t y s * Real.log (K x t y s) ∂sliceVolume g s) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (t - s)) -
    (Module.finrank ℝ E : ℝ) / 2 = _
  rw [hconvert, hn]
  norm_num only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  have heq : (∫ y, Real.exp (2 * u s y) * (K x t y s * Real.log (K x t y s)) ∂μ) =
      ∫ y, p y * Real.log (K x t y s) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [p]
    ring
  rw [heq]
  linarith [hplog]

variable [ConnectedSpace M]

/-- Actual compact conformal Ricci geometry constructs the same kernel used in
the original-source probability and entropy formulas; no analytic output is an input. -/
theorem canonical_pointedNashEntropy_conformal_flat_density
    (g₀ : SmoothRiemannianMetric I M) (u : ℝ → C^∞⟮I, M; ℝ⟯)
    {a b : ℝ} (hab : a < b) (hn : Module.finrank ℝ E = 2)
    (hflat : ∀ x, scalarCurv g₀ x = 0)
    (hu : ContinuousOn (fun q : ℝ × M => u q.1 q.2) (Icc a b ×ˢ univ))
    (hflow : IsRicciFlowOn (fun r => conformalMetric g₀ (u r)) (Icc a b)) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let g := fun r => conformalMetric g₀ (u r)
    let K := compactHeatKernel g hab hflow.metric_local_extension
    ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      let p := fun y => K x t y s * Real.exp (2 * u s y)
      let μ := riemannianVolumeMeasure (I := I) (M := M) g₀
      (∀ y, 0 < p y) ∧ (∫ y, p y ∂μ) = 1 ∧
        conjugateKernelMeasure g K t x s = μ.withDensity (fun y => ENNReal.ofReal (p y)) ∧
        pointedNashEntropy g K s t x = -(∫ y, p y * Real.log (p y) ∂μ) +
          2 * u t x - Real.log (4 * Real.pi * (t - s)) - 1 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro s t has hst htb x
  exact pointedNashEntropy_conformal_flat_density g₀ u hn hflat hu hflow
    (isEvolvingHeatKernel_compactHeatKernel (fun r => conformalMetric g₀ (u r))
      hab hflow.metric_local_extension)
    has hst htb x

end RicciFlow.Bamler.Entropy
