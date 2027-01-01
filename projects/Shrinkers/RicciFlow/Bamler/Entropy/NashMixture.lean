/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityNashFormula
import RicciFlow.Analysis.Heat.Evolving.AdjointTerminalProbability
import RicciFlow.MeasureTheory.Integral.RealDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Nash entropy of an actual adjoint kernel mixture

Continuous nonnegative terminal probability densities are allowed to vanish.
Jensen's inequality for the continuous function `Real.negMulLog` compares the
entropy of their actual adjoint evolution with the average of the same kernel's
pointed entropies. The normalization scale is arbitrary and positive, so its
exact logarithmic correction is retained.

This is the Jensen step in the proof of Bamler arXiv:2008.07093v3, Theorem 6.1
(`Thm_NLC`). It requires no Ricci equation or additional geometric regularity.
It does not by itself prove the noncollapsing theorem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- The entropy of the actual adjoint mixture dominates the terminal average
of the original-reference pointed entropies, with the exact correction for
any positive normalization scale. The terminal density may vanish. -/
theorem densityNashEntropy_adjointEvolution_ge_average
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t τ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (hτ : 0 < τ)
    {v : M → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hmass : (∫ x, v x ∂sliceVolume g t) = 1) :
    densityNashEntropy (g s) τ (Pseudolocality.adjointEvolution g K t v s) ≥
      (∫ x, pointedNashEntropy g K s t x * v x ∂sliceVolume g t) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (τ / (t - s)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν := (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v x))
  let ρ := Pseudolocality.adjointEvolution g K t v s
  have hiv := hv.integrable_of_hasCompactSupport (μ := sliceVolume g t)
    (HasCompactSupport.of_compactSpace _)
  let : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hiv (Eventually.of_forall hv0),
      hmass, ENNReal.ofReal_one]
  have hk : Continuous (fun p : M × M => K p.1 t p.2 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous
  have hρc : Continuous ρ := hK.continuous_adjointEvolution has hst.le htb hv
  have hρmass : (∫ y, ρ y ∂sliceVolume g s) = 1 :=
    (hK.integral_adjointEvolution has hst.le htb hv).trans hmass
  have hmean (y : M) : (∫ x, K x t y s ∂ν) = ρ y := by
    rw [show ν = (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v x)) from rfl,
      integral_withDensity_ofReal hv.measurable.aemeasurable (Eventually.of_forall hv0)]
    simp only [ρ, Pseudolocality.adjointEvolution, ite_eq_right hst.ne, mul_comm]
  have hec : Continuous (fun p : M × M => Real.negMulLog (K p.1 t p.2 s)) :=
    Real.continuous_negMulLog.comp hk
  have hei : Integrable (fun p : M × M => Real.negMulLog (K p.1 t p.2 s))
      (ν.prod (sliceVolume g s)) :=
    hec.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hρei : Integrable (fun y => Real.negMulLog (ρ y)) (sliceVolume g s) :=
    (Real.continuous_negMulLog.comp hρc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj (y : M) :
      (∫ x, Real.negMulLog (K x t y s) ∂ν) ≤ Real.negMulLog (ρ y) := by
    have hcy : Continuous (fun x => K x t y s) :=
      hk.comp (continuous_id.prodMk continuous_const)
    have hjensen := Real.concaveOn_negMulLog.le_map_integral
      Real.continuous_negMulLog.continuousOn isClosed_Ici
      (μ := ν) (f := fun x => K x t y s)
      (Eventually.of_forall (fun x => (hK.positive s t has hst htb x y).le))
      (hcy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((Real.continuous_negMulLog.comp hcy).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    simpa only [hmean y] using hjensen
  have hconc :
      (∫ x, ∫ y, Real.negMulLog (K x t y s) ∂sliceVolume g s ∂ν) ≤
        ∫ y, Real.negMulLog (ρ y) ∂sliceVolume g s := by
    rw [integral_integral_swap hei]
    exact integral_mono hei.integral_prod_right hρei hj
  have hpoint (x : M) :
      pointedNashEntropy g K s t x =
        (∫ y, Real.negMulLog (K x t y s) ∂sliceVolume g s) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (t - s)) -
          (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [pointedNashEntropy, Real.negMulLog_eq_neg, integral_neg]
  have hnavg :
      (∫ x, pointedNashEntropy g K s t x * v x ∂sliceVolume g t) =
        (∫ x, ∫ y, Real.negMulLog (K x t y s) ∂sliceVolume g s ∂ν) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (t - s)) -
          (Module.finrank ℝ E : ℝ) / 2 := by
    have hvN :
        (∫ x, pointedNashEntropy g K s t x ∂ν) =
          ∫ x, pointedNashEntropy g K s t x * v x ∂sliceVolume g t := by
      rw [show ν = (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v x)) from rfl,
        integral_withDensity_ofReal hv.measurable.aemeasurable (Eventually.of_forall hv0)]
      simp only [mul_comm]
    rw [← hvN]
    simp_rw [hpoint]
    have hiinner : Integrable
        (fun x => ∫ y, Real.negMulLog (K x t y s) ∂sliceVolume g s) ν :=
      hei.integral_prod_left
    rw [integral_sub
      (f := fun x => (∫ y, Real.negMulLog (K x t y s) ∂sliceVolume g s) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (t - s)))
      (g := fun _ => (Module.finrank ℝ E : ℝ) / 2)
      (hiinner.sub (integrable_const _)) (integrable_const _),
      integral_sub
        (f := fun x => ∫ y, Real.negMulLog (K x t y s) ∂sliceVolume g s)
        (g := fun _ => (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (t - s)))
        hiinner (integrable_const _)]
    simp
  have hscale :
      Real.log (4 * Real.pi * τ) =
        Real.log (4 * Real.pi * (t - s)) + Real.log (τ / (t - s)) := by
    have hpi : 4 * Real.pi ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    rw [Real.log_mul hpi hτ.ne', Real.log_mul hpi (sub_pos.mpr hst).ne',
      Real.log_div hτ.ne' (sub_pos.mpr hst).ne']
    ring
  rw [hnavg]
  change _ ≤ densityNashEntropy (g s) τ ρ
  rw [densityNashEntropy_eq_integral_negMulLog_of_integral_eq_one (g s) hτ hρc hρmass, hscale]
  change _ ≤ ∫ y, Real.negMulLog (ρ y)
    ∂riemannianVolumeMeasure (I := I) (M := M) (g s) at hconc
  linarith only [hconc]

end RicciFlow.Bamler.Entropy
