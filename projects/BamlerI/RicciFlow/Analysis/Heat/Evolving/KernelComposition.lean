/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import Mathlib.MeasureTheory.Integral.Prod
/-!
# Actual evolution composition for one supplied kernel

Fubini and the actual density composition identify the integral. The terminal
transition is Dirac. This is a consequence of hK, not a kernel constructor.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Actual evolution composition with a Dirac transition at the terminal endpoint. -/
theorem IsEvolvingHeatKernel.integral_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s < r)
    (hrt : r ≤ t) (htb : t ≤ b) (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    (∫ y, kernelEvolution g K s φ r y ∂conjugateKernelMeasure g K t x r) =
      kernelEvolution g K s φ t x := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  rcases hrt.eq_or_lt with heq | hrt
  · subst r
    rw [conjugateKernelMeasure_self,integral_dirac]
  · let : IsFiniteMeasure (sliceVolume g s) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
    let : IsFiniteMeasure (sliceVolume g r) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
    have hsrK := (hK.smooth.contMDiff_spatial has hsr (hrt.le.trans htb)).continuous
    have hrtK : Continuous (fun y => K x t y r) :=
      (hK.smooth.contMDiff_spatial (has.trans hsr.le) hrt htb).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hc : Continuous (fun yz : M × M => K x t yz.1 r * K yz.1 r yz.2 s * φ yz.2) :=
      (hrtK.comp continuous_fst).mul hsrK |>.mul (hφ.comp continuous_snd)
    have hi := hc.integrable_of_hasCompactSupport
      (μ := (sliceVolume g r).prod (sliceVolume g s)) (HasCompactSupport.of_compactSpace _)
    rw [← hK.kernelEvolution_eq_integral (has.trans hsr.le) hrt.le htb,
      kernelEvolution,ite_eq_right hrt.ne']
    simp_rw [kernelEvolution,ite_eq_right hsr.ne',← integral_const_mul]
    calc
      (∫ y, ∫ z, K x t y r * (K y r z s * φ z) ∂sliceVolume g s ∂sliceVolume g r) =
          ∫ z, ∫ y, K x t y r * K y r z s * φ z ∂sliceVolume g r ∂sliceVolume g s := by
        simp_rw [← mul_assoc]
        exact integral_integral_swap hi
      _ = ∫ z, K x t z s * φ z ∂sliceVolume g s := by
        apply integral_congr_ae
        filter_upwards with z
        rw [integral_mul_const,← hK.composition s r t has hsr hrt htb x z]
      _ = kernelEvolution g K s φ t x := by
        rw [kernelEvolution,ite_eq_right (hsr.trans hrt).ne']
end RicciFlow.Analysis.Heat.Evolving
