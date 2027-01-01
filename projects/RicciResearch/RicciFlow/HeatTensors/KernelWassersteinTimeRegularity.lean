/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPotentialTimeRegularity
import RicciFlow.HeatTensors.KernelScoreVolumeRegularity
import RicciFlow.HeatTensors.WassersteinForm

/-! Joint time and source regularity of the actual transport energy tensor,
including the original outer endpoints. -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ r ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun t => (g t).inner y V V) r)

/-- The actual tensor coefficient with both times and source coordinates
varying, expressed through its score-potential integral. -/
def kernelWassersteinChartCoefficient (p : M) (v w : E) (q : (ℝ × ℝ) × E) : ℝ :=
  ∫ y, kernelScoreTimeChart hK p v q y * kernelPotentialTimeChart hK hg hSR p w q y
    ∂conjugateKernelMeasure g K q.1.2 ((extChartAt I p).symm q.2) q.1.1

/-- On valid times this coefficient is exactly that of the original energy
form, with the same potential and earlier metric. -/
theorem kernelWassersteinChartCoefficient_eq (p : M) (v w : E) (q : (ℝ × ℝ) × E)
    (hq : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b) :
    kernelWassersteinChartCoefficient hK hg hSR p v w q =
      kernelWassersteinForm hK hq.1 hq.2.1 hq.2.2 hg
        (fun r hr => hSR r ⟨lt_of_le_of_lt hq.1 hr.1, lt_of_lt_of_le hr.2 hq.2.2⟩)
        ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm q.2))
        (TensorLieDeriv.tangentConstInChart p w ((extChartAt I p).symm q.2)) := by
  rw [kernelWassersteinForm_eq_score_potential, kernelWassersteinChartCoefficient,
    kernelPotentialTimeChart_eq hK hg hSR p w q hq]
  apply integral_congr_ae
  filter_upwards with y
  rw [kernelScoreTimeChart_apply hK p v q hq]

/-- The same coefficient is an actual L2 pairing for any fixed reference
volume, with its changing density explicitly retained. -/
theorem kernelWassersteinChartCoefficient_eq_inner (qref : SmoothRiemannianMetric I M)
    {σ : ℝ} (hσ : 0 ≤ σ) (p : M) (v w : E) (q : (ℝ × ℝ) × E)
    (hq : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b) :
    kernelWassersteinChartCoefficient hK hg hSR p v w q =
      ⟪scalarHsToLp qref hσ
          (smoothScalarToHs qref σ (kernelScoreVolumeTimeChart qref hK p v q)),
        scalarHsToLp qref hσ
          (smoothScalarToHs qref σ (kernelPotentialTimeChart hK hg hSR p w q))⟫_ℝ := by
  rw [scalarHsToLp_inner_smooth, kernelWassersteinChartCoefficient,
    conjugateKernelMeasure_of_lt g K hq.2.1]
  have hkc : Continuous (fun y => K ((extChartAt I p).symm q.2) q.1.2 y q.1.1) :=
    ((hK.smooth.contMDiff_spatial hq.1 hq.2.1 hq.2.2).comp
      (contMDiff_const.prodMk contMDiff_id (I := I))).continuous
  rw [integral_withDensity_eq_integral_toReal_smul hkc.measurable.ennreal_ofReal (by simp)]
  change (∫ y, _ ∂riemannianVolumeMeasure I M (g q.1.1)) = _
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul qref]
  apply integral_congr_ae
  filter_upwards with y
  rw [kernelScoreVolumeTimeChart_apply qref hK p v q hq,
    kernelScoreTimeChart_apply hK p v q hq]
  simp only [ENNReal.toReal_ofReal (hK.positive _ _ hq.1 hq.2.1 hq.2.2 _ y).le,
    smul_eq_mul]
  ring

/-- The original transport tensor has jointly smooth coefficients in both
heat times and source coordinates, with relative regularity at the outer
endpoints. Its metric-speed interpretation is a separate assertion. -/
theorem kernelWassersteinChartCoefficient_contDiffOn (p : M) (v w : E) :
    ContDiffOn ℝ ∞ (kernelWassersteinChartCoefficient hK hg hSR p v w)
      ({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) := by
  intro q₀ hq₀
  have hσ : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) := by positivity
  let A := scalarHsToLp (g q₀.1.1) hσ
  have hc₀ := kernelScoreVolumeTimeChart_contDiffOn_Hs (g q₀.1.1) hK hg p v 0 q₀ hq₀
  have hp₀ := kernelPotentialTimeChart_contDiffWithinAt_Hs hK hg hSR p w q₀ hq₀ 0
  have hA : ContDiff ℝ ∞ A := A.contDiff
  have hc := hA.comp_contDiffWithinAt hc₀
  have hp := hA.comp_contDiffWithinAt hp₀
  apply (hc.inner ℝ hp).congr
  · intro q hq
    exact kernelWassersteinChartCoefficient_eq_inner hK hg hSR (g q₀.1.1) hσ p v w q hq.1
  · exact kernelWassersteinChartCoefficient_eq_inner hK hg hSR (g q₀.1.1) hσ p v w q₀ hq₀.1

end RicciFlow.HeatTensors
