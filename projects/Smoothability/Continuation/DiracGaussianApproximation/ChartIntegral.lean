import Continuation.DiracGaussianApproximation.Polynomial
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact change of variables through the supplied original chart and density. -/
noncomputable section
open Set MeasureTheory
namespace GaussianFourier
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace V := borel V
private local instance modelBorelSpace : BorelSpace V := ⟨rfl⟩
variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual chart measure identity gives an exact integral identity for a target vanishing
outside the chart, retaining its original density as a factor. -/
theorem integral_eq_chart_pullback
    (e : OpenPartialHomeomorph V M) (μ : Measure M) (J : V → ℝ)
    (hJ : ContinuousOn J e.source) (hJpos : ∀ v ∈ e.source, 0 ≤ J v)
    (hmap : Measure.map e ((volume.restrict e.source).withDensity
      (fun v => ENNReal.ofReal (J v))) = μ.restrict e.target)
    (g : M → E) (hg : ContinuousOn g e.target)
    (hz : ∀ y, y ∉ e.target → g y = 0) :
    ∫ y, g y ∂μ = ∫ v in e.source, J v • g (e v) := by
  have he := e.continuousOn.aemeasurable (μ := volume) e.open_source.measurableSet
  have hew := he.mono_ac (withDensity_absolutelyContinuous
    (volume.restrict e.source) (fun v => ENNReal.ofReal (J v)))
  have hgm : AEStronglyMeasurable g (Measure.map e
      ((volume.restrict e.source).withDensity (fun v => ENNReal.ofReal (J v)))) := by
    rw [hmap]
    exact hg.aestronglyMeasurable e.open_target.measurableSet
  calc
    ∫ y, g y ∂μ = ∫ y in e.target, g y ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ y, g y ∂Measure.map e
        ((volume.restrict e.source).withDensity (fun v => ENNReal.ofReal (J v))) := by
      rw [hmap]
    _ = ∫ v, g (e v) ∂(volume.restrict e.source).withDensity
        (fun v => ENNReal.ofReal (J v)) := integral_map hew hgm
    _ = ∫ v in e.source, (ENNReal.ofReal (J v)).toReal • g (e v) :=
      integral_withDensity_eq_integral_toReal_smul₀
        (hJ.aemeasurable e.open_source.measurableSet).ennreal_ofReal
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
    _ = ∫ v in e.source, J v • g (e v) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with v hv
      rw [ENNReal.toReal_ofReal (hJpos v hv)]

end GaussianFourier
