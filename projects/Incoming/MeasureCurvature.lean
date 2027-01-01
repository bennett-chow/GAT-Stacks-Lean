/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the scalar equation and its volume measures.
-/
import CanonicalMeasure
import ScalarMeasure
import RicciFlow.Analysis.Complex.CanonicalPotentialReferenceVolumeRicci

/-! # Compute the slope using a density of the prescribed measure

An almost everywhere comparison of the densities suffices here because
the chart measures use Haar measure and both densities are continuous on
a neighborhood. The logarithmic curvature is then computed in that chart.
-/

noncomputable section
open Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [FiniteDimensional ℂ F] [T2Space V] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- A smooth log density of the same measure agrees near the center
with the log of the explicit fixed-chart density. -/
theorem log_density_germ (E : Module.Basis Iₙ ℂ F)
    (h : SmoothRiemannianMetric II V) {R : V → ℝ} (hR : Continuous R)
    (v : V) (P : F → ℝ) (hP : ContDiffAt ℝ ∞ P (chartAt F v v))
    (he : HasVolumeGerm (adaptedVolume h R) E v (Real.exp ∘ P)) :
    P =ᶠ[𝓝 (chartAt F v v)] Real.log ∘ adaptedDensity E h R v := by
  let b := chartAt F v
  let e := complexRealBasis (E := F) E
  let D := adaptedDensity E h R v
  obtain ⟨s, hs, hv, he⟩ := he
  have hmap := map_adapted_density E h hR v
  dsimp only at hmap
  rw [hmap] at he
  have hc : ∀ᶠ z in 𝓝 (b v), ContinuousAt P z :=
    ((hP.of_le (m := 1) (by simp)).eventually (by simp)).mono (fun _ hz => hz.continuousAt)
  obtain ⟨t, hsub, ht, htv⟩ := mem_nhds_iff.mp hc
  let U := t ∩ (s ∩ b.target)
  have hU : IsOpen U := ht.inter (hs.inter b.open_target)
  have hvU : b v ∈ U := ⟨htv, hv, b.map_source (mem_chart_source F v)⟩
  have hUt : U ⊆ b.target := fun _ hx => hx.2.2
  have hUs : U ⊆ s := fun _ hx => hx.2.1
  have hp : ContinuousOn (Real.exp ∘ P) U :=
    Real.continuous_exp.comp_continuousOn
      (fun _ hx => (show ContinuousAt P _ from hsub hx.1).continuousWithinAt)
  have hd : ContinuousOn D U := by
    apply ContinuousOn.mono _ hUt
    exact (hR.comp_continuousOn b.symm.continuousOn).mul
      (continuousOn_const.mul (MixedTrace.chartGramDensity_continuousOn h b
        (IsManifold.chart_mem_maximalAtlas v) e))
  have heU := congrArg (fun ν : Measure F => ν.restrict U) he
  rw [Measure.restrict_restrict hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
    inter_eq_self_of_subset_left hUs, restrict_withDensity hU.measurableSet,
    restrict_withDensity hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
    inter_eq_self_of_subset_left hUt] at heU
  have hae : (fun z => ENNReal.ofReal (D z)) =ᵐ[e.addHaar.restrict U]
      (fun z => ENNReal.ofReal ((Real.exp ∘ P) z)) :=
    (withDensity_eq_iff_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp_aemeasurable (hd.aemeasurable hU.measurableSet))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hp.aemeasurable hU.measurableSet))).mp heU
  have hall := Measure.eqOn_open_of_ae_eq hae hU
    (ENNReal.continuous_ofReal.comp_continuousOn hd)
    (ENNReal.continuous_ofReal.comp_continuousOn hp)
  filter_upwards [hU.eventually_mem hvU] with z hz
  have heq : ENNReal.ofReal (D z) = ENNReal.ofReal (Real.exp (P z)) := hall hz
  have hn : 0 < D z := ENNReal.ofReal_pos.mp (heq.symm ▸ ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have eq := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hn.le, ENNReal.toReal_ofReal (Real.exp_pos _).le] at eq
  change P z = Real.log (D z)
  rw [eq, Real.log_exp]

/-- A measure identity identifies the chart curvature, because we have
equality on an open neighborhood before differentiating. -/
theorem measure_curvature (E : Module.Basis Iₙ ℂ F)
    (h : SmoothRiemannianMetric II V) {R : V → ℝ} (hR : Continuous R)
    (v : V) (P : F → ℝ) (hP : ContDiffAt ℝ ∞ P (chartAt F v v))
    (he : HasVolumeGerm (adaptedVolume h R) E v (Real.exp ∘ P))
    (u w : TangentSpace II v) :
    modelDdc P (chartAt F v v) u w =
      modelDdc (Real.log ∘ adaptedDensity E h R v) (chartAt F v v) u w := by
  have hg := log_density_germ E h hR v P hP he
  unfold modelDdc
  rw [(hg.fderiv (𝕜 := ℝ)).fderiv_eq]

end MMPCheck
end
