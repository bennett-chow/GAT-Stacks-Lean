/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.WassersteinContraction
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Bamler.Entropy.NashRicci

/-! # Physical three-distance comparison through actual heat columns -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual source distance is bounded by two earlier root moments and the
later physical point distance. Both measures are the original heat columns;
contraction is derived from the Ricci equation on the same source. -/
theorem actual_heat_columns_three_distance_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a r ⊆ D.regular) (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b)
    (v₁ v₂ y₁ y₂ : M) :
    (riemannianEDistOf (S.family.metric s) y₁ y₂).toReal ≤
      Real.sqrt (∫ w, (riemannianEDistOf (S.family.metric s) y₁ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₁ s) +
      (riemannianEDistOf (S.family.metric r) v₁ v₂).toReal +
      Real.sqrt (∫ w, (riemannianEDistOf (S.family.metric s) y₂ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₂ s) := by
  let ν₁ := conjugateKernelProbability S.family.metric K hK has hsr.le hrb v₁
  let ν₂ := conjugateKernelProbability S.family.metric K hK has hsr.le hrb v₂
  let δ₁ := (Measure.dirac y₁).toProbabilityMeasure
  let δ₂ := (Measure.dirac y₂).toProbabilityMeasure
  have ht₁ := riemannianWassersteinOne_toReal_triangle (S.family.metric s) δ₁ ν₁ δ₂
  have ht₂ := riemannianWassersteinOne_toReal_triangle (S.family.metric s) ν₁ ν₂ δ₂
  have hd₁ := riemannianWassersteinOne_dirac_toReal_le_sqrt_secondMoment
    (S.family.metric s) ν₁ y₁
  have hd₂ := riemannianWassersteinOne_dirac_toReal_le_sqrt_secondMoment
    (S.family.metric s) ν₂ y₂
  have hd₂' : (riemannianWassersteinOne (S.family.metric s) ν₂ δ₂).toReal ≤
      Real.sqrt (∫ w, (riemannianEDistOf (S.family.metric s) y₂ w).toReal ^ 2
        ∂(ν₂ : Measure M)) := by
    rw [riemannianWassersteinOne_comm]
    exact hd₂
  have hSR (q : ℝ) (hq : q ∈ Ioo s r) (v : M) (V : TangentSpace I v) :
      -2 * ricciTensor (S.family.metric q) v V V ≤
        deriv (fun q' => (S.family.metric q').inner v V V) q := by
    have hd := metricDerivAt S hS ⟨q, hflow ⟨has.trans_lt hq.1, hq.2⟩⟩ v V V
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) v (vec2 V V)) q at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hd.deriv.ge
  have hc := ENNReal.toReal_mono (riemannianEDistOf_ne_top (S.family.metric r) v₁ v₂)
    (hK.wassersteinOne_conjugate_le hg has hsr.le hrb hSR v₁ v₂)
  dsimp only [δ₁, δ₂] at ht₁
  rw [riemannianWassersteinOne_dirac_dirac] at ht₁
  change (riemannianEDistOf (S.family.metric s) y₁ y₂).toReal ≤
    Real.sqrt (∫ w, (riemannianEDistOf (S.family.metric s) y₁ w).toReal ^ 2
      ∂(ν₁ : Measure M)) + (riemannianEDistOf (S.family.metric r) v₁ v₂).toReal +
    Real.sqrt (∫ w, (riemannianEDistOf (S.family.metric s) y₂ w).toReal ^ 2
      ∂(ν₂ : Measure M))
  linarith only [ht₁, ht₂, hd₁, hd₂', hc]

end RicciFlow.VolumeDichotomy
