/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPerelmanWeight

/-! # Literal conversion between the source Perelman weight and its kernel row

These are identities of actual signed integrals. The same original kernel,
metric, pole and time appear on both sides. No new density normalization or
integrability premise is inserted.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The negative signed Perelman weight is exactly |W|-w under the actual
conjugate row, for every signed spatial observable. -/
theorem closedTangent_perelman_negative_weight_integral_eq_conjugate
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    {a b t T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b) (p : M) (W : ℝ) (φ : M → ℝ) :
    (∫ x, -closedTangentPerelmanSignedWeight S K T p W t x*φ x
      ∂riemannianVolumeMeasure I M (S.base.metric t)) =
      ∫ x, (|W|-perelmanDifferentialBracket (S.base.metric t) (T-t)
        (kernelPotential S.base.metric K t T p) x)*φ x
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  have hρ : Continuous (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial hat htT hTb).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt S.base.metric K htT p,
    integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with x
  rw [closedTangent_perelman_weight_eq_bracket S hK hat htT hTb p W x]
  simp only [ENNReal.toReal_ofReal (hK.positive t T hat htT hTb p x).le,smul_eq_mul]
  ring

omit [I.Boundaryless] in
/-- The canonical-volume signed pairing is the literal centered bracket
pairing against the original probability kernel, with no rescaling factor. -/
theorem closedTangent_perelman_signed_weight_integral_eq_conjugate
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    {a b t T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b) (p : M) (W : ℝ) (φ : M → ℝ) :
    (∫ x, φ x*closedTangentPerelmanSignedWeight S K T p W t x
      ∂riemannianVolumeMeasure I M (S.base.metric t)) =
      ∫ x, (perelmanDifferentialBracket (S.base.metric t) (T-t)
        (kernelPotential S.base.metric K t T p) x-|W|)*φ x
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  have point (x : M) : φ x*closedTangentPerelmanSignedWeight S K T p W t x =
      -(-closedTangentPerelmanSignedWeight S K T p W t x*φ x) := by ring
  simp_rw [point]
  rw [integral_neg,closedTangent_perelman_negative_weight_integral_eq_conjugate S hK
    hat htT hTb p W φ,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  ring

end RicciFlow.VolumeDichotomy
