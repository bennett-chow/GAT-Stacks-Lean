/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.DirichletForm
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
/-! # Actual canonical Gram forms at every physical time

The same supplied heat kernel and the frozen initial score determine every form.
Terminal comparison uses the full ambient Fisher endomorphism.
-/
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
namespace RicciFlow.Bamler.Score
include hK hg has hst htb
/-- The actual conjugate-kernel mean of the canonical Gram pairing. -/
def canonicalHeatScoreGramForm (x : M) {r : ℝ} (hr : r ∈ Icc s t) :
    LinearMap.BilinForm ℝ (TangentSpace I x) := by
  let L := canonicalHeatScoreGradientMap hK has hst htb x hr
  let B (y : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    (metricFlatEquiv (g r) y).toLinearMap.compl₁₂ (L y) (L y)
  have hi (v w : TangentSpace I x) : Integrable (fun y => B y v w)
      (conjugateKernelMeasure g K t x r) :=
    integrable_canonicalHeatScoreGram hK hg has hst htb x v w hr
  refine LinearMap.mk₂ ℝ (fun v w => ∫ y, B y v w ∂conjugateKernelMeasure g K t x r)
    ?_ ?_ ?_ ?_
  · intro u v w
    simp only [map_add, LinearMap.add_apply]
    exact integral_add (hi u w) (hi v w)
  · intro c v w
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, integral_const_mul]
  · intro u v w
    simp only [map_add]
    exact integral_add (hi u v) (hi u w)
  · intro c v w
    simp only [map_smul, smul_eq_mul, integral_const_mul]

/-- Evaluation is the literal same-kernel Gram expectation. -/
@[simp] theorem canonicalHeatScoreGramForm_apply (x : M) {r : ℝ} (hr : r ∈ Icc s t)
    (v w : TangentSpace I x) :
    canonicalHeatScoreGramForm hK hg has hst htb x hr v w =
      ∫ y, canonicalHeatScoreGram g K s t x v w r y ∂conjugateKernelMeasure g K t x r := rfl

/-- Symmetry of the actual Gram expectation. -/
theorem canonicalHeatScoreGramForm_symm (x : M) {r : ℝ} (hr : r ∈ Icc s t) :
    (canonicalHeatScoreGramForm hK hg has hst htb x hr).IsSymm := by
  refine ⟨fun v w => ?_⟩
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => (g r).symm y _ _)

/-- At the initial endpoint the form agrees with the canonical Dirichlet form. -/
theorem canonicalHeatScoreGramForm_initial (x : M) :
    canonicalHeatScoreGramForm hK hg has hst htb x (r := s) ⟨le_rfl, hst.le⟩ =
      canonicalHeatScoreDirichletForm hK hg has hst htb x := by
  ext v w
  rfl

/-- Terminal Dirac evaluation retains the full ambient Fisher square. -/
theorem canonicalHeatScoreGramForm_terminal (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreGramForm hK hg has hst htb x (r := t) ⟨hst.le, le_rfl⟩ v w =
      (g t).inner x (kernelFisherEndomorphism hK has hst htb x v)
        (kernelFisherEndomorphism hK has hst htb x w) := by
  change (∫ y, canonicalHeatScoreGram g K s t x v w t y
    ∂conjugateKernelMeasure g K t x t) = _
  rw [conjugateKernelMeasure_self, integral_dirac]
  simp only [canonicalHeatScoreGram, canonicalHeatScore_gradient_eq_endomorphism hK has hst htb]

include hSR in
/-- Gradient contraction compares every mean Gram form with its actual terminal value. -/
theorem canonicalHeatScoreGramForm_terminal_le (x : M) {r : ℝ} (hr : r ∈ Icc s t)
    (v : TangentSpace I x) :
    let A := kernelFisherEndomorphism hK has hst htb x
    (g t).inner x (A v) (A v) ≤ canonicalHeatScoreGramForm hK hg has hst htb x hr v v := by
  dsimp only
  rw [← canonicalHeatScore_gradient_eq_endomorphism hK has hst htb,
    canonicalHeatScoreGramForm_apply]
  simp only [canonicalHeatScoreGram]
  simp_rw [canonicalHeatScore_eq_evolution]
  rw [← hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb]
  exact kernelEvolution_gradient_sq_le hK hg has hr.1 hr.2 htb _
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v))
    (fun q hq => hSR q ⟨hr.1.trans_lt hq.1, hq.2⟩) x
end RicciFlow.Bamler.Score
