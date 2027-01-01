/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.HeatPotentials
/-! # The actual evolving-kernel Fisher endomorphism

The full terminal tangent-space metric representative equals the actual
canonical heat-score gradient. Linearity and self-adjointness are derived;
no chosen-plane invariance or kernel existence is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb

/-- The full tangent-space metric representative of the actual normalized Fisher form. -/
def kernelFisherEndomorphism (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (metricFlatEquiv (g t) x).symm.toLinearMap.comp (kernelFisherForm hK has hst htb x)

omit [I.Boundaryless] in
/-- The actual metric pairing recovers the same Fisher form. -/
theorem kernelFisherEndomorphism_pairing (x : M) (v w : TangentSpace I x) :
    (g t).inner x v (kernelFisherEndomorphism hK has hst htb x w) =
      kernelFisherForm hK has hst htb x v w := by
  rw [(g t).symm]
  change metricFlatEquiv (g t) x ((metricFlatEquiv (g t) x).symm
    (kernelFisherForm hK has hst htb x w)) v = _
  rw [(metricFlatEquiv (g t) x).apply_symm_apply, kernelFisherForm_symm hK has hst htb]

/-- The canonical map's actual terminal gradient is the constructed linear endomorphism. -/
theorem canonicalHeatScore_gradient_eq_endomorphism (x : M) (v : TangentSpace I x) :
    gradientFun (g t) (canonicalHeatScore g K s t x v t) x =
      kernelFisherEndomorphism hK has hst htb x v := by
  apply (metricFlatEquiv (g t) x).injective
  ext w
  change (g t).inner x (gradientFun (g t) (canonicalHeatScore g K s t x v t) x) w = _
  rw [metricFlatEquiv_apply, (g t).symm x _ w, (g t).symm x _ w,
    kernelFisherEndomorphism_pairing hK has hst htb,
    canonicalHeatScore_terminal_pairing hK has hst htb,
    kernelFisherForm_symm hK has hst htb]

omit [I.Boundaryless] in
/-- Self-adjointness holds in the terminal metric, without an ambient metric change. -/
theorem kernelFisherEndomorphism_selfAdjoint (x : M) (v w : TangentSpace I x) :
    (g t).inner x v (kernelFisherEndomorphism hK has hst htb x w) =
      (g t).inner x (kernelFisherEndomorphism hK has hst htb x v) w := by
  rw [(g t).symm x _ w, kernelFisherEndomorphism_pairing,
    kernelFisherEndomorphism_pairing, kernelFisherForm_symm]

omit [I.Boundaryless] in
/-- The full square is formed before any selected-plane compression. -/
theorem kernelFisherEndomorphism_square_pairing (x : M) (v w : TangentSpace I x) :
    let A := kernelFisherEndomorphism hK has hst htb x
    (g t).inner x (A v) (A w) = (g t).inner x v (A (A w)) :=
  (kernelFisherEndomorphism_selfAdjoint hK has hst htb x v _).symm

omit [I.Boundaryless] in
/-- Actual scalar evolution is additive in the frozen vector on the entire physical interval. -/
theorem canonicalHeatScore_add (x : M) (v w : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) :
    canonicalHeatScore g K s t x (v+w) r =
      canonicalHeatScore g K s t x v r + canonicalHeatScore g K s t x w r := by
  funext y
  let := hK.isProbabilityMeasure_conjugate has hr.1 (hr.2.trans htb) y
  have he : kernelScore K t s x (v+w) =
      fun z => kernelScore K t s x v z + kernelScore K t s x w z :=
    funext (kernelScore_add K t s x v w)
  have hi (η : TangentSpace I x) : Integrable (kernelScore K t s x η)
      (conjugateKernelMeasure g K r y s) :=
    (kernelScore_contMDiff hK has hst htb x η).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [canonicalHeatScore, Pi.add_apply]
  rw [he, hK.kernelEvolution_eq_integral has hr.1 (hr.2.trans htb),
    hK.kernelEvolution_eq_integral has hr.1 (hr.2.trans htb),
    hK.kernelEvolution_eq_integral has hr.1 (hr.2.trans htb), integral_add (hi v) (hi w)]
  ring

omit hK has hst htb [I.Boundaryless] in
/-- Real scaling of the frozen tangent is respected even by the totalized integral. -/
theorem canonicalHeatScore_smul (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) (c r : ℝ) :
    canonicalHeatScore g K s t x (c • v) r = c • canonicalHeatScore g K s t x v r := by
  funext y
  have he : kernelScore K t s x (c • v) = fun z => c*kernelScore K t s x v z :=
    funext (kernelScore_smul K t s x c v)
  simp only [canonicalHeatScore, Pi.smul_apply, smul_eq_mul]
  rw [he, kernelEvolution_const_mul]
  ring

omit [I.Boundaryless] in
/-- Every actual physical-time slice is smooth, including the initial and terminal slices. -/
theorem canonicalHeatScore_slice_contMDiff (x : M) (v : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) : ContMDiff I 𝓘(ℝ) ∞ (canonicalHeatScore g K s t x v r) :=
  contMDiffOn_univ.mp ((canonicalHeatScore_contMDiffOn hK has hst htb x v).comp
    (contMDiffOn_const.prodMk contMDiffOn_id) (s := (univ : Set M))
    (fun _ _ => ⟨hr, mem_univ _⟩))

/-- The actual Fisher endomorphism is a positive contraction on the full tangent space. -/
theorem kernelFisherEndomorphism_bounds (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    let A := kernelFisherEndomorphism hK has hst htb x
    0 ≤ (g t).inner x v (A v) ∧
      (g t).inner x (A v) (A v) ≤ (g t).inner x v (A v) ∧
      (g t).inner x v (A v) ≤ (g t).inner x v v := by
  dsimp only
  rw [kernelFisherEndomorphism_pairing hK has hst htb]
  refine ⟨kernelFisherForm_nonneg hK has hst htb x v, ?_,
    kernelFisherForm_le_metric hK hg has hst htb hSR x v⟩
  rw [← canonicalHeatScore_gradient_eq_endomorphism hK has hst htb]
  exact canonicalHeatScoreGram_terminal_le_fisher hK hg has hst htb hSR x v
end RicciFlow.Bamler.Score
