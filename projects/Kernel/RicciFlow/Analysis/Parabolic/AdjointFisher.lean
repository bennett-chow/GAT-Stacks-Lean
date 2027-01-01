/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.SmoothManifoldDensityScore
import RicciFlow.Analysis.Parabolic.AdjointReverseEstimates
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Fisher upper bound from an actual adjoint density family

For one fixed final time, the same density family supplies all terminal poles.
Its actual adjoint equation and weak Dirac limits produce normalization and
identify the terminal value of a forward heat solution with its initial-density
expectation. Intrinsic C1 regularity then supplies the actual frozen-score
identity. Reverse Poincare and pointwise metric Cauchy--Schwarz give the sharp
Fisher bound, including the zero-information case.

There is no assumed probability law, score centering, expectation derivative,
terminal representation, reverse Poincare inequality or Fisher estimate.
The theorem is conditional on the displayed genuine PDE solutions and endpoint
laws. It does not construct a heat kernel or a solution with the frozen initial
data. The final-time gradient-energy continuity hypothesis remains explicit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Fisher quadratic form of an actual adjoint family is bounded by the
terminal metric under super Ricci evolution. The score and measure are formed
from the same initial density; the given forward solution evolves that frozen
score. Normalization and terminal representation are derived from the PDEs. -/
theorem adjoint_family_fisher_bound
    {a b : ℝ} (hab : a < b) (x₀ : M) (v : TangentSpace I x₀)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k : M → ℝ → M → ℝ) (w : ℝ → M → ℝ)
    (hk : ∀ z : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k z p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k z r y)
    (hheat : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k z t y)
      (-laplacian (LeviCivita (g r)) (g r) (k z r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k z r y) r)
    (ν : M → ℝ → FiniteMeasure M)
    (hν : ∀ z : M, ∀ r ∈ Ioo a b, (ν z r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k z r y)))
    (hleft : ∀ z, Tendsto (ν z) (𝓝[>] a) (𝓝 (ν z a)))
    (hright : ∀ z, Tendsto (ν z) (𝓝[<] b) (𝓝 (diracProba z).toFiniteMeasure))
    (hνa : ∀ z, (ν z a : Measure M) =
      (riemannianMeasureFamily g a).withDensity (fun y => ENNReal.ofReal (k z a y)))
    (hka : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) 1 (fun z : M × M => k z.1 a z.2))
    (hkpos : ∀ z y, 0 < k z a y)
    (hwa : w a = manifoldDensityScore I (fun z y => k z a y) x₀ v)
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2)) (Ioc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    2 * (b-a) * (∫ y, (manifoldDensityScore I (fun z y => k z a y) x₀ v y)^2
      ∂(ν x₀ a : Measure M)) ≤ (g b).inner x₀ v v := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ρ : M → M → ℝ := fun z y => k z a y
  let μ := riemannianMeasureFamily g a
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g a)
  have hρpos : ∀ z y, 0 < ρ z y := hkpos
  have hρ : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) 1 (Function.uncurry ρ) := hka
  have hn (z : M) : (∫ y, ρ z y ∂μ) = 1 := by
    let := adjoint_density_probability hab z g hg (k z) (hk z) (hk₀ z) (hheat z)
      (ν z) (hν z) (hleft z) (hright z)
    have hm : (∫ _y : M, (1 : ℝ) ∂(ν z a : Measure M)) = 1 := by simp
    have hc : Continuous (ρ z) := hρ.continuous.comp (continuous_const.prodMk continuous_id)
    rw [hνa z, integral_withDensity_eq_integral_toReal_smul
      hc.measurable.ennreal_ofReal (by simp)] at hm
    simpa only [ENNReal.toReal_ofReal (hρpos z _).le, smul_eq_mul, mul_one] using hm
  let q := manifoldDensityScore I ρ x₀ v
  let U : M → ℝ := fun z => ∫ y, q y ∂μ.withDensity (fun y => ENNReal.ofReal (ρ z y))
  have hrep : w b = U := by
    funext z
    have h := adjoint_density_heat_value hab z g hg (k z) w (hk z) hw hwc (hk₀ z)
      (hheat z) (ν z) (hν z) (hleft z) (hright z) hforward
    rw [hwa, hνa z] at h
    exact h.symm
  have hcenter : (∫ y, q y ∂(ν x₀ a : Measure M)) = 0 := by
    rw [hνa x₀]
    exact integral_manifoldDensityScore_eq_zero_of_contMDiff μ ρ hρ hkpos hn x₀ v
  have hgrad : (g b).inner x₀ v (gradientFun (g b) (w b) x₀) =
      ∫ y, (q y)^2 ∂(ν x₀ a : Measure M) := by
    rw [hrep, (g b).symm, inner_gradientFun, mvfderiv_real_eq_mfderiv, hνa x₀]
    exact manifold_density_frozen_score_derivative_of_contMDiff μ ρ hρ hkpos hn x₀ v
  have hrev := adjoint_density_reverse_poincare hab x₀ g hg (k x₀) w (hk x₀) hw hwc
    (hk₀ x₀) (hheat x₀) (ν x₀) (hν x₀) (hleft x₀) (hright x₀) hforward hGc Q hgdot hQ
  rw [hwa] at hrev
  change 2 * (b-a) * (g b).inner x₀ (gradientFun (g b) (w b) x₀)
      (gradientFun (g b) (w b) x₀) ≤ (∫ y, (q y)^2 ∂(ν x₀ a : Measure M)) -
        (∫ y, q y ∂(ν x₀ a : Measure M))^2 at hrev
  rw [hcenter, zero_pow (by decide), sub_zero] at hrev
  let A := ∫ y, (q y)^2 ∂(ν x₀ a : Measure M)
  have hA : 0 ≤ A := integral_nonneg (fun y => sq_nonneg (q y))
  have hV := metric_inner_self_nonneg (g b) x₀ v
  have hcs := DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    (g b) x₀ v (gradientFun (g b) (w b) x₀)
  rw [hgrad] at hcs
  change 2 * (b-a) * A ≤ (g b).inner x₀ v v
  by_cases ha : A = 0
  · simpa only [ha, mul_zero] using hV
  · have hap : 0 < A := lt_of_le_of_ne hA (Ne.symm ha)
    apply (mul_le_mul_iff_of_pos_right hap).mp
    have h1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * (b-a) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hrev hV
    dsimp only [A]
    nlinarith

end DifferentialGeometry.Analysis.Parabolic
