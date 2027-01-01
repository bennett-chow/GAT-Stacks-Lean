/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import DifferentialGeometry.Geometry.Operator.Scaling
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-! # Normalization and time scaling of the actual canonical metric family

Here `gradientRicciSoliton g f σ` means `Ric + Hess f = (σ / 2) g`.
For `σ > 0`, normalize the metric to `σ g` and shift the potential by a constant.
The genuine normalized canonical family at `t` is `σ` times the original family
at `t / σ`. On `Iio 1` both times belong to their canonical Ricci-flow domains.
The all-real identity also covers the actual constant fallback branches; it
asserts no Ricci-flow regularity across or outside the canonical domain.

Reference: MSM293, Chapter-01.tex, `I-Ricci Soliton Equation Unified` and
`I-Canonical Form GRS`. The latter uses `τ(t) = 1 - λ t`, with `σ = λ` here.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem normalized_shift_gradient
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (x : M) :
    gradFun (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) x =
      σ⁻¹ • gradFun g f x := by
  have scaled := gradientFun_scale (I := I) σ hσ g
    ((f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) : M → ℝ) x
  change gradFun (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) x =
    σ⁻¹ • gradFun g (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) x at scaled
  rw [scaled]
  apply congrArg (fun v : TangentSpace I x => σ⁻¹ • v)
  change gradFun g ((f : M → ℝ) + (fun _ : M => c)) x = gradFun g f x
  rw [gradFun_add g ((f.contMDiff x).mdifferentiableAt (by simp))
    (mdifferentiableAt_const (c := c)), gradFun_const]
  exact add_zero _

/-- The chosen autonomous gradient flows agree after the actual inverse metric scaling. -/
theorem canonicalFlowMap_scaleMetric_add_const_of_normalized
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f σ)
    (hσ : 0 < σ) (c : ℝ)
    (hn : normalizedGradientRicciSoliton (scaleMetric σ hσ g)
      (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯)) (s : ℝ) (x : M) :
    canonicalFlowMap (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) 1
      hn.1 hn.2.1 s x = canonicalFlowMap g f σ hg hsol (s / σ) x := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let V := fun y : M => gradFun (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) y
  have fields : V = σ⁻¹ • (fun y : M => gradFun g f y) := by
    funext y
    exact normalized_shift_gradient g f hσ c y
  have oldCurve : IsMIntegralCurve
      (fun r : ℝ => canonicalFlowMap g f σ hg hsol r x) (fun y => gradFun g f y) := by
    unfold canonicalFlowMap
    exact curveAt_integralCurve _ _ x
  have rescaled : IsMIntegralCurve
      (fun r : ℝ => canonicalFlowMap g f σ hg hsol (r / σ) x) V := by
    rw [fields]
    simpa only [Function.comp_def, div_eq_mul_inv] using oldCurve.comp_mul σ⁻¹
  have chosen : IsMIntegralCurve
      (fun r : ℝ => canonicalFlowMap (scaleMetric σ hσ g)
        (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) 1 hn.1 hn.2.1 r x) V := by
    unfold canonicalFlowMap
    exact curveAt_integralCurve _ _ x
  have regular := (DifferentialGeometry.Geometry.Connection.gradFun_contMDiff_total_section
    (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯).contMDiff).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have initial : canonicalFlowMap (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) 1
      hn.1 hn.2.1 0 x = canonicalFlowMap g f σ hg hsol (0 / σ) x := by
    simp only [zero_div, canonicalFlowMap_zero]
  exact congrFun (integralCurve_eq_of_agree_zero V regular chosen rescaled initial) s

/-- The actual bundled canonical diffeomorphisms have the same time reparametrization. -/
theorem canonicalFlowDiffeomorph_scaleMetric_add_const_of_normalized
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f σ)
    (hσ : 0 < σ) (c : ℝ)
    (hn : normalizedGradientRicciSoliton (scaleMetric σ hσ g)
      (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯)) (s : ℝ) :
    canonicalFlowDiffeomorph (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) 1
      hn.1 hn.2.1 s = canonicalFlowDiffeomorph g f σ hg hsol (s / σ) := by
  apply Diffeomorph.ext
  intro x
  simp only [canonicalFlowDiffeomorph_apply]
  exact canonicalFlowMap_scaleMetric_add_const_of_normalized g f σ hg hsol hσ c hn s x

private theorem canonicalFlowParameter_normalization
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    canonicalFlowParameter 1 t / σ = canonicalFlowParameter σ (t / σ) := by
  have cancel : σ * (t / σ) = t := by field_simp [hσ.ne']
  simp [canonicalFlowParameter, hσ.ne', cancel]

/-- The genuine normalized canonical family is the parabolic scaling of the original.
Outside the corresponding canonical domains this also matches their actual constant
fallback values; no smoothness there is asserted. -/
theorem canonicalMetricFamily_scaleMetric_add_const_of_normalized
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f σ)
    (hσ : 0 < σ) (c : ℝ)
    (hn : normalizedGradientRicciSoliton (scaleMetric σ hσ g)
      (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯)) (t : ℝ) :
    canonicalMetricFamily (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) 1
      hn.1 hn.2.1 t = scaleMetric σ hσ (canonicalMetricFamily g f σ hg hsol (t / σ)) := by
  classical
  have cancel : σ * (t / σ) = t := by field_simp [hσ.ne']
  have domain : t / σ ∈ canonicalTimeDomain σ ↔ t ∈ canonicalTimeDomain 1 := by
    simp only [canonicalTimeDomain, mem_ofPred_eq, cancel, one_mul]
  by_cases ht : t ∈ canonicalTimeDomain 1
  · have oldTime := domain.mpr ht
    rw [canonicalMetricFamily_eq _ _ _ _ _ ht,
      canonicalMetricFamily_eq _ _ _ _ _ oldTime]
    unfold canonicalMetric
    rw [canonicalFlowDiffeomorph_scaleMetric_add_const_of_normalized
      g f σ hg hsol hσ c hn (canonicalFlowParameter 1 t),
      canonicalFlowParameter_normalization hσ t]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [Diffeomorph.pullbackMetric_inner, scaleMetric_inner, one_mul, cancel]
    ring
  · have oldTime : t / σ ∉ canonicalTimeDomain σ := fun h => ht (domain.mp h)
    simp only [canonicalMetricFamily, dite_eq_right ht, dite_eq_right oldTime]

/-- The identity holds on the full common open ancient domain, including an open
neighborhood of the closed-slab endpoint zero for ambient time derivatives. -/
theorem canonicalMetricFamily_scaleMetric_add_const_eqOn_Iio
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f σ)
    (hσ : 0 < σ) (c : ℝ)
    (hn : normalizedGradientRicciSoliton (scaleMetric σ hσ g)
      (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯)) :
    EqOn (canonicalMetricFamily (scaleMetric σ hσ g) (f + ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) 1
      hn.1 hn.2.1)
      (fun t => scaleMetric σ hσ (canonicalMetricFamily g f σ hg hsol (t / σ)))
      (Iio (1 : ℝ)) := by
  intro t _ht
  exact canonicalMetricFamily_scaleMetric_add_const_of_normalized g f σ hg hsol hσ c hn t

/-- Normalize the actual complete shrinker, retain its genuine Hamilton-normalized
proof, and identify its canonical metric family at every real time. -/
theorem exists_normalized_canonicalMetricFamily_scaling
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f σ)
    (hσ : 0 < σ) :
    ∃ (C : ℝ) (hn : normalizedGradientRicciSoliton (scaleMetric σ hσ g)
      (f + ContMDiffMap.const (C / σ))),
      ∀ t : ℝ, canonicalMetricFamily (scaleMetric σ hσ g)
        (f + ContMDiffMap.const (C / σ)) 1 hn.1 hn.2.1 t =
          scaleMetric σ hσ (canonicalMetricFamily g f σ hg hsol (t / σ)) := by
  obtain ⟨C, hn⟩ := gradientRicciSoliton_exists_normalized hg hsol hσ
  exact ⟨C, hn, fun t =>
    canonicalMetricFamily_scaleMetric_add_const_of_normalized g f σ hg hsol hσ (C / σ) hn t⟩

end DifferentialGeometry.PDE.RicciFlow.Soliton
