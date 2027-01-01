/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.RegularDomain.Integral
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity
import DifferentialGeometry.Geometry.Operator.GradientPullback

/-! # Exact finite energy for the retained regular-domain test -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {m : ℕ} {H M : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (SublevelSpace f a) :=
  borel (SublevelSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The actual sublevel metric preserves the original pointwise gradient energy,
including at the boundary. -/
theorem normGradSqFun_regular_sublevel (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    letI := manifoldSublevelEuclidean_isManifold I f a hf hr
    ∀ x : SublevelSpace f a,
      normGradSqFun (sublevelMetric I g f a hf hr) (fun y => ψ y.val) x =
        normGradSqFun g ψ x.val := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  let := manifoldSublevelEuclidean_isManifold I f a hf hr
  intro x
  exact normGradSqFun_eq_of_pullback_inner (sublevelMetric I g f a hf hr) g
    (Subtype.val : SublevelSpace f a → M) x
    ((contMDiff_manifoldSublevelEuclideanInclusion I f a hf hr).mdifferentiableAt (by simp))
    (sublevelMetric_inner I g f a hf hr x)
    (mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hr x).2 ψ
    (hψ.mdifferentiableAt (by simp))

/-- The same compact smooth test has finite original and subdomain energies,
and those energies agree exactly. -/
theorem integrable_energy_regular_sublevel (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ {x | f x ≤ a}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    letI := manifoldSublevelEuclidean_isManifold I f a hf hr
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    Integrable (normGradSqFun g ψ) (riemannianVolumeMeasure I M g) ∧
      Integrable (normGradSqFun (sublevelMetric I g f a hf hr) (fun y => ψ y.val))
        (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
          (SublevelSpace f a) (sublevelMetric I g f a hf hr)) ∧
      (∫ x, normGradSqFun (sublevelMetric I g f a hf hr) (fun y => ψ y.val) x
        ∂riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
          (SublevelSpace f a) (sublevelMetric I g f a hf hr)) =
      ∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  let := manifoldSublevelEuclidean_isManifold I f a hf hr
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  have henergy : Integrable (normGradSqFun g ψ) (riemannianVolumeMeasure I M g) := by
    change Integrable (fun x => g.inner x (gradientFun g ψ x) (gradientFun g ψ x))
      (riemannianVolumeMeasure I M g)
    simpa only [one_mul] using
      integrable_weighted_gradient_energy_of_smooth_compactSupport g hψ hcψ
        (continuous_const (y := (1 : ℝ)))
  have hfun : normGradSqFun (sublevelMetric I g f a hf hr) (fun y => ψ y.val) =
      fun x : SublevelSpace f a => normGradSqFun g ψ x.val :=
    funext (normGradSqFun_regular_sublevel I g f a hf hr ψ hψ)
  refine ⟨henergy, ?_, ?_⟩
  · rw [hfun]
    exact (integrable_regular_sublevel_iff I g f a hf hr _).mpr henergy.integrableOn
  · rw [hfun]
    apply integral_regular_sublevel_of_support I g f a hf hr
    exact (subset_tsupport _).trans
      ((RicciFlow.Geometry.Operator.tsupport_inner_gradientFun_self_subset g ψ).trans hsψ)
end RicciFlow.Analysis.Sobolev
