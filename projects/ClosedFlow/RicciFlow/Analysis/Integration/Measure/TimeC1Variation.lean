/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation

/-!
# Moving-volume differentiation at C1 time regularity

Only joint continuity and a continuous first time derivative of the integrand
are required. No spatial or mixed derivative is introduced. All measures and
volume-variation terms are those of the actual smooth metric family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Integral.Measure
/-- A scalar function with only a continuous time derivative can be localized
without imposing any spatial or mixed derivative. -/
theorem exists_functionRegularAt_eventuallyEq_of_timeC1
    {M : Type*} [TopologicalSpace M] {f : ℝ → M → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hfd : ContinuousOn (fun p : ℝ × M => deriv (fun s => f s p.2) p.1) (U ×ˢ univ))
    (hft : ∀ x, ∀ s ∈ U, DifferentiableAt ℝ (fun r => f r x) s) :
    ∃ f' : ℝ → M → ℝ, FunctionRegularAt f' t ∧ f' =ᶠ[𝓝 t] f := by
  obtain ⟨ρ, hρ, hρmem, hρeq⟩ := exists_time_retract hU ht
  let f' := fun s x => f (ρ s) x
  have hinner : Continuous (fun p : ℝ × M => (ρ p.1,p.2)) :=
    (hρ.continuous.comp continuous_fst).prodMk continuous_snd
  have hder (s : ℝ) (x : M) : deriv (fun r => f' r x) s =
      deriv (fun r => f r x) (ρ s) * deriv ρ s :=
    ((hft x (ρ s) (hρmem s)).hasDerivAt.comp s
      ((hρ.differentiable (by simp)) s).hasDerivAt).deriv
  refine ⟨f',⟨?_,?_,?_⟩,?_⟩
  · intro x s
    exact ((hft x (ρ s) (hρmem s)).comp s ((hρ.differentiable (by simp)) s)).hasDerivAt
  · exact hf.comp_continuous hinner (fun p => ⟨hρmem p.1, mem_univ _⟩)
  · simp_rw [hder]
    exact (hfd.comp_continuous hinner (fun p => ⟨hρmem p.1, mem_univ _⟩)).mul
      ((hρ.continuous_deriv (by simp)).comp continuous_fst)
  · filter_upwards [hρeq] with s hs
    simp only [f', hs]
end DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local volume variation requires only joint continuity and a continuous time
derivative of the integrand. No spatial or mixed derivative is assumed. -/
theorem first_variation_of_volume_timeC1
    {g : ℝ → SmoothRiemannianMetric I M} {f : ℝ → M → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hfd : ContinuousOn (fun p : ℝ × M => deriv (fun s => f s p.2) p.1) (U ×ˢ univ))
    (hft : ∀ x, ∀ s ∈ U, DifferentiableAt ℝ (fun r => f r x) s) :
    HasDerivAt (fun r => ∫ x,f r x ∂riemannianMeasureFamily g r)
      (∫ x,deriv (fun r => f r x) t +
        (1/2) * traceTimeDerivMetric I g t x * f t x ∂riemannianMeasureFamily g t) t := by
  obtain ⟨g', hg', hgeq⟩ := exists_metricFamilyRegularAt_eventuallyEq hU ht hg
  obtain ⟨f', hf', hfeq⟩ := exists_functionRegularAt_eventuallyEq_of_timeC1 hU ht hf hfd hft
  have h := first_variation_of_volume hg' hf'
  have hgt : g' t = g t := hgeq.eq_of_nhds
  have hft' : f' t = f t := hfeq.eq_of_nhds
  have hdt (x : M) : deriv (fun r => f' r x) t = deriv (fun r => f r x) t := by
    apply EventuallyEq.deriv_eq
    filter_upwards [hfeq] with r hr
    rw [hr]
  have he : (fun r => ∫ x,f' r x ∂riemannianMeasureFamily g' r) =ᶠ[𝓝 t]
      (fun r => ∫ x,f r x ∂riemannianMeasureFamily g r) := by
    filter_upwards [hgeq, hfeq] with r hr hr'
    simp only [riemannianMeasureFamily_def, hr, hr']
  apply (h.congr_deriv _).congr_of_eventuallyEq he.symm
  rw [show riemannianMeasureFamily g' t = riemannianMeasureFamily g t by
    simp only [riemannianMeasureFamily_def, hgt]]
  apply integral_congr_ae
  filter_upwards with x
  rw [hdt x, hft',traceTimeDerivMetric_eq_of_eventuallyEq hgeq x]
end DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Signed moving-volume pairing at only C1 time regularity. Spatial regularity
is unnecessary for this differentiation step. -/
theorem first_variation_of_pairing_timeC1
    {g : ℝ → SmoothRiemannianMetric I M} {u v : ℝ → M → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hud : ContinuousOn (fun p : ℝ × M => deriv (fun s => u s p.2) p.1) (U ×ˢ univ))
    (hut : ∀ x, ∀ s ∈ U, DifferentiableAt ℝ (fun r => u r x) s)
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ))
    (hvd : ContinuousOn (fun p : ℝ × M => deriv (fun s => v s p.2) p.1) (U ×ˢ univ))
    (hvt : ∀ x, ∀ s ∈ U, DifferentiableAt ℝ (fun r => v r x) s) :
    HasDerivAt (fun r => ∫ x,u r x * v r x ∂riemannianMeasureFamily g r)
      (∫ x,deriv (fun r => u r x) t * v t x +u t x * deriv (fun r => v r x) t +
        (1/2) * traceTimeDerivMetric I g t x * (u t x * v t x) ∂riemannianMeasureFamily g t) t := by
  have hd (r : ℝ) (hr : r ∈ U) (x : M) :
      deriv (fun q => u q x * v q x) r =
        deriv (fun q => u q x) r * v r x +u r x * deriv (fun q => v q x) r :=
    deriv_fun_mul (hut x r hr) (hvt x r hr)
  have hcd : ContinuousOn
      (fun p : ℝ × M => deriv (fun q => u q p.2 * v q p.2) p.1) (U ×ˢ univ) :=
    ((hud.mul hv).add (hu.mul hvd)).congr (fun p hp => hd p.1 hp.1 p.2)
  have h := first_variation_of_volume_timeC1 hU ht hg (hu.mul hv) hcd
    (fun x r hr => (hut x r hr).mul (hvt x r hr))
  apply h.congr_deriv
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only [Pi.mul_apply]
    rw [hd t ht x])
end DifferentialGeometry.Integral.Measure
