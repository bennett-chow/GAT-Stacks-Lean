/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointPairing
import RicciFlow.Geometry.Operator.HeatInformation

/-!
# Actual adjoint Bochner and information pairings

The actual smooth gradient energy and positive heat information density are
paired with an actual adjoint solution and the canonical evolving volume.
The actual metric derivative is -2Q; the Ricci and Q terms remain signed.
Joint regularity of the tested energy is proved using the pinned gradient
family theorem, rather than supplied as a separate assumption.

These are interior derivative identities. No endpoint, positivity or mass law
for the adjoint density, kernel producer, or integrated deficit is asserted.
The explicit smooth slice witness only supplies the canonical Hessian section;
it follows already from the given joint smoothness on the open time set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient-energy pairing has the full signed Bochner derivative. -/
theorem adjoint_heat_gradient_energy_hasDerivAt
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k u : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (huf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hheat : ∀ y : M, HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric I g t y * k t y) t)
    (hforward : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (Q : (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q x (vec2 X Y)) t) :
    HasDerivAt (fun r => ∫ y,
      (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y) * k r y
      ∂riemannianMeasureFamily g r)
      (∫ y, (-2 * normSq0S (g t) y 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) huf y) +
        2 * (Q y (vec2 (gradientFun (g t) (u t) y) (gradientFun (g t) (u t) y)) -
          metricRicciAt (g t) y
            (vec2 (gradientFun (g t) (u t) y) (gradientFun (g t) (u t) y)))) * k t y
          ∂riemannianMeasureFamily g t) t := by
  have hG := gradSq_joint g hU hg u hu
  have hpair := integral_mul_hasDerivAt_of_adjoint_heat hU ht g hg
    (u := fun r y => (g r).inner y (gradientFun (g r) (u r) y)
      (gradientFun (g r) (u r) y)) (v := k) hG hk hheat
  apply hpair.congr_deriv
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    exact congrArg (fun z : ℝ => z * k t y)
      (heat_norm_gradient_evolution hU ht g (hu.of_le (by simp)) huf y
        (Q y) (hgdot y) hforward)

/-- The actual information pairing has the full signed logarithmic-Hessian derivative. -/
theorem adjoint_heat_information_hasDerivAt
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k u : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hpos : ∀ r ∈ U, ∀ y : M, 0 < u r y)
    (huf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hheat : ∀ y : M, HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric I g t y * k t y) t)
    (hforward : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (Q : (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q x (vec2 X Y)) t) :
    HasDerivAt (fun r => ∫ y,
      ((g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y) / u r y) * k r y
      ∂riemannianMeasureFamily g r)
      (∫ y, (-2 * u t y * normSq0S (g t) y 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t))
          (fun z => Real.log (u t z))
          (by
            rw [← contMDiffOn_univ]
            exact huf.contMDiffOn.log (fun z _ => (hpos t ht z).ne')) y) +
        2 * u t y *
          (Q y (vec2 (gradientFun (g t) (fun z => Real.log (u t z)) y)
             (gradientFun (g t) (fun z => Real.log (u t z)) y)) -
          metricRicciAt (g t) y
            (vec2 (gradientFun (g t) (fun z => Real.log (u t z)) y)
              (gradientFun (g t) (fun z => Real.log (u t z)) y)))) * k t y
          ∂riemannianMeasureFamily g t) t := by
  have hG := (gradSq_joint g hU hg u hu).div₀ hu (fun p hp => (hpos p.1 hp.1 p.2).ne')
  have hpair := integral_mul_hasDerivAt_of_adjoint_heat hU ht g hg
    (u := fun r y => (g r).inner y (gradientFun (g r) (u r) y)
      (gradientFun (g r) (u r) y) / u r y) (v := k) hG hk hheat
  apply hpair.congr_deriv
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    exact congrArg (fun z : ℝ => z * k t y)
      (heat_information_evolution hU ht g (hu.of_le (by simp)) huf hpos y
        (Q y) (hgdot y) hforward)

end DifferentialGeometry.Analysis.Parabolic
