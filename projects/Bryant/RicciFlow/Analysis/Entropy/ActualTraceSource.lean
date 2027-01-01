/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Entropy.TraceEvolution
import RicciFlow.Analysis.Entropy.ConjugateEntropySource
import RicciFlow.Analysis.Parabolic.LiYau.QuadraticSource

/-! # The actual Perelman trace and its quadratic evolution inequality -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The unscaled Perelman trace, in the actual slice metric. -/
def slicePerelmanTrace (g : SmoothRiemannianMetric I M) (u : M → ℝ) (τ : ℝ) : M → ℝ :=
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  fun x => 2 * laplacian (LeviCivita g) g f x -
    g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x

variable [I.Boundaryless] [T2Space M]

/-- The actual Ricci flow and conjugate equation supply a quadratic trace
inequality. The potential gradient is retained explicitly in the source. -/
theorem actual_perelman_trace_quadratic_source
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn g (Icc a b)) (hn : 0 < Module.finrank ℝ E)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ))
    (hpos : ∀ τ ∈ Ioo 0 (b - a), ∀ x, 0 < u τ x)
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) (x : M) :
    let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    let B := fun r => slicePerelmanTrace (g (b - r)) (u r) r
    let Q := (g (b - τ)).inner x (gradientFun (g (b - τ)) f x)
      (gradientFun (g (b - τ)) f x)
    deriv (fun r => B r x) τ - laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (B τ) x +
      2 * (g (b - τ)).inner x (gradientFun (g (b - τ)) f x)
        (gradientFun (g (b - τ)) (B τ) x) ≤
      -(B τ x + Q + metricScalarAt (g (b - τ)) x) ^ 2 /
        (2 * (Module.finrank ℝ E : ℝ)) := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  have hU := isHeatPotOn_of_conjugate_equation S hτ u hu hueq
  have hp : ∀ r, r ∈ (RealTimeInterval.openInterval 0 (b - a) τ hτ).regular ∩
      Ioi (0 : ℝ) → ∀ y, 0 < u r y := fun r hr => hpos r hr.1
  have he := (perelman_trace_evolution S hS b u hU hp hτ hτ.1
    (show b - τ ∈ Ioo a b from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) x).deriv
  let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
  let q := g (b - τ)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
    potential_slice _ (reverseFamily (flowG S) b)
      (fun r y => -S.scalar (b - r) y) u (Module.finrank ℝ E) hU hτ hτ.1 (hpos τ hτ)
  let A := metricRicciAt q x + hessianSec (metricCov q) (metricCov_smooth q) f hf x
  have htrace : metricTracePair0SAt q A =
      metricScalarAt q x + laplacian (LeviCivita q) q f x := by
    rw [metricTracePair0SAt_add]
    have ht := (scalarLap_smooth (x := x) (metricCov q) (metricCov_smooth q) q
      (leviCivitaConnectionOfMetric_isMetricCompatible q) f hf).eq_trace.symm
    exact congrArg (fun z => metricScalarAt q x + z) ht
  have hs := metric_trace_sq_le_dimension_mul_norm q x hn A
  rw [htrace] at hs
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  dsimp only at ⊢
  change deriv (fun r => slicePerelmanTrace (g (b - r)) (u r) r x) τ =
    laplacian (LeviCivita q) q (slicePerelmanTrace q (u τ) τ) x -
      2 * q.inner x (gradientFun q f x)
        (gradientFun q (slicePerelmanTrace q (u τ) τ) x) -
      2 * normSq0S q x 2 A at he
  rw [he]
  apply (le_div_iff₀ (by positivity : 0 < 2 * (Module.finrank ℝ E : ℝ))).mpr
  change _ ≤ -(slicePerelmanTrace q (u τ) τ x +
    q.inner x (gradientFun q f x) (gradientFun q f x) + metricScalarAt q x) ^ 2
  dsimp only [slicePerelmanTrace]
  change _ ≤ -(2 * laplacian (LeviCivita q) q f x -
    q.inner x (gradientFun q f x) (gradientFun q f x) + metricScalarAt q x +
    q.inner x (gradientFun q f x) (gradientFun q f x) + metricScalarAt q x) ^ 2
  nlinarith only [hs]

end RicciFlow.Analysis.Entropy
