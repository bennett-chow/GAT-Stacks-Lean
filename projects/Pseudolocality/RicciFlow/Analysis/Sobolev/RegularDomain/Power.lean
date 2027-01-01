/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.RegularDomain.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Critical-power and mass integrals on the same regular domain -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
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

/-- Every positive real power of the same continuous compact test is integrable
on both spaces, and restriction preserves its full integral exactly. -/
theorem integrable_power_regular_sublevel (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (ψ : M → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ {x | f x ≤ a}) {p : ℝ} (hp : 0 < p) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    letI := manifoldSublevelEuclidean_isManifold I f a hf hr
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    Integrable (fun x => |ψ x| ^ p) (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x : SublevelSpace f a => |ψ x.val| ^ p)
        (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
          (SublevelSpace f a) (sublevelMetric I g f a hf hr)) ∧
      (∫ x : SublevelSpace f a, |ψ x.val| ^ p
        ∂riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
          (SublevelSpace f a) (sublevelMetric I g f a hf hr)) =
      ∫ x, |ψ x| ^ p ∂riemannianVolumeMeasure I M g := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  let := manifoldSublevelEuclidean_isManifold I f a hf hr
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hs : Function.support (fun x => |ψ x| ^ p) ⊆ tsupport ψ := by
    intro x hx
    apply subset_tsupport ψ
    intro hz
    exact hx (by simp [hz, Real.zero_rpow hp.ne'])
  have hcomp : HasCompactSupport (fun x => |ψ x| ^ p) :=
    hcψ.comp_left (g := fun z : ℝ => |z| ^ p) (by simp [Real.zero_rpow hp.ne'])
  have hi : Integrable (fun x => |ψ x| ^ p) (riemannianVolumeMeasure I M g) :=
    (hψ.abs.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport hcomp
  refine ⟨hi, ?_, ?_⟩
  · exact (integrable_regular_sublevel_iff I g f a hf hr (fun x => |ψ x| ^ p)).mpr
      hi.integrableOn
  · exact integral_regular_sublevel_of_support I g f a hf hr (fun x => |ψ x| ^ p)
      (hs.trans hsψ)
end RicciFlow.Analysis.Sobolev
