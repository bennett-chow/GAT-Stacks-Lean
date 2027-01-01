/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatAction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticMovingTest
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticForwardLaws

/-! # Cancellation of an isometric drift in the actual source kernel

Translate the initial test by the difference of the initial and the terminal
time. Its uniform derivative passes through the moving probability. Equivariance
identifies that contribution with the negative of the drift on the heat solution.
-/
open Set Filter MeasureTheory Bamler MetricFlow
open scoped Topology ENNReal Manifold ContDiff BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd.HeatTranslation
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {Δ D : (X → ℝ) → X → ℝ} (A : HeatTranslation (ContMDiff I 𝓘(ℝ, ℝ) ∞) Δ D)
  {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
  (he : IsGeometricPresentation e d (ContMDiff I 𝓘(ℝ, ℝ) ∞) (fun _ φ x => Δ φ x + D φ x))

include he in
/-- Ordinary heat time derivative at each interior time, with no initial
assumption of joint space-time differentiability. -/
theorem hasDerivAt_countertranslated_kernel
    (s : Iio (0 : ℝ)) {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hK : HasCompactSupport φ) (hn : ∀ y, 0 ≤ φ y) {r : ℝ} (hr : r ∈ Ioo (s : ℝ) 0) (x : X) :
    HasDerivAt (fun τ => kernelEvolutionIn e s (φ ∘ A.map ((s : ℝ) - τ)) τ x)
      (Δ (kernelEvolutionIn e s (φ ∘ A.map ((s : ℝ) - r)) r) x) r := by
  let t : Iio (0 : ℝ) := ⟨r / 2, div_neg_of_neg_of_pos hr.2 two_pos⟩
  have hrt : r < (t : ℝ) := by dsimp [t]; linarith [hr.2]
  have hst := hr.1.trans hrt
  have hJ : Icc (s : ℝ) t ⊆ Iio 0 := fun _ h => h.2.trans_lt t.property
  have hsl : r ∈ Ioc (s : ℝ) t := ⟨hr.1, hrt.le⟩
  let a := (s : ℝ) - r
  let μ := forwardTestLaw e s x
  let W := kernelEvolutionIn e s φ r
  have hW := ((he.solves s t hst hJ φ hφ hK hn).2.2 r hsl).1
  obtain ⟨b,b',hb,_,hder⟩ := A.exists_bounded_test_orbit (fun _ h => h.continuous) hφ hK
  have hrep (c τ : ℝ) : (∫ y, b c y ∂(μ τ : Measure X)) =
      kernelEvolutionIn e s (φ ∘ A.map c) τ x := by
    have hh : (b c : X → ℝ) = φ ∘ A.map c := funext (hb c)
    rw [integral_forwardTestLaw e s x τ (b c).continuous, hh]
  have hfun (c : ℝ) : kernelEvolutionIn e s (φ ∘ A.map c) r = W ∘ A.map c :=
    funext fun y => A.kernel_comp e he c s t hst hJ hφ hK hn (Ioc_subset_Icc_self hsl) y
  have horb := hasDerivAt_integral_moving_test (μ := fun _ => μ r) continuousAt_const (hder a)
    (hasDerivAt_const a (∫ y, b a y ∂(μ r : Measure X)))
  have heq : (fun c => ∫ y, b c y ∂(μ r : Measure X)) = fun c => W (A.map c x) := by
    funext c
    rw [hrep, hfun]
    rfl
  rw [heq, add_zero] at horb
  have hvel := horb.unique (A.direction W hW a x)
  let v := kernelEvolutionIn e s (φ ∘ A.map a) r
  have hdv : (∫ y, b' a y ∂(μ r : Measure X)) = D v x := by
    rw [hvel]
    exact ((congrArg (fun u => D u x) (hfun a)).trans (A.direction_comp a hW x)).symm
  have hw := he.solves s t hst hJ _ (A.smooth a φ hφ) (hK.comp_homeomorph (A.map a))
    (fun y => hn _)
  have hf := (((hw.2.2 r hsl).2 x).hasDerivAt (Icc_mem_nhds hr.1 hrt))
  have hfr : HasDerivAt (fun τ => ∫ y, b a y ∂(μ τ : Measure X)) (Δ v x + D v x) r := by
    simpa only [hrep] using hf
  have hcurve := (hder a).scomp r ((hasDerivAt_id r).const_sub (s : ℝ))
  have hμ : ContinuousAt μ r := continuousAt_forwardTestLaw e he s x hr
  have H := hasDerivAt_integral_moving_test hμ hcurve hfr
  simp only [Function.comp_apply, id_eq, neg_smul, one_smul, BoundedContinuousFunction.coe_neg,
    Pi.neg_apply, integral_neg] at H
  have hslope : -(∫ y, b' a y ∂(μ r : Measure X)) + (Δ v x + D v x) = Δ v x := by
    rw [hdv]
    ring
  rw [hslope] at H
  convert H using 1
  exact funext fun τ => (hrep _ τ).symm

end
end BryantBlueprint.SphericalEnd.HeatTranslation
