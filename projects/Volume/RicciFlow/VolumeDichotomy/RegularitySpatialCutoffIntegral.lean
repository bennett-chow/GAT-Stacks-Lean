/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffBound
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffGerm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Native spatial cutoff convergence on a finite physical-time carrier -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] [MeasurableSpace M] in
/-- The actual native heat-plus-unit-Gram error, with the closed test set kept
in the time derivative. -/
def regularityNativeCutoffError (G : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) (Y : ℝ → M → ℝ) (s : ℝ) (y : M) : ℝ :=
  |derivWithin (fun t => Y t y) J s-laplacian (LeviCivita (G s)) (G s) (Y s) y|+
    |normGradSqFun (G s) (Y s) y-1|

/-- Finite-measure convergence for the actual geometric cutoff and its native
weak error. The measurable-error premise is discharged from literal saturation
and native gradient measurability in the application; it is kept explicit here
so the analytic engine applies to any bounded coordinate. -/
theorem integral_regularitySpatialCutoff_error_tendsto
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a b C B : ℝ} (hQ : 0 < Q) (hb : b < Q) (hC : 0 ≤ C)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hunit : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hone : ∀ z ≤ (1 : ℝ), χ z = 1)
    (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    (Y : ℝ → M → ℝ)
    (hspace : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ) ∞ (Y t))
    (htime : ∀ t ∈ Icc a b, ∀ y, DifferentiableAt ℝ (fun r => Y r y) t)
    (hbound : ∀ t ∈ Icc a b, ∀ y, |Y t y| ≤ B)
    (hJ : UniqueDiffOn ℝ (Icc a b))
    (μ : Measure (Icc a b × M)) [IsFiniteMeasure μ]
    (henergy : Integrable (fun z : Icc a b × M =>
      normGradSqFun (localSignScaledMetric hn Q hQ z.1.val) (Y z.1.val) z.2) μ)
    (herr : Integrable (fun z : Icc a b × M =>
      regularityNativeCutoffError (localSignScaledMetric hn Q hQ) (Icc a b) Y z.1.val z.2) μ)
    (hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun z : Icc a b × M =>
      regularityNativeCutoffError (localSignScaledMetric hn Q hQ) (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ ((n : ℝ)+1) t y) z.1.val z.2) μ) :
    Tendsto (fun n : ℕ => ∫ z : Icc a b × M,
      regularityNativeCutoffError (localSignScaledMetric hn Q hQ) (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ ((n : ℝ)+1) t y) z.1.val z.2 ∂μ)
      atTop (𝓝 (∫ z : Icc a b × M,
        regularityNativeCutoffError (localSignScaledMetric hn Q hQ) (Icc a b)
          Y z.1.val z.2 ∂μ)) := by
  let G := localSignScaledMetric hn Q hQ
  let error := fun n : ℕ => fun z : Icc a b × M =>
    regularityNativeCutoffError G (Icc a b)
      (fun t y => Y t y*regularitySpatialCutoff hn Q χ ((n : ℝ)+1) t y) z.1.val z.2
  let base := fun z : Icc a b × M => regularityNativeCutoffError G (Icc a b) Y z.1.val z.2
  let energy := fun z : Icc a b × M => normGradSqFun (G z.1.val) (Y z.1.val) z.2
  let constant := 4*B*C/Q+2*C ^ 2/Q+4*B ^ 2*C ^ 2/Q
  have hmajor : Integrable (fun z => base z+3*energy z+constant) μ :=
    (herr.add (henergy.const_mul 3)).add (integrable_const constant)
  have hdom : ∀ n : ℕ, ∀ᵐ z ∂μ, ‖error n z‖ ≤ base z+3*energy z+constant := by
    intro n
    exact ae_of_all μ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ error n z by
        dsimp [error,regularityNativeCutoffError]
        positivity)]
      have hh := regularitySpatialCutoff_native_error_bound hn hdim hQ
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ)+1)
        (z.1.property.2.trans_lt hb) hχ hC hunit hzero hd Y z.2
        (hspace _ z.1.property) (htime _ z.1.property z.2) (hbound _ z.1.property z.2)
        (hJ _ z.1.property)
      simpa only [error,base,energy,constant,regularityNativeCutoffError,G,add_assoc] using hh
  have hconv : ∀ᵐ z ∂μ, Tendsto (fun n => error n z) atTop (𝓝 (base z)) := by
    exact ae_of_all μ fun z => by
      have heq := regularitySpatialCutoff_native_error_eventually_eq hn hdim hQ
        (z.1.property.2.trans_lt hb) hχ hone Y z.2 (Icc a b) (hspace _ z.1.property)
      have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))
      exact tendsto_const_nhds.congr' (heq.comp_tendsto ht).symm
  exact tendsto_integral_filter_of_dominated_convergence _ (Filter.Eventually.of_forall hmeas)
    (Filter.Eventually.of_forall hdom) hmajor hconv

end RicciFlow.VolumeDichotomy
