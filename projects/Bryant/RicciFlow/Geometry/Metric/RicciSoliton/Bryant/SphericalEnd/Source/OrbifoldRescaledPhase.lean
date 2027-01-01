/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldGaussianIncrement
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyRescaledPhase

/-! # Gaussian phase on the actual rescaled orbifold pointed supports -/
noncomputable section
open Set Filter MeasureTheory Bamler Topology
open scoped ENNReal NNReal Topology
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates M F) (hI : Iio (0 : ℝ) ⊆ I)
  (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l]
  {A : Atlas M} {g : RiemannianMetric A} {f : SmoothFunction A}
  {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
local notation "R" => F.rescaledPointedPair b p l

/-- The oscillatory row integral on the rescaled pointed support is close
to its Gaussian amplitude times the explicit terminal height phase. The
earlier centering is arbitrary, including a center independently chosen
at the earlier slice. All constants are uniform in the terminal point. -/
theorem CylindricalModel.rescaled_pointed_phase_error_le
    (S : CylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : ∀ y, g.scalar y + g.energy f y = E)
    (hb : (b : ℝ) ≤ 0) {s t : (R).times} (hst : s < t)
    (x : (R).flow.Slice t) (C θ : ℝ) :
    let Δ := (t:ℝ)-s
    let Hs := fun y => (l : ℝ)*f (steadyPoint e b p l s y)
    let Ht := (l : ℝ)*f (steadyPoint e b p l t x)
    ‖(∫ y, Complex.exp ((θ*(Hs y-C) : ℝ) * Complex.I) ∂((R).flow.kernel s t hst.le x)) -
        (Real.exp (-(θ^2)*E*Δ) : ℂ) * Complex.exp ((θ*(Ht-C+E*Δ/(l:ℝ)) : ℝ)*Complex.I)‖ ≤
      (4*θ^2*Real.sqrt (Δ*E/2))*(l:ℝ) := by
  apply rescaled_pointed_phase_of_physical_rows F e hI b p l f f.continuous
    g.scalar _ (S.norm_gaussian_height_increment_le he hE) hb hst x C θ
  intro q
  refine ⟨S.scalar_nonneg q,?_⟩
  rw [← hE q]
  exact le_add_of_nonneg_right (DifferentialGeometry.metric_inner_self_nonneg (g.lift q) _ _)

/-- Conditional phases on the actual rescaled pointed-pair kernels, with
arbitrary earlier centering points, arbitrary terminal points, and fixed
rescaled time separation. The phase retains the physical drift term.
Taking θ=1/√E gives unit-normalized height for positive Hamilton energy. -/
theorem CylindricalModel.tendsto_rescaled_pointed_centered_phase
    (S : CylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : ∀ y, g.scalar y + g.energy f y = E) (hb : (b : ℝ) ≤ 0)
    {ι : Type*} {L : Filter ι} (scale : ι → ℝ≥0) [∀ i, NeZero (scale i)]
    (hscale : Tendsto (fun i => (scale i : ℝ)) L (𝓝 0)) {s t : ℝ} (hst : s < t)
    (hs : ∀ i, s ∈ (F.rescaledPointedPair b p (scale i)).times)
    (ht : ∀ i, t ∈ (F.rescaledPointedPair b p (scale i)).times)
    (o : ∀ i, (F.rescaledPointedPair b p (scale i)).flow.Slice ⟨s, hs i⟩)
    (x : ∀ i, (F.rescaledPointedPair b p (scale i)).flow.Slice ⟨t, ht i⟩) (θ : ℝ) :
    let hs' := fun i y => (scale i : ℝ)*f (steadyPoint e b p (scale i) ⟨s, hs i⟩ y)
    let ht' := fun i => (scale i : ℝ)*f (steadyPoint e b p (scale i) ⟨t, ht i⟩ (x i))
    Tendsto (fun i =>
      (∫ y, Complex.exp ((θ*(hs' i y - hs' i (o i)) : ℝ)*Complex.I)
        ∂((F.rescaledPointedPair b p (scale i)).flow.kernel ⟨s, hs i⟩ ⟨t, ht i⟩ hst.le (x i))) -
      (Real.exp (-(θ^2)*E*(t-s)) : ℂ) * Complex.exp
        ((θ*(ht' i - hs' i (o i) + E*(t-s)/(scale i:ℝ)) : ℝ)*Complex.I)) L (𝓝 0) := by
  dsimp only
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun i =>
    S.rescaled_pointed_phase_error_le F e hI b p (scale i) he hE hb
      (s := ⟨s, hs i⟩) (t := ⟨t, ht i⟩) hst (x i)
      ((scale i:ℝ) * f (steadyPoint e b p (scale i) ⟨s, hs i⟩ (o i))) θ)
  simpa only [mul_zero] using hscale.const_mul (4*θ^2*Real.sqrt ((t-s)*E/2))

end BryantOrbifold
