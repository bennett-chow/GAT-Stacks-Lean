/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldPhaseBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyGaussianIncrement

/-! # Gaussian comparison for all physical orbifold heat kernels -/
noncomputable section
open Set Filter MeasureTheory Bamler Topology
open scoped ENNReal Topology NNReal
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- Projection bound on any true two-time kernel, with arbitrary terminal
point and phase offset, including kernels based at an orbifold singularity. -/
theorem CylindricalModel.integral_cos_potential_le (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : ∀ x, g.scalar x + g.energy f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) (a ξ : ℝ) :
    let τ := (t : ℝ) - s
    (∫ y, Real.cos (a * f y + ξ) ∂(backwardProbabilityIn e t q s : Measure X)) ≤
      Real.exp (-(a^2)*E*τ) * Real.cos (a*f q + (ξ+a*E*τ)) +
        2*a^2*Real.log (1 + τ/2*g.scalar q) := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let b : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  let T := fun r : ℝ => r-b
  let V := fun r => correctedPhase H E a ξ (T r)
  let dV := fun r => phaseTimeDerivative g f E a ξ (T r)
  have hE0 : 0 ≤ E := (hE q) ▸ add_nonneg (H.scalar_nonneg q)
    (DifferentialGeometry.metric_inner_self_nonneg (g.lift q) _ _)
  have hV₀ (x : X) : V b x = 1 + Real.cos (a*f x+ξ) := by
    change 1 + Real.exp (-(a^2)*E*((b:ℝ)-b)) * Real.cos (a*f x + (ξ + a*E*((b:ℝ)-b))) +
      a^2 * (2*Real.log (1+max ((b:ℝ)-b) 0/2*g.scalar x)) = _
    simp
  have hcompact (φ : SmoothFunction A) (hs : HasCompactSupport (φ : X → ℝ))
      (hn : ∀ x, 0 ≤ φ x) (hφ : ∀ x, φ x ≤ V b x) :
      (∫ y, φ y ∂(backwardProbabilityIn e t q s : Measure X)) ≤ V t q := by
    rw [integral_backwardProbabilityIn e t q s φ.continuous]
    apply H.kernelEvolution_le_supersolution he b t s.property (fun _ h => h.2.trans_lt t.property)
      V dV _ _ _ _ φ hs hn hφ t ⟨s.property.le,le_rfl⟩ q
    · change ContinuousOn (fun z : ℝ × X => 1 + Real.exp (-(a^2)*E*T z.1) *
          Real.cos (a*f z.2+(ξ+a*E*T z.1)) + a^2*(2*Real.log (1+max (T z.1) 0/2*g.scalar z.2))) _
      have hf := f.continuous
      have hR := g.continuous_scalar
      have hT : Continuous T := continuous_id.sub continuous_const
      have hpos (r : ℝ) (x : X) : 0 < 1+max (T r) 0 /2*g.scalar x :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (H.scalar_nonneg _))
      apply Continuous.continuousOn
      fun_prop (disch := exact fun z => (hpos z.1 z.2).ne')
    · exact ⟨0,fun r hr x => correctedPhase_nonneg H hE0 a ξ (sub_nonneg.mpr hr.1) x⟩
    · intro r hr x
      have ht : HasDerivAt T 1 r := (hasDerivAt_id r).sub_const (b:ℝ)
      have htime := (hasDerivAt_correctedPhase H E a ξ (sub_pos.mpr hr.1) x).comp r ht
      simpa only [mul_one,V,dV,Function.comp_def,T] using htime.hasDerivWithinAt
    · exact fun r hr x => driftedHeatOperator_correctedPhase_le H hE a ξ (sub_nonneg.mpr hr.1.le) x
  have hh := integral_le_of_orbifold_compact_minorants (backwardProbabilityIn e t q s) (V b)
    (fun x => (hV₀ x) ▸ (by linarith only [Real.neg_one_le_cos (a * f x + ξ)]))
    (C := 2) (fun x => (hV₀ x) ▸ (by linarith only [Real.cos_le_one (a * f x + ξ)])) hcompact
  let μ := (backwardProbabilityIn e t q s : Measure X)
  have hc : Continuous (fun y => Real.cos (a * f y + ξ)) :=
    Real.continuous_cos.comp ((continuous_const.mul f.continuous).add continuous_const)
  have hi : Integrable (fun y => Real.cos (a * f y + ξ)) μ := Integrable.of_bound
    hc.aestronglyMeasurable 1 (Eventually.of_forall fun y => Real.abs_cos_le_one _)
  change (∫ y, V b y ∂μ) ≤ V t q at hh
  simp only [hV₀,integral_add (integrable_const (1:ℝ)) hi,integral_const,
    probReal_univ,smul_eq_mul,one_mul] at hh
  change 1 + (∫ y, Real.cos (a*f y+ξ) ∂(backwardProbabilityIn e t q s : Measure X)) ≤
    1 + Real.exp (-(a^2)*E*((t:ℝ)-s)) * Real.cos (a*f q+(ξ+a*E*((t:ℝ)-s))) +
      a^2*(2*Real.log (1+max ((t:ℝ)-s) 0/2*g.scalar q)) at hh
  rw [max_eq_left (sub_nonneg.mpr s.property.le)] at hh
  dsimp only
  linarith only [hh]

/-- The Gaussian characteristic increment estimate in the original
orbifold stationary coordinates. -/
theorem CylindricalModel.norm_gaussian_height_increment_le (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : ∀ x, g.scalar x + g.energy f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) (a : ℝ) :
    let τ := (t : ℝ) - s
    ‖(∫ y, Complex.exp ((a * (f y - f q - E*τ) : ℝ) * Complex.I)
        ∂(backwardProbabilityIn e t q s : Measure X)) - (Real.exp (-(a^2)*E*τ) : ℂ)‖ ≤
       2*a^2*Real.log (1 + τ/2*g.scalar q) := by
  let τ := (t : ℝ) - s
  let h := fun y : X => a * (f y - f q - E*τ)
  apply norm_integral_phase_sub_le (backwardProbabilityIn e t q s : Measure X) h
    (measurable_const.mul ((f.continuous.measurable.sub_const _).sub_const _))
  intro ξ
  have hproj := H.integral_cos_potential_le he hE t s q a (ξ-a*(f q+E*τ))
  have hi (y : X) : a*f y + (ξ-a*(f q+E*τ)) = h y + ξ := by dsimp only [h]; ring
  have hc : a*f q + (ξ-a*(f q+E*τ)+a*E*τ) = ξ := by ring
  change (∫ y, Real.cos (a*f y+(ξ-a*(f q+E*τ))) ∂(backwardProbabilityIn e t q s : Measure X)) ≤
    Real.exp (-(a^2)*E*τ) * Real.cos (a*f q+(ξ-a*(f q+E*τ)+a*E*τ)) + _ at hproj
  simpa only [hi,hc] using hproj

end BryantOrbifold
