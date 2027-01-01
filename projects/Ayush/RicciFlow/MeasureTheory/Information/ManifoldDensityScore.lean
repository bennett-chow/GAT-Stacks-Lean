/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.DensityScore
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Actual manifold derivatives of normalized density expectations

A first-order regularity condition in the actual preferred chart gives
centering, covariance and frozen-score identities for the actual manifold
logarithmic derivative. Differentiability of the output expectation is proved,
not supplied. The integration measure is fixed; its actual positive density
varies with the manifold parameter.

The chart assumptions are concrete local input regularity. Instantiating them
from the smooth canonical evolving heat kernel remains a separate producer step.
No positive definiteness or heat estimate follows from normalization alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

private theorem chart_hasMFDerivAt {f : M → ℝ} {p : M}
    {L : E →L[ℝ] ℝ}
    (h : HasFDerivAt (fun z => f ((extChartAt I p).symm z)) L (extChartAt I p p)) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) f p L := by
  have hc : ContinuousAt f p := by
    have hh := h.continuousAt.comp (continuousAt_extChartAt (I := I) p)
    have he : (fun x => f ((extChartAt I p).symm (extChartAt I p x))) =ᶠ[𝓝 p] f := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) p] with x hx
      rw [(extChartAt I p).left_inv hx]
    simpa only [(extChartAt I p).left_inv (mem_extChartAt_source p)] using
      hh.congr_of_eventuallyEq he.symm
  refine ⟨hc, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps, I.range_eq_univ]
  convert! h.hasFDerivWithinAt using 1


namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]

/-- The actual logarithmic density derivative in a tangent direction. -/
def manifoldDensityScore (I : ModelWithCorners ℝ E H)
    (k : M → X → ℝ) (p : M) (v : TangentSpace I p) (y : X) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) (fun z => Real.log (k z y)) p v

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] in
private theorem manifold_score_eq_chart {k : M → X → ℝ} {p : M}
    (v : TangentSpace I p) (y : X)
    (hd : DifferentiableAt ℝ (fun z => k ((extChartAt I p).symm z) y) (extChartAt I p p))
    (hp : 0 < k p y) :
    manifoldDensityScore I k p v y =
      densityScore (fun z y => k ((extChartAt I p).symm z) y) (extChartAt I p p) v y := by
  have hp' : k ((extChartAt I p).symm (extChartAt I p p)) y ≠ 0 := by
    simpa only [(extChartAt I p).left_inv (mem_extChartAt_source p)] using hp.ne'
  have hh := chart_hasMFDerivAt (I := I) (f := fun z => Real.log (k z y))
    (hd.log hp').hasFDerivAt
  rw [manifoldDensityScore, hh.mfderiv]
  rfl

variable (μ : Measure X) [IsFiniteMeasure μ] (k : M → X → ℝ) (p : M)
    (hk : ContinuousOn (fun z : E × X => k ((extChartAt I p).symm z.1) z.2)
      ((extChartAt I p).target ×ˢ univ))
    (hD : ContinuousOn (fun z : E × X =>
      fderiv ℝ (fun w => k ((extChartAt I p).symm w) z.2) z.1)
      ((extChartAt I p).target ×ˢ univ))
    (hd : ∀ z ∈ (extChartAt I p).target, ∀ y,
      DifferentiableAt ℝ (fun w => k ((extChartAt I p).symm w) y) z)
    (hpos : ∀ z y, 0 < k z y)
    (hnorm : ∀ z, (∫ y, k z y ∂μ) = 1)

include hk hD hd hpos in
/-- The actual density expectation is manifold differentiable for every continuous fixed test. -/
theorem mdifferentiableAt_integral_manifold_density (φ : X → ℝ) (hφ : Continuous φ) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k z y))) p := by
  have h := hasFDerivAt_integral_density μ (isOpen_extChartAt_target p)
    (fun z y => k ((extChartAt I p).symm z) y) hk hD hd
    (fun z _ y => hpos _ y) φ hφ (mem_extChartAt_target p)
  exact (chart_hasMFDerivAt (I := I)
    (f := fun z => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k z y)))
    (p := p) h).mdifferentiableAt

include hk hD hd hpos hnorm in
/-- Normalization centers the actual manifold logarithmic score. -/
theorem integral_manifoldDensityScore_eq_zero (v : TangentSpace I p) :
    (∫ y, manifoldDensityScore I k p v y
      ∂μ.withDensity (fun y => ENNReal.ofReal (k p y))) = 0 := by
  have he : manifoldDensityScore I k p v =
      densityScore (fun z y => k ((extChartAt I p).symm z) y) (extChartAt I p p) v := by
    funext y
    exact manifold_score_eq_chart v y (hd _ (mem_extChartAt_target p) y) (hpos p y)
  have h := integral_densityScore_eq_zero μ (isOpen_extChartAt_target p)
    (fun z y => k ((extChartAt I p).symm z) y) hk hD hd
    (fun z _ y => hpos _ y) (fun z _ => hnorm _) (mem_extChartAt_target p) v
  simpa only [← he, (extChartAt I p).left_inv (mem_extChartAt_source p)] using h

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] in
include hk hD hd hpos in
/-- The score at a fixed point and tangent vector is continuous in the sample. -/
theorem manifoldDensityScore_continuous (v : TangentSpace I p) :
    Continuous (manifoldDensityScore I k p v) := by
  have he : manifoldDensityScore I k p v =
      densityScore (fun z y => k ((extChartAt I p).symm z) y) (extChartAt I p p) v := by
    funext y
    exact manifold_score_eq_chart v y (hd _ (mem_extChartAt_target p) y) (hpos p y)
  rw [he]
  exact densityScore_continuous (V := E) hk hD (mem_extChartAt_target p)
    (hd _ (mem_extChartAt_target p)) (fun y => hpos _ y) v

include hk hD hd hpos hnorm in
/-- The actual manifold derivative of a fixed-test expectation is its covariance with the score. -/
theorem manifold_density_integral_directional_eq_covariance
    (φ : X → ℝ) (hφ : Continuous φ) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ)
      (fun z => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k z y))) p v =
      ∫ y, (φ y - ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k p y))) *
        manifoldDensityScore I k p v y
          ∂μ.withDensity (fun y => ENNReal.ofReal (k p y)) := by
  have hdensity := hasFDerivAt_integral_density μ (isOpen_extChartAt_target p)
    (fun z y => k ((extChartAt I p).symm z) y) hk hD hd
    (fun z _ y => hpos _ y) φ hφ (mem_extChartAt_target p)
  have hm := chart_hasMFDerivAt (I := I)
    (f := fun z => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k z y)))
    (p := p) hdensity
  rw [hm.mfderiv, ← hdensity.fderiv]
  have h := density_integral_directional_eq_covariance μ (isOpen_extChartAt_target p)
    (fun z y => k ((extChartAt I p).symm z) y) hk hD hd
    (fun z _ y => hpos _ y) (fun z _ => hnorm _) φ hφ (mem_extChartAt_target p) v
  simp only [(extChartAt I p).left_inv (mem_extChartAt_source p),
    ← manifold_score_eq_chart v _ (hd _ (mem_extChartAt_target p) _) (hpos p _)] at h
  convert! h using 1

include hk hD hd hpos hnorm in
/-- Freeze the actual score at the chosen point and tangent vector;
its expectation derivative is its second moment. -/
theorem manifold_density_frozen_score_derivative (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ) (fun z => ∫ y, manifoldDensityScore I k p v y
      ∂μ.withDensity (fun y => ENNReal.ofReal (k z y))) p v =
        ∫ y, (manifoldDensityScore I k p v y)^2
          ∂μ.withDensity (fun y => ENNReal.ofReal (k p y)) := by
  have hc := manifoldDensityScore_continuous k p hk hD hd hpos v
  have h := manifold_density_integral_directional_eq_covariance μ k p hk hD hd hpos hnorm
    (manifoldDensityScore I k p v) hc v
  simpa only [integral_manifoldDensityScore_eq_zero μ k p hk hD hd hpos hnorm v,
    sub_zero, pow_two] using h

end MeasureTheory
