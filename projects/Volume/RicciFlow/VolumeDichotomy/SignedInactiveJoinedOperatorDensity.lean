/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedInactiveJoinedOperatorExterior
import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffBasic

/-! # The inactive contribution to the genuine exterior scalar density -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Domination by the actual joined operator transfers to the physical scalar
cutoffs without division by a cutoff, including all of their boundary points. -/
theorem inactive_scalarCollarExteriorDensity_of_operator_domination
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ ε F T : ℝ) (l : ℕ) (x : M)
    (QU : ℝ)
    (hdom : scalarCollarExteriorDensity g f h J P A α ρ δ ε T x ≤
      h (metricScalarAt g x) * Real.smoothTransition (4 - metricScalarAt g x) * QU)
    (hinactive : exteriorScalarCutoffTest g f h hh F l x * QU ≤ 0) :
    (scalarTailExteriorCutoff f l x*signedPotentialCutoff f F x*
      scalarCollarExteriorDensity g f h J P A α ρ δ ε T x)*
      gaussianWeight (f : M → ℝ) T x ≤ 0 := by
  have hW : 0 ≤ scalarTailExteriorCutoff f l x*signedPotentialCutoff f F x :=
    mul_nonneg gaussianExhaustionCutoff.nonneg (Real.smoothTransition.nonneg _)
  have hw := mul_le_mul_of_nonneg_left hdom hW
  have hu : (scalarTailExteriorCutoff f l x*signedPotentialCutoff f F x)*
      (h (metricScalarAt g x) * Real.smoothTransition (4 - metricScalarAt g x) * QU) =
      exteriorScalarCutoffTest g f h hh F l x*QU := by
    change (_ * Real.smoothTransition (f x-F))*
      (h (metricScalarAt g x) * Real.smoothTransition (4 - metricScalarAt g x) * QU) =
        (_ * Real.smoothTransition (f x-F))*
          (h (metricScalarAt g x)*Real.smoothTransition (4-metricScalarAt g x))*QU
    ring
  rw [hu] at hw
  exact mul_nonpos_of_nonpos_of_nonneg (hw.trans hinactive) (Real.exp_pos _).le

/-- The full-band manuscript scalar-cost inequality gives inactive nonpositivity.
The two visible derivative costs are nonnegative on every scalar level. -/
theorem inactive_scalarCollarExteriorDensity_of_inner_cost
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ ε F T C : ℝ) (l : ℕ) (x : M)
    (hC : 0 ≤ C) (hhx : 0 ≤ h (metricScalarAt g x)) :
    let S := metricScalarAt g
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let a := halfScalarWeight g
    let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
    let QU := (1-S x)*U x-signedScalarDriftAt g f U x
    let z := Real.sqrt (normGradSqFun g S x)
    let θ := signedJoinedSlope (μ x) (a x) P A α ρ δ ε J
    let χ := fun s : ℝ => Real.smoothTransition (4-s)
    0 ≤ θ →
    scalarCollarExteriorDensity g f h J P A α ρ δ ε T x+
      C*θ*χ (S x)*z*|deriv h (S x)|+C*θ*h (S x)*|deriv χ (S x)| *z ≤
        h (S x)*χ (S x)*QU →
    exteriorScalarCutoffTest g f h hh F l x * QU ≤ 0 →
    (scalarTailExteriorCutoff f l x*signedPotentialCutoff f F x*
      scalarCollarExteriorDensity g f h J P A α ρ δ ε T x)*
      gaussianWeight (f : M → ℝ) T x ≤ 0 := by
  intro S μ a U QU z θ χ hθ hcost hinactive
  apply inactive_scalarCollarExteriorDensity_of_operator_domination g f h J hh
    P A α ρ δ ε F T l x QU _ hinactive
  have hχ : 0 ≤ χ (S x) := Real.smoothTransition.nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have h₁ : 0 ≤ C*θ*χ (S x)*z*|deriv h (S x)| := by positivity
  have h₂ : 0 ≤ C*θ*h (S x)*|deriv χ (S x)| *z := by positivity
  linarith only [hcost,h₁,h₂]

/-- The actual outer margin directly gives weighted nonpositivity, including
the zero edges of the potential and exhaustion cutoffs. -/
theorem inactive_scalarCollarExteriorDensity_of_outer_margin
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (P A α ρ δ ε F T d : ℝ) (l : ℕ) (x : M)
    (hd : 0 ≤ d) (hh : 0 ≤ h (metricScalarAt g x))
    (hmargin : scalarCollarExteriorDensity g f h J P A α ρ δ ε T x ≤
      -d * h (metricScalarAt g x)) :
    (scalarTailExteriorCutoff f l x*signedPotentialCutoff f F x*
      scalarCollarExteriorDensity g f h J P A α ρ δ ε T x)*
      gaussianWeight (f : M → ℝ) T x ≤ 0 := by
  have hn : scalarCollarExteriorDensity g f h J P A α ρ δ ε T x ≤ 0 :=
    hmargin.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hh)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg gaussianExhaustionCutoff.nonneg (Real.smoothTransition.nonneg _)) hn)
    (le_of_lt (Real.exp_pos _))

end RicciFlow.VolumeDichotomy
