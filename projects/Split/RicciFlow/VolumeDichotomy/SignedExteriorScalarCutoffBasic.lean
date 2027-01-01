/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionActualMultiplier
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionScalarTail

/-! # Actual scalar - cutoff gradient densities for exterior testing -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The physical scalar cutoff supported in S≤4. -/
def exteriorScalarCutoffProfile (s : ℝ) : ℝ := Real.smoothTransition (4 - s)

theorem exteriorScalarCutoffProfile_smooth : ContDiff ℝ ∞ exteriorScalarCutoffProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The actual differentiated test ξ_l η h(S) χ(S). -/
def exteriorScalarCutoffTest (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (F : ℝ) (l : ℕ) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  let S : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x => h (S x),hh.contMDiff.comp S.contMDiff⟩
  let b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x => exteriorScalarCutoffProfile (S x),
    exteriorScalarCutoffProfile_smooth.contMDiff.comp S.contMDiff⟩
  (scalarTailExteriorCutoff f l * signedPotentialCutoff f F) * (a * b)

/-- The two scalar-gradient terms kept for scalar - cutoff and slope absorption.
No derivative of a curvature correction or spectral projector occurs. -/
def exteriorScalarCutoffScalarDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h : ℝ → ℝ) (F : ℝ) (l : ℕ) (x : M) : ℝ :=
  |scalarTailExteriorCutoff f l x * signedPotentialCutoff f F x| *
    (|h (metricScalarAt g x)| * |deriv exteriorScalarCutoffProfile (metricScalarAt g x)|+
      |exteriorScalarCutoffProfile (metricScalarAt g x)| * |deriv h (metricScalarAt g x)|) *
    Real.sqrt (normGradSqFun g (metricScalarAt g) x)

/-- Potential - gradient and scalar-gradient separation for the actual test.
The coefficient H bounds only the value of hχ, not either of its derivatives. -/
theorem exteriorScalarCutoffTest_gradient_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) (l : ℕ) (x : M)
    {H : ℝ} (hH : 0 ≤ H)
    (hvalue : |h (metricScalarAt g x) * exteriorScalarCutoffProfile (metricScalarAt g x)| ≤ H) :
    Real.sqrt (normGradSqFun g (exteriorScalarCutoffTest g f h hh F l) x) ≤
      H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
        Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) +
      exteriorScalarCutoffScalarDensity g f h F l x := by
  have hp := signed_multiplier_gradient_bound g (scalarTailExteriorCutoff f l)
    (signedPotentialCutoff f F) ⟨metricScalarAt g,metricScalar_smooth g⟩ h
    exteriorScalarCutoffProfile hh exteriorScalarCutoffProfile_smooth x
  change Real.sqrt (normGradSqFun g (exteriorScalarCutoffTest g f h hh F l) x) ≤
    |h (metricScalarAt g x) * exteriorScalarCutoffProfile (metricScalarAt g x)| *
      (|scalarTailExteriorCutoff f l x| * Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
        |signedPotentialCutoff f F x| *
          Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) +
      exteriorScalarCutoffScalarDensity g f h F l x at hp
  have hξ : |scalarTailExteriorCutoff f l x| ≤ 1 := by
    change |gaussianExhaustionCutoff (f x/(l + 1 : ℕ))| ≤ 1
    rw [abs_of_nonneg gaussianExhaustionCutoff.nonneg]
    exact gaussianExhaustionCutoff.le_one
  have hη : |signedPotentialCutoff f F x| ≤ 1 := by
    change |Real.smoothTransition (f x - F)| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  apply hp.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul hvalue _ (by positivity) hH
  exact add_le_add
    ((mul_le_mul_of_nonneg_right hξ (Real.sqrt_nonneg _)).trans_eq (one_mul _))
    ((mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg _)).trans_eq (one_mul _))

omit [T2Space M] in
/-- A positive scalar floor bounds the value of the physical scalar weight
globally, by compactness of its active scalar interval [m,4]. -/
theorem exists_exteriorScalarCutoff_value_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : ℝ → ℝ) (hh : Continuous h)
    (m : ℝ) (hfloor : ∀ x, m ≤ metricScalarAt g x) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x,
      |h (metricScalarAt g x) * exteriorScalarCutoffProfile (metricScalarAt g x)| ≤ H := by
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image
    (hh.abs.continuousOn : ContinuousOn (fun s => |h s|) (Icc m 4))
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro x
  by_cases hx : metricScalarAt g x ≤ 4
  · rw [abs_mul]
    have hc : |exteriorScalarCutoffProfile (metricScalarAt g x)| ≤ 1 := by
      change |Real.smoothTransition (4 - metricScalarAt g x)| ≤ 1
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans
      ((hA ⟨metricScalarAt g x,⟨hfloor x,hx⟩,rfl⟩).trans (le_max_right _ _))
  · have hz : exteriorScalarCutoffProfile (metricScalarAt g x) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [lt_of_not_ge hx])
    rw [hz,mul_zero,abs_zero]
    exact le_max_left _ _

/-- Preserve the actual ramp slope on both scalar-gradient costs. The slope
is an arbitrary number at this point; no globally continuous extension of a
ramp-slope field is needed. Only the potential terms discard θ≤1. -/
theorem exteriorScalarCutoffTest_slope_gradient_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) (l : ℕ) (x : M)
    {H K θ : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hvalue : |h (metricScalarAt g x) * exteriorScalarCutoffProfile (metricScalarAt g x)| ≤ H) :
    θ * K * Real.sqrt (normGradSqFun g (exteriorScalarCutoffTest g f h hh F l) x) ≤
      K * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
        Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) +
      θ * K * exteriorScalarCutoffScalarDensity g f h F l x := by
  have hp := exteriorScalarCutoffTest_gradient_bound g f h hh F l x hH hvalue
  have hs := mul_le_mul_of_nonneg_left hp (mul_nonneg hθ hK)
  have hd : θ * (K * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
      Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x))) ≤
      K * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x)+
        Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) :=
    mul_le_of_le_one_left (by positivity) hθ₁
  nlinarith only [hs,hd]

end RicciFlow.VolumeDichotomy
