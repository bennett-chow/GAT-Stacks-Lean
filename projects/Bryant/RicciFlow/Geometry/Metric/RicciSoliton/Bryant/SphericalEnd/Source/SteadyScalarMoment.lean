/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatSupersolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarDichotomy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Endpoint

/-! # Scalar decay in the actual stationary conjugate heat probabilities

The four-dimensional trace inequality and Hamilton's steady scalar equation
give `L R ≤ −R²/2`. For each constant k the function
`(1−kτ)²R+2k²τ` is a supersolution: its parabolic defect is at least
`((1−kτ)R−2k)²/2`. Optimization gives the sharp scalar reaction bound at
the chosen pole without differentiating an integral of curvature.
-/
noncomputable section
open Set Filter MeasureTheory Function Metric Manifold Bamler Topology
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

/-- The mean scalar curvature of the physical steady soliton at every
earlier slice, for every terminal pole, with the original Hamilton scaling.
The model may be Ricci flat. No positivity assumption is imposed. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.integral_scalar_backward_le
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : M) :
    (∫ y, metricScalarAt g y ∂(backwardProbabilityIn e t q s : Measure M)) ≤
      2 * metricScalarAt g q / (2 + ((t : ℝ) - s) * metricScalarAt g q) := by
  let : ConnectedSpace M := S.connected
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let τ := (t:ℝ) - s
  let k := R q / (2 + τ * R q)
  let a : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  have ht : 0 < τ := sub_pos.mpr s.property
  have hden : 0 < 2 + τ * R q := by
    have hr : 0 ≤ R q := S.scalar_nonneg q
    positivity
  obtain ⟨E,hE,hval,_⟩ := S.exists_energy_and_gradient_bound
  let B := Real.sqrt E
  have hsq : B^2 = E := Real.sq_sqrt hE
  have hR (y : M) : R y ≤ E := by
    rw [← hval y]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg g y _)
  let V := fun r : ℝ => (1-k*(r-a))^2 • R + ContMDiffMap.const (2*k^2*(r-a))
  let V' := fun r y => -2*k*(1-k*(r-a))*R y + 2*k^2
  have hneg (x : M) : weightedLaplacian g (-f) R x ≤ -(R x)^2/2 := by
    have hs := gradientRicciSoliton_weightedLaplacian_scalar S.steady x
    change weightedLaplacian g (-f) R x = _ at hs
    have h := BryantComparison.trace_sq_div_four_le_ricci_norm g x
    change R x ^ 2 / 4 ≤ _ at h
    linarith
  have hD (r : ℝ) (x : M) : HasDerivAt (fun z => V z x) (V' r x) r := by
    have h1 := ((hasDerivAt_id r).sub_const (a:ℝ)).const_mul k
    have h2 := (((h1.const_sub 1).pow 2).mul_const (R x)).add
      (((hasDerivAt_id r).sub_const (a:ℝ)).const_mul (2*k^2))
    change HasDerivAt (fun z : ℝ => (1-k*(z-a))^2 * R x + 2*k^2*(z-a)) _ r
    convert h2 using 1 <;> first | rfl | dsimp only [V',id_eq]; ring
  have hh (φ : C^∞⟮I₄, M; ℝ⟯) (hs : HasCompactSupport (φ : M → ℝ))
      (hn : ∀ x, 0 ≤ φ x) (hφ : ∀ x, φ x ≤ R x) :
      (∫ y, φ y ∂(backwardProbabilityIn e t q s : Measure M)) ≤ V t q := by
    rw [integral_backwardProbabilityIn e t q s φ.contMDiff.continuous]
    apply steady_kernelEvolution_le_supersolution g f S.complete S.steady (Real.sqrt_nonneg E)
      (fun x => (hval x).trans hsq.symm) S.scalar_nonneg he a t s.property
      (fun _ h => h.2.trans_lt t.property) V V' _ _ (fun r _ x => (hD r x).hasDerivWithinAt) _ _
      hs hn _ t ⟨s.property.le,le_rfl⟩ q
    · change ContinuousOn (fun z : ℝ × M => (1-k*(z.1-a))^2 * R z.2 +
          2*k^2*(z.1-a)) _
      fun_prop
    · refine ⟨0,fun r hr x => ?_⟩
      change 0 ≤ (1-k*(r-a))^2 * R x + 2*k^2*(r-a)
      exact add_nonneg (mul_nonneg (sq_nonneg _) (S.scalar_nonneg x))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hr.1))
    · intro r hr x
      dsimp only [V,V']
      rw [weightedLaplacian_add,weightedLaplacian_const_smul,weightedLaplacian_const,add_zero]
      have hh := mul_le_mul_of_nonneg_left (hneg x) (sq_nonneg (1-k*(r-a)))
      nlinarith only [hh,sq_nonneg ((1-k*(r-a))*R x-2*k)]
    · exact φ.contMDiff
    · intro x
      change φ x ≤ (1-k*((a:ℝ)-a))^2 * R x + 2*k^2*((a:ℝ)-a)
      simpa using hφ x
  have hb := integral_le_of_smooth_compact_minorants (backwardProbabilityIn e t q s) R
    S.scalar_nonneg hR hh
  apply hb.trans_eq
  change (1-k*τ)^2 * R q + 2*k^2*τ = 2 * R q / (2+τ*R q)
  let D := 2 + τ * R q
  have hD0 : D ≠ 0 := hden.ne'
  change (1 - R q / D * τ)^2 * R q + 2*(R q/D)^2*τ = 2*R q/D
  field_simp [hD0]
  dsimp only [D]
  ring

end BryantBlueprint.SphericalEnd
