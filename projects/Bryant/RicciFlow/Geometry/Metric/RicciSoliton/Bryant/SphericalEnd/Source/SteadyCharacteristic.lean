/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatPhase

/-! # Characteristic-function comparison for every stationary physical heat row

The projected Gaussian phase has error in the heat equation bounded by
`a²R`. Comparison with twice the logarithm of the scalar reaction factor
absorbs this error on the whole noncompact soliton, with no spatial or
temporal cutoff in the claimed estimate.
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

/-- Uniform projection bound on the characteristic function of the actual
potential increment. Arbitrary phase offsets test every complex direction. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.integral_cos_potential_le
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : M) (a ξ : ℝ) :
    let τ := (t : ℝ) - s
    (∫ y, Real.cos (a * f y + ξ) ∂(backwardProbabilityIn e t q s : Measure M)) ≤
      Real.exp (-(a^2)*E*τ) * Real.cos (a*f q + (ξ+a*E*τ)) +
        2*a^2*Real.log (1 + τ/2*metricScalarAt g q) := by
  let : ConnectedSpace M := S.connected
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  have hR : ∀ x, 0 ≤ R x := S.scalar_nonneg
  have hE0 : 0 ≤ E := by
    rw [← hE q]
    exact add_nonneg (hR q) (metric_inner_self_nonneg g q _)
  have hL (x : M) : weightedLaplacian g (-f) R x ≤ -(R x)^2/2 := by
    have hs := gradientRicciSoliton_weightedLaplacian_scalar S.steady x
    change weightedLaplacian g (-f) R x = _ at hs
    have h := BryantComparison.trace_sq_div_four_le_ricci_norm g x
    change R x ^ 2 / 4 ≤ _ at h
    linarith
  let b : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  let T := fun r : ℝ => r-b
  let W := fun r => scalarHeatCorrection R hR (T r)
  let P := fun r => steadyHeatPhase f E a ξ (T r)
  let V := fun r => ContMDiffMap.const 1 + P r + a^2 • W r
  let J := fun r (x : M) => Real.exp (-(a^2)*E*T r) *
    (-(a*E)*Real.sin (a*f x+(ξ+a*E*T r)) - a^2*E*Real.cos (a*f x+(ξ+a*E*T r)))
  let dV := fun r x => J r x + a^2 * (R x / (1 + T r/2*R x))
  have hpos (r : ℝ) (x : M) : 0 < 1 + max (T r) 0 /2 * R x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (hR x))
  have hW (r : ℝ) (x : M) : 0 ≤ W r x := by
    rw [show W r x = _ from scalarHeatCorrection_apply R hR (T r) x]
    exact mul_nonneg (by norm_num) (Real.log_nonneg
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (hR x))))
  have hP (r : ℝ) (hr : 0 ≤ T r) (x : M) : |P r x| ≤ 1 := by
    rw [show P r x = _ from steadyHeatPhase_apply f E a ξ (T r) x,
      abs_mul,abs_of_pos (Real.exp_pos _)]
    have hneg : -(a^2)*E*T r ≤ 0 := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg a) hE0) hr]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
      (Real.exp_le_one_iff.mpr hneg)
  have hder (r : ℝ) (hr : b < r) (x : M) : HasDerivAt (fun z => V z x) (dV r x) r := by
    have ht : 0 < T r := sub_pos.mpr hr
    have htime : HasDerivAt T 1 r := (hasDerivAt_id r).sub_const (b : ℝ)
    have hPh := (hasDerivAt_steadyHeatPhase f E a ξ (T r) x).comp r htime
    have hWh := (hasDerivAt_scalarHeatCorrection R hR ht x).comp r htime
    have h := (hPh.const_add 1).add (hWh.const_mul (a^2))
    change HasDerivAt (fun z => (1 + P z x) + a^2 * W z x) _
      r
    simp only [mul_one] at h
    exact h
  have hsp (r : ℝ) (hr : 0 ≤ T r) (x : M) : weightedLaplacian g (-f) (V r) x ≤ dV r x := by
    dsimp only [V]
    rw [weightedLaplacian_add,weightedLaplacian_add,weightedLaplacian_const,zero_add,
      weightedLaplacian_const_smul]
    have hPhase : weightedLaplacian g (-f) (P r) x = J r x + a^2 * R x * P r x := by
      rw [show weightedLaplacian g (-f) (P r) x = _ from
        weighted_steadyHeatPhase g f hE S.steady a ξ (T r) x]
      rw [show R x = metricScalarAt g x from rfl]
      dsimp only [P,J]
      rw [steadyHeatPhase_apply]
      ring
    rw [hPhase]
    have hW := weighted_scalarHeatCorrection_add_le g f R hR hL hr x
    have hp := mul_le_of_le_one_right (mul_nonneg (sq_nonneg a) (hR x))
      ((le_abs_self _).trans (hP r hr x))
    dsimp only [dV]
    linarith only [mul_le_mul_of_nonneg_left hW (sq_nonneg a),hp]
  let V₀ : C^∞⟮I₄,M; ℝ⟯ := ContMDiffMap.const 1 + P b
  have hV₀ (x : M) : V₀ x = 1 + Real.cos (a*f x+ξ) := by
    change 1 + steadyHeatPhase f E a ξ ((b:ℝ)-b) x = _
    simp only [steadyHeatPhase_apply,sub_self,mul_zero,Real.exp_zero,one_mul,add_zero]
  have hcompact (φ : C^∞⟮I₄,M; ℝ⟯) (hs : HasCompactSupport (φ : M → ℝ))
      (hn : ∀ x, 0 ≤ φ x) (hφ : ∀ x, φ x ≤ V₀ x) :
      (∫ y, φ y ∂(backwardProbabilityIn e t q s : Measure M)) ≤ V t q := by
    rw [integral_backwardProbabilityIn e t q s φ.contMDiff.continuous]
    apply steady_kernelEvolution_le_supersolution g f S.complete S.steady (Real.sqrt_nonneg E)
      (fun x => (hE x).trans (Real.sq_sqrt hE0).symm) S.scalar_nonneg he b t s.property
      (fun _ h => h.2.trans_lt t.property) V dV _ _ (fun r hr x => (hder r hr.1 x).hasDerivWithinAt)
      (fun r hr x => hsp r (sub_nonneg.mpr hr.1.le) x) φ.contMDiff hs hn _ t
      ⟨s.property.le,le_rfl⟩ q
    · change ContinuousOn (fun z : ℝ × M => 1 + Real.exp (-(a^2)*E*T z.1) *
          Real.cos (a*f z.2+(ξ+a*E*T z.1)) + a^2*(2*Real.log (1+max (T z.1) 0/2*R z.2))) _
      apply Continuous.continuousOn
      have hT : Continuous T := continuous_id.sub continuous_const
      have hf : Continuous (f : M → ℝ) := f.contMDiff.continuous
      have hR : Continuous (R : M → ℝ) := R.contMDiff.continuous
      fun_prop (disch := exact fun z => (hpos z.1 z.2).ne')
    · refine ⟨0,fun r hr x => ?_⟩
      change 0 ≤ 1 + P r x + a^2 * W r x
      linarith only [(abs_le.mp (hP r (sub_nonneg.mpr hr.1) x)).1,
        mul_nonneg (sq_nonneg a) (hW r x)]
    · intro x
      change φ x ≤ V₀ x + a^2 * scalarHeatCorrection R hR ((b:ℝ)-b) x
      simpa [scalarHeatCorrection_apply] using hφ x
  have hh := integral_le_of_smooth_compact_minorants (backwardProbabilityIn e t q s) V₀
    (fun x => (hV₀ x) ▸ (by linarith only [Real.neg_one_le_cos (a * f x + ξ)]))
    (C := 2) (fun x => (hV₀ x) ▸ (by linarith only [Real.cos_le_one (a * f x + ξ)]))
    hcompact
  let μ := (backwardProbabilityIn e t q s : Measure M)
  have hc : Continuous (fun y => Real.cos (a * f y + ξ)) :=
    Real.continuous_cos.comp ((continuous_const.mul f.contMDiff.continuous).add continuous_const)
  have hi : Integrable (fun y => Real.cos (a * f y + ξ)) μ :=
    Integrable.of_bound hc.aestronglyMeasurable 1
      (Eventually.of_forall fun y => Real.abs_cos_le_one _)
  change (∫ y, V₀ y ∂μ) ≤ V t q at hh
  simp only [hV₀,integral_add (integrable_const (1:ℝ)) hi,integral_const,
    probReal_univ,smul_eq_mul,one_mul] at hh
  change _ ≤ 1 + steadyHeatPhase f E a ξ (T t) q + a^2 * scalarHeatCorrection R hR (T t) q at hh
  rw [steadyHeatPhase_apply,scalarHeatCorrection_apply,
    max_eq_left (sub_nonneg.mpr s.property.le)] at hh
  change _ ≤ _
  change 1 + (∫ y, Real.cos (a*f y+ξ) ∂(backwardProbabilityIn e t q s : Measure M)) ≤
    1 + Real.exp (-(a^2)*E*((t:ℝ)-s)) * Real.cos (a*f q+(ξ+a*E*((t:ℝ)-s))) +
      a^2*(2*Real.log (1+((t:ℝ)-s)/2*metricScalarAt g q)) at hh
  linarith only [hh]

end BryantBlueprint.SphericalEnd
