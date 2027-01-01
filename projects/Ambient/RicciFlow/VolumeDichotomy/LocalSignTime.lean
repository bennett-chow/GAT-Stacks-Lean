/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitHessian

/-! # Actual time derivatives of the centered canonical potential -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

theorem localSign_scalarPotential_time_derivative
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : t < 1) (x : M) :
    HasDerivAt (fun r => scalarCanonicalPotential hn r x)
      (-(1-t) * scalarCanonicalScalar hn t x) t := by
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]; linarith
  have hder := canonicalMetricFamily_potential_evolution g f 1 hn.1 hn.2.1 htd x
  have hcalc := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul hder
  have hham := canonicalMetric_hamilton_constant_scaled g f 1 hn.1 hn.2.1 htd 0
    (fun z => by have hh := hn.2.2 z
                 simpa only [normGradSqFun_def, one_mul, sub_eq_zero] using hh) x
  rw [← canonicalMetricFamily_eq g f 1 hn.1 hn.2.1 htd] at hham
  change HasDerivAt (fun r => scalarCanonicalPotential hn r x) _ t at hcalc
  convert hcalc using 1
  change -(1-t) * scalarCanonicalScalar hn t x =
    (0-1) * canonicalPotential g f 1 hn.1 hn.2.1 t x +
      (1-t) * normGradSqFun (scalarCanonicalMetric hn t)
        (canonicalPotential g f 1 hn.1 hn.2.1 t) x
  simp only [one_mul, zero_div] at hham
  field_simp [show 1-t ≠ 0 by linarith] at hham
  change (scalarCanonicalScalar hn t x +
    normGradSqFun (scalarCanonicalMetric hn t)
      (canonicalPotential g f 1 hn.1 hn.2.1 t) x) * (1-t) -
      canonicalPotential g f 1 hn.1 hn.2.1 t x = (1-t)*0 at hham
  nlinarith

/-- The actual time derivative vanishes at the same quantitative rate as the Hessian. -/
theorem localSign_centered_time_derivative
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q)
    (f₀ : ℝ) (x : M) :
    HasDerivAt (fun r => localSignCenteredPotential hn Q f₀ r x)
      (((Module.finrank ℝ E : ℝ) / 2 -
        (Q-s) * metricScalarAt (localSignScaledMetric hn Q hQ s) x) /
          Real.sqrt (Q*f₀)) s := by
  have hF := (localSign_scalarPotential_time_derivative hn ((div_lt_one hQ).mpr hs) x).comp s
    ((hasDerivAt_id s).div_const Q)
  have hcalc := (((hF.const_mul Q).add ((hasDerivAt_id s).const_mul
    ((Module.finrank ℝ E : ℝ) / 2))).sub_const (Q*f₀)).div_const (Real.sqrt (Q*f₀))
  have heq : (fun r => localSignCenteredPotential hn Q f₀ r x) =
      (fun r => (Q * scalarCanonicalPotential hn (r / Q) x +
        (Module.finrank ℝ E : ℝ) / 2 * r - Q * f₀) / Real.sqrt (Q*f₀)) := by
    funext r
    rw [localSign_centered_value hn hQ]
    ring
  rw [heq]
  convert hcalc using 1
  · rfl
  unfold localSignScaledMetric
  rw [metricScalarAt_scaleMetric]
  unfold scalarCanonicalScalar
  field_simp [hQ.ne']
  ring

/-- Time derivatives at arbitrary bounded patch times and moving points vanish. -/
theorem localSign_centered_time_derivative_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    {α : Type*} {l : Filter α} (Q f₀ s : α → ℝ) (x : α → M)
    {m L C : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hQ : ∀ i, m ≤ Q i) (hs : ∀ i, |s i| ≤ L) (hs' : ∀ i, s i ≤ m / 2)
    (hf : Tendsto f₀ l atTop) (hscale : Tendsto (fun i => Q i / f₀ i) l (𝓝 0))
    (hR : ∀ᶠ i in l,
      |metricScalarAt (localSignScaledMetric hn (Q i) (hm.trans_le (hQ i)) (s i)) (x i)| ≤ C) :
    Tendsto (fun i => deriv (fun r => localSignCenteredPotential hn (Q i) (f₀ i) r (x i))
      (s i)) l (𝓝 0) := by
  refine centeredLimit_hessian_component_zero hm (Eventually.of_forall hQ) hf hscale
    (θ := fun i => 1 - s i / Q i) (T := 1 + L/m)
    (A := fun _ => (Module.finrank ℝ E : ℝ))
    (C := |(Module.finrank ℝ E : ℝ)|) ?_ (Eventually.of_forall fun _ => le_rfl) hR ?_
  · exact Eventually.of_forall fun i => by
      obtain ⟨hlo, hhi⟩ := localSign_shift_factor_bounds hm hL (hQ i) (hs i) (hs' i)
      rw [abs_of_nonneg (by linarith)]
      exact hhi
  · exact Eventually.of_forall fun i => by
      rw [(localSign_centered_time_derivative hn (hm.trans_le (hQ i))
        (by have := hs' i; have := hQ i; linarith) (f₀ i) (x i)).deriv]
      congr 2
      field_simp [(hm.trans_le (hQ i)).ne']

end RicciFlow.VolumeDichotomy
