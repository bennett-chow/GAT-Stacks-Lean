/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallInteriorPoint
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportCurvature
import RicciFlow.VolumeDichotomy.StaticCurvatureJetConvergence
import RicciFlow.VolumeDichotomy.CanonicalCylinder
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole

/-! # Returning closed curvature bounds to the canonical two-sided cylinder -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

private theorem riemannNorm_eq_curvDerivNorm_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (m : SmoothRiemannianMetric 𝓘(ℝ, E) X) (x : X) :
    riemannNorm m x = curvDerivNorm 0 m x := by
  rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
  rfl

/-- A subsequence of uniform bounds on the actual closed balls at pole time
`a` bounds the limit curvature at observation time `s` on the entire open
limit ball. The two times only have to lie in the same comparison slab. -/
theorem CandidateCanonicalLimitWitness.riemannNorm_le_of_closed_ball_bounds
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {B q a s ρ C : ℝ} (ha : a ∈ Icc (-B * q) 0) (hs : s ∈ Icc (-B * q) 0) (p : M)
    (hclosed : let n := backwardMovingBallSourceDepth B q
      ∃ᶠ j in atTop, ∀ y ∈ riemannianBallOf (W.closedComparisonMetric n j a)
        (W.commonMaps ((W.tail n).offset + j) p) ρ,
          riemannNorm (W.closedComparisonMetric n j s) y ≤ C) :
    ∀ x ∈ riemannianBallOf (scalarCanonicalMetric hn a) p ρ,
      riemannNorm (scalarCanonicalMetric hn s) x ≤ C := by
  intro x hx
  let n := backwardMovingBallSourceDepth B q
  have hconv : MetricCInfConvergenceOnCompacts (fun j => W.metricExtension n j s)
      (scalarCanonicalMetric hn s) g := by
    intro K hK k δ hδ
    obtain ⟨j,hj⟩ := W.backwardMovingBall_metric_jets B q hK k hδ
    exact ⟨j, fun l hl => (hj l hl).2 s hs⟩
  rw [riemannNorm_eq_curvDerivNorm_zero]
  apply le_of_tendsto_of_frequently (curvDerivNorm_tendsto_of_metricCInf g _ _ hconv 0 x)
  refine (hclosed.and_eventually ((W.eventually_mem_closedComparison_ordinary_ball ha hx).and
    (W.eventually_subset_closedChartAgreement n (K := {x}) isCompact_singleton))).mono ?_
  rintro j ⟨hb,hxball,hagree⟩
  rw [W.closedChartAgreement_curvature_norm n j 0 s (hagree (mem_singleton x))]
  rw [← riemannNorm_eq_curvDerivNorm_zero]
  exact hb _ hxball

/-- Rebase each requested observation time to a strictly negative classical
slab. The ball and the observation use one pole diffeomorphism, including
when the original observation time is positive. -/
theorem admissibleCurvatureCylinder_of_rebased_bounds
    (hn : normalizedGradientRicciSoliton g f) (p : M) {ρ : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ a : ℝ, a < 0 → ∀ z : ℝ, z ≤ 0 →
      |z-a| ≤ (Real.sqrt (1-a)*ρ)^2 →
      ∀ y ∈ riemannianBallOf (scalarCanonicalMetric hn a) ((canonicalPoleDiffeomorph hn a).symm p)
        (Real.sqrt (1-a)*ρ),
        riemannNorm (scalarCanonicalMetric hn z) y ≤ ((Real.sqrt (1-a)*ρ)⁻¹)^2) :
    AdmissibleCurvatureCylinder hn p ρ := by
  refine ⟨hρ, ?_⟩
  intro t hlo hhi ht x hx
  let a := 1 - 2 / (1 - max 0 t)
  have hd : 0 < 1 - max 0 t := sub_pos.mpr (max_lt (by norm_num) ht)
  have hd1 : 1 - max 0 t ≤ 1 := by linarith [le_max_left (0 : ℝ) t]
  have ha : a < 0 := by
    dsimp [a]
    have hh : 1 < 2 / (1 - max 0 t) := (lt_div_iff₀ hd).mpr (by linarith)
    linarith
  have hc : 0 < 1-a := by linarith
  let z := a+(1-a)*t
  have hz : z ≤ 0 := by
    have hright : a + (1-a)*max 0 t = -1 := by
      dsimp [a]; field_simp [ne_of_gt hd]; ring
    dsimp [z]
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 t) hc.le]
  have hwin : |z-a| ≤ (Real.sqrt (1-a)*ρ)^2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, abs_le]
    dsimp [z]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hlo hc.le,
      mul_le_mul_of_nonneg_left hhi hc.le]
  let Φ := canonicalPoleDiffeomorph hn a
  have hball : Φ.symm x ∈ riemannianBallOf (scalarCanonicalMetric hn a) (Φ.symm p)
      (Real.sqrt (1-a)*ρ) := by
    apply (canonicalReferencePoint_ball hn (lt_trans ha zero_lt_one) _ _ ρ).mpr
    have happ (w : M) : canonicalReferencePoint hn a w = Φ w :=
      (canonicalFlowDiffeomorph_apply ..).symm
    simp only [happ]
    simpa only [Φ.apply_symm_apply] using hx
  have hb := hbound a ha z hz hwin _ hball
  rw [scalarCanonicalMetric_rebase hn (lt_trans ha zero_lt_one) ht] at hb
  rw [riemannNorm_eq_curvDerivNorm_zero, curvDerivNorm_scaleMetric, pow_zero, mul_one,
    ← Diffeomorph.pullbackMetricCross_eq_pullbackMetric, curvDerivNorm_pullbackMetricCross] at hb
  change curvDerivNorm 0 (scalarCanonicalMetric hn t) (Φ (Φ.symm x)) / (1-a) ≤ _ at hb
  rw [Φ.apply_symm_apply] at hb
  change riemannNorm (scalarCanonicalMetric hn t) x ≤ _
  rw [riemannNorm_eq_curvDerivNorm_zero]
  apply (div_le_iff₀ hc).mp hb |>.trans_eq
  rw [mul_inv_rev, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hc.le]
  field_simp

/-- Return bounds from the original closed manifold to the full shrinker
cylinder. For each observation time the approximation can use its own slab
and subsequence. Pole, ball and curvature all use the same comparison row. -/
theorem CandidateCanonicalLimitWitness.admissibleCurvatureCylinder_of_closed_rows
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (p : M) {ρ : ℝ} (hρ : 0 < ρ)
    (hclosed : ∀ a : ℝ, a < 0 → ∀ z : ℝ, z ≤ 0 →
      let R := Real.sqrt (1 - a) * ρ
      |z - a| ≤ R ^ 2 → ∃ B q : ℝ, a ∈ Icc (-B * q) 0 ∧ z ∈ Icc (-B * q) 0 ∧
        let n := backwardMovingBallSourceDepth B q
        ∃ᶠ j in atTop, ∀ y ∈ riemannianBallOf (W.closedComparisonMetric n j a)
          (W.commonMaps ((W.tail n).offset + j) ((canonicalPoleDiffeomorph hn a).symm p)) R,
            riemannNorm (W.closedComparisonMetric n j z) y ≤ (R⁻¹) ^ 2) :
    AdmissibleCurvatureCylinder hn p ρ := by
  apply admissibleCurvatureCylinder_of_rebased_bounds hn p hρ
  intro a ha z hz hwin
  obtain ⟨B,q,ha',hz',hrows⟩ := hclosed a ha z hz hwin
  exact W.riemannNorm_le_of_closed_ball_bounds ha' hz' _ hrows

end RicciFlow.VolumeDichotomy
