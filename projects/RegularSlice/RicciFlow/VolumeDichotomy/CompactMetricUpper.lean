/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactModelBounds

/-! # Compact metric upper bounds derived from the original zero jets -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The actual metric difference is bounded by its covariant zero jet. -/
theorem metric_inner_self_le_of_zero_jet
    (g h R : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {η : ℝ}
    (hjet : metricDerivNorm 0 h g R x ≤ η)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    h.inner x v v ≤ g.inner x v v + η * R.inner x v v := by
  have hb := metricDifference_abs_le h g R x v v
  rw [mul_assoc,Real.mul_self_sqrt (metric_inner_self_nonneg R x v)] at hb
  have hn := mul_le_mul_of_nonneg_right hjet (metric_inner_self_nonneg R x v)
  have hh := (le_abs_self _).trans (hb.trans hn)
  linarith

omit [SigmaCompactSpace M] in
/-- Uniform compact zero-jet convergence gives one common upper metric bound
in the original fixed reference, without distance or curvature hypotheses. -/
theorem exists_eventually_metric_upper_on_compact
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {a b : ℝ} (hab : a ≤ b) {C : Set M} (hC : IsCompact C)
    (hg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) (Icc a b ×ˢ univ))
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C 0 (G n t) (g t) R < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      ∀ v : TangentSpace 𝓘(ℝ, E) x, (G n t).inner x v v ≤ L * R.inner x v v := by
  have hs := metricFamilySmoothOn_of_contMDiffOn (RealTimeInterval.closed a b hab) g hg
  obtain ⟨L,hL,hcmp⟩ := exists_metric_uniform_equivalent_on_compact_of_metricFamilySmoothOn
    g hs isCompact_Icc Subset.rfl hC R
  refine ⟨L+1,by linarith,?_⟩
  filter_upwards [hconv 1 zero_lt_one] with n hn
  intro t ht x hx v
  have hp : metricDerivNorm 0 (G n t) (g t) R x ≤ 1 :=
    (derivNorm_le_sup hC (le_refl 0) (G n t) (g t) R hx).trans (hn t ht).le
  have hb := metric_inner_self_le_of_zero_jet (g t) (G n t) R x hp v
  have hm := ((hcmp t ht).2 x hx v).2
  linarith

/-- At each fixed model row, uniform zero-jet convergence in any reference
implies the sharper relative upper factor two on a compact cylinder. -/
theorem eventually_metric_inner_le_two
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {a b : ℝ} (hab : a ≤ b) {C : Set M} (hC : IsCompact C)
    (hg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) (Icc a b ×ˢ univ))
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C 0 (G n t) (g t) R < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      ∀ v : TangentSpace 𝓘(ℝ, E) x, (G n t).inner x v v ≤ 2 * (g t).inner x v v := by
  obtain ⟨L,_,hL,_,href,_⟩ := exists_compact_reference_volume_bounds R g hab hg hC
  let η := 1 / (L + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : η * L ≤ 1 := by
    dsimp [η]
    rw [one_div_mul_eq_div,div_le_one (by positivity)]
    linarith
  filter_upwards [hconv η hη] with n hn
  intro t ht x hx v
  have hp : metricDerivNorm 0 (G n t) (g t) R x ≤ η :=
    (derivNorm_le_sup hC (le_refl 0) (G n t) (g t) R hx).trans (hn t ht).le
  have hb := metric_inner_self_le_of_zero_jet (g t) (G n t) R x hp v
  have hm := mul_le_mul_of_nonneg_left (href t ht x hx v) hη.le
  have hn' := mul_le_mul_of_nonneg_right hsmall (metric_inner_self_nonneg (g t) x v)
  nlinarith

end RicciFlow.VolumeDichotomy
