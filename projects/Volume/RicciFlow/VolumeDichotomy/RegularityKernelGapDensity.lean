/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityLocalEnergy
import RicciFlow.VolumeDichotomy.TangentMovingVolumeContinuity

/-! # Two-sided compact comparison with a fixed spatial volume on an entire time slab -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One positive lower and one finite upper density constant for the same
fundamental kernel, fixed reference metric, spatial compact and time slab.
Both constants precede the choice of a complementary interval. -/
theorem IsConjugateFundamentalDensity.exists_compact_volume_comparison
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h c d : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hl : l < c) (hh : d < h) (hG : LocallySmoothOn G (Icc c d))
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) {K : Set M} (hK : IsCompact K) :
    ∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧ ∀ t ∈ Icc c d, ∀ x ∈ K,
      k t x * riemannianVolumeDensity g₀ (G t) x ∈ Icc m B := by
  let D := fun t x => k t x*riemannianVolumeDensity g₀ (G t) x
  have hwin : Icc c d ⊆ Ioo l h := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hh⟩
  have hρ := riemannianVolumeDensity_family_continuousOn g₀ G
    (fun α i j => (chartGramMatrix_joint_contMDiffOn G (Icc c d) hG.contMDiffOn α i j).continuousOn)
  have hc : ContinuousOn (Function.uncurry D) (Icc c d ×ˢ K) :=
    (H.smooth.continuousOn.mono (prod_mono hwin (subset_univ K))).mul
      (hρ.mono (prod_mono_right (subset_univ K)))
  by_cases hne : (Icc c d ×ˢ K).Nonempty
  · obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.prod hK).exists_isMinOn hne hc
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
    have hpos : 0 < D z.1 z.2 := mul_pos (H.positive _ (hwin hz.1) _)
      (riemannianVolumeDensity_pos _ _ _)
    refine ⟨D z.1 z.2,max 0 B,hpos,le_max_left _ _,?_⟩
    intro t ht x hx
    exact ⟨hmin (show (t,x) ∈ Icc c d ×ˢ K from ⟨ht,hx⟩),
      (le_abs_self _).trans ((hB (t,x) ⟨ht,hx⟩).trans (le_max_right _ _))⟩
  · exact ⟨1,1,zero_lt_one,zero_le_one,fun t ht x hx => False.elim (hne ⟨(t,x),ht,hx⟩)⟩

/-- Compare genuine integrals of any nonnegative continuous compactly
supported test, allowing the measures outside the compact to be infinite. -/
theorem compact_density_integral_bounds
    (g₀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {K : Set M} (hK : IsCompact K)
    {k F : M → ℝ} (hk : Continuous k) (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hz : ∀ x ∉ K, F x = 0) {m B : ℝ}
    (hd : ∀ x ∈ K, k x * riemannianVolumeDensity g₀ g x ∈ Icc m B) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g₀
    m*(∫ x, F x ∂μ) ≤ ∫ x, F x*k x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g ∧
      (∫ x, F x*k x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ B*∫ x, F x ∂μ := by
  intro μ
  let D := fun x => k x * riemannianVolumeDensity g₀ g x
  have hp : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx => by by_contra h; exact hx (hz x h))
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hI := hF.integrable_of_hasCompactSupport (μ := μ) hp
  have he : (∫ x, F x*k x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) = ∫ x, D x*F x ∂μ := by
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g₀ g]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [D,smul_eq_mul]; ring
  have hD : Continuous D := hk.mul (riemannianVolumeDensity_contMDiff g₀ g).continuous
  have hDI := (hD.mul hF).integrable_of_hasCompactSupport (μ := μ) (hp.mul_left)
  rw [he,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono (hI.const_mul m) hDI
    intro x
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hd x hx).1 (hn x)
    · simp [hz x hx]
  · apply integral_mono hDI (hI.const_mul B)
    intro x
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hd x hx).2 (hn x)
    · simp [hz x hx]

end RicciFlow.VolumeDichotomy
