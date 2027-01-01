/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentMovingVolumeContinuity
import RicciFlow.VolumeDichotomy.ConjugateCompactPairing
import RicciFlow.VolumeDichotomy.RegularityWeakHeatGapKato

/-! # Continuity of bounded gap pairings up to both retained endpoints -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For a bounded test of common compact support, slice measurability and
pointwise continuity in time suffice for continuity against the moving density. -/
theorem continuousOn_moving_pairing_of_bounded_time_samples
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ}
    (hG : LocallySmoothOn G J) (hJ : IsCompact J) (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {K : Set M} (hK : IsCompact K) {k v : ℝ → M → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (J ×ˢ K))
    (hv : ∀ t ∈ J, ContinuousOn (v t) K) (ht : ∀ x ∈ K, ContinuousOn (fun t => v t x) J)
    (hz : ∀ t ∈ J, ∀ x ∉ K, v t x = 0) {B : ℝ}
    (hb : ∀ t ∈ J, ∀ x ∈ K, |v t x| ≤ B) :
    ContinuousOn (fun t => ∫ x, v t x*k t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) J := by
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g₀
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  let D := fun t x => riemannianVolumeDensity g₀ (G t) x * k t x
  have hρ := riemannianVolumeDensity_family_continuousOn g₀ G
    (fun α i j => (chartGramMatrix_joint_contMDiffOn G J hG.contMDiffOn α i j).continuousOn)
  have hd : ContinuousOn (Function.uncurry D) (J ×ˢ K) :=
    (hρ.mono (prod_mono_right (subset_univ K))).mul hk
  obtain ⟨L,hL⟩ := (hJ.prod hK).exists_bound_of_continuousOn hd
  have hcont : ContinuousOn (fun t => ∫ x in K, v t x*D t x ∂μ) J := by
    apply continuousOn_of_dominated (bound := fun _ => B * L)
    · intro t h
      exact ((hv t h).mul (hd.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨h,hx⟩))).aestronglyMeasurable hK.measurableSet
    · intro t h
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hb t h x hx) (hL (t,x) ⟨h,hx⟩) (abs_nonneg _)
        ((abs_nonneg _).trans (hb t h x hx))
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact (ht x hx).mul (hd.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t h => ⟨h,hx⟩))
  apply hcont.congr
  intro t h
  change (∫ x, v t x * k t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) =
    ∫ x in K, v t x * D t x ∂μ
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g₀ (G t)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => show v t x * D t x = 0 by rw [hz t h x hx,zero_mul])]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [D,smul_eq_mul]; ring

/-- The smooth absolute increment has continuous pairing on the entire closed
gap. Joint regularity of the test at a retained endpoint is unnecessary. -/
theorem IsConjugateFundamentalDensity.compact_heat_gap_pairing_continuousOn
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hbh : b < h) (hab : a ≤ b) (hflow : IsRicciFlowOn G (Icc a b))
    (v : ℝ → M → ℝ) {K : Set M} (hK : IsCompact K)
    (hv : ∀ t ∈ Icc a b, ContinuousOn (v t) K)
    (ht : ∀ x ∈ K, ContinuousOn (fun t => v t x) (Icc a b))
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ K, v t x = 0) {B : ℝ}
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ K, |v t x| ≤ B) (η : ℝ) :
    ContinuousOn (fun t => ∫ x, regularityHeatGapTest η v a t x*k t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) (Icc a b) := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hwin : Icc a b ⊆ Ioo l h := fun _ ht => ⟨hla.trans_le ht.1,ht.2.trans_lt hbh⟩
  apply continuousOn_moving_pairing_of_bounded_time_samples
    (hflow.locallySmooth a ha b ⟨hab,le_rfl⟩ hab) isCompact_Icc (G a) hK
    (H.smooth.continuousOn.mono (prod_mono hwin (subset_univ K)))
      (v := regularityHeatGapTest η v a) (B := B+B)
  · intro t h
    exact (((Real.smoothAbs.contDiff η).continuous.comp_continuousOn
      ((hv t h).sub (hv a ha))).sub continuousOn_const)
  · intro x hx
    exact (((Real.smoothAbs.contDiff η).continuous.comp_continuousOn
      ((ht x hx).sub continuousOn_const)).sub continuousOn_const)
  · intro t h x hx
    simp [regularityHeatGapTest,hz t h x hx,hz a ha x hx]
  · intro t h x hx
    have hs := (Real.smoothAbs.lipschitzWith η).dist_le_mul (v t x-v a x) 0
    simp only [Real.dist_eq, NNReal.coe_one,one_mul,sub_zero] at hs
    exact hs.trans ((abs_sub _ _).trans (add_le_add (hb t h x hx) (hb a ha x hx)))

end RicciFlow.VolumeDichotomy
