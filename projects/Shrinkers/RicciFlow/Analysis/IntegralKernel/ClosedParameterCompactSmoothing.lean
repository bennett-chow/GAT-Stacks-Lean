/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.WithinParameterDerivatives
import RicciFlow.Analysis.Integration.CompactClosedIntegral

/-! # Compact-test smoothing through closed parameter faces -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff
variable {E F G N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A jointly smooth kernel on a convex regular closed parameter set integrates
continuous compactly supported data to a function smooth within that same set.
The sample manifold can be noncompact and no endpoint extension is assumed. -/
theorem ContMDiffOn.integral_smul_compact_support_closed
    {S : Set E} (hS : Convex ℝ S) (hD : UniqueDiffOn ℝ S)
    (hreg : closure (interior S) = S)
    (μ : Measure N) [IsFiniteMeasureOnCompacts μ] (k : E × N → V)
    (hk : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) ∞ k (S ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, φ y • k (x, y) ∂μ) S := by
  let L := tsupport φ
  let : CompactSpace L := isCompact_iff_compactSpace.mp hcφ
  let ν : Measure L := μ.comap Subtype.val
  let : IsFiniteMeasure ν := ⟨by
    change μ.comap Subtype.val univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hcφ.measurableSet).comap_apply]
    simpa using hcφ.measure_lt_top (μ := μ)⟩
  have hs (y : N) : ContDiffOn ℝ ∞ (fun x => k (x, y)) S :=
    (hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hx => ⟨hx, mem_univ _⟩)).contDiffOn
  have hj (j : ℕ) : ContinuousOn (fun p : E × L =>
      iteratedFDerivWithin ℝ j (fun x => φ p.2 • k (x, p.2)) S p.1) (S ×ˢ univ) := by
    have hj' := (hφ.comp continuous_snd).continuousOn.smul
      (hk.iteratedFDerivWithin_fst hD j).continuousOn
    have hh : ContinuousOn (fun p : E × L => φ p.2 •
        iteratedFDerivWithin ℝ j (fun x => k (x, p.2)) S p.1) (S ×ˢ univ) := by
      apply hj'.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousOn
      intro p hp
      exact ⟨hp.1, mem_univ _⟩
    apply hh.congr
    intro p hp
    exact iteratedFDerivWithin_const_smul_apply (((hs p.2) p.1 hp.1).of_le (by simp)) hD hp.1
  have hh := DifferentialGeometry.Integral.Measure.contDiffOn_integral_compact_closed
    ν hS hD hreg (fun y : L => (hs y).const_smul (φ y)) hj
  have he (x : E) : (∫ y : L, φ y • k (x, y) ∂ν) = ∫ y, φ y • k (x, y) ∂μ := by
    change (∫ y : tsupport φ, φ y • k (x, y) ∂μ.comap Subtype.val) = _
    rw [integral_subtype_comap hcφ.measurableSet (fun y => φ y • k (x, y))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])
  simpa only [he] using hh.1

/-- The same compact-test smoothing holds on a closed time interval times any
open spatial domain, with genuine within-smoothness at both time endpoints. -/
theorem ContMDiffOn.integral_smul_compact_support_cylinder
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasureOnCompacts μ] (k : (ℝ × E) × N → V)
    (hk : ContMDiffOn ((𝓘(ℝ, ℝ × E)).prod J) 𝓘(ℝ, V) ∞ k
      ((Icc a b ×ˢ U) ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ContDiffOn ℝ ∞ (fun p => ∫ y, φ y • k (p, y) ∂μ) (Icc a b ×ˢ U) := by
  intro p hp
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp.2)
  have hrad : 0 < r / 2 := half_pos hr
  let Q := Icc a b ×ˢ Metric.closedBall p.2 (r / 2)
  have hQU : Q ⊆ Icc a b ×ˢ U :=
    Set.prod_mono (Subset.refl _) ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU)
  have hD : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨p.2, ball_subset_interior_closedBall (Metric.mem_ball_self hrad)⟩)
  have hreg : closure (interior Q) = Q := by
    simp only [Q, interior_prod_eq, closure_prod_eq, interior_Icc,
      interior_closedBall _ hrad.ne', closure_ball _ hrad.ne', closure_Ioo hab.ne]
  have hh := hk.mono (Set.prod_mono hQU (Subset.refl univ))
  have hc := hh.integral_smul_compact_support_closed
    ((convex_Icc _ _).prod (convex_closedBall _ _)) hD hreg μ k φ hφ hcφ
  have hpQ : p ∈ Q := ⟨hp.1, Metric.mem_closedBall_self hrad.le⟩
  apply (hc p hpQ).mono_of_mem_nhdsWithin
  have hb : (fun q : ℝ × E => q.2) ⁻¹' Metric.closedBall p.2 (r / 2) ∈
      𝓝[Icc a b ×ˢ U] p :=
    nhdsWithin_le_nhds ((continuous_snd.tendsto p)
      (Metric.closedBall_mem_nhds p.2 hrad))
  filter_upwards [self_mem_nhdsWithin, hb] with q hq hqb
  exact ⟨hq.1, hqb⟩
