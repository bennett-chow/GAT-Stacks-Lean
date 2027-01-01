/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartOpenContinuity
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartModulus
import RicciFlow.Topology.UniformSpace.ENNRealModulus
/-! # Equicontinuity of actual original radii in convergence charts
One global late-stage threshold admits the entire limiting interior time domain.
The actual pulled-back original radii are continuous and have the local vanishing
modulus supplied by the chart geometry. The compact ENNReal uniformity retains
infinite radius values; only finitely many initial functions are replaced by zero.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- The actual original radii pulled back to a convergence chart form an
equicontinuous family after replacing a finite initial segment by zero. -/
theorem exists_equicontinuous_original_convergence_chart_radius
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      (Q : ConvergenceChart P C J),
      ∃ N : ℕ, ∃ hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes,
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        (∀ k, Continuous (F k)) ∧
          let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
          Equicontinuous F := by
  intro sources domains P A J C Q
  obtain ⟨N, hN⟩ := eventually_atTop.mp Q.eventually_embedding
  have hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes := by
    intro k hk t ht
    refine ⟨(hN k hk).1 (interior_subset ht), ?_⟩
    exact mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp ht) (hN k hk).1)
  refine ⟨N, hadm, ?_⟩
  intro F
  have hc : ∀ k, Continuous (F k) := by
    intro k
    by_cases hk : N ≤ k
    · let f : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) →
          (↥((Q.chart k).openTimes ∩ Iio T) × (Q.chart k).Carrier) :=
        fun z => (⟨z.1, hadm k hk z.1.2.1, z.1.2.2⟩, Q.toCarrier k z.2)
      have hmap : Continuous (Q.toCarrier k) := (hN k hk).2.2.contMDiff.continuous
      have hf' : Continuous f :=
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
          (hmap.comp continuous_snd)
      let g : (↥((Q.chart k).openTimes ∩ Iio T) × (Q.chart k).Carrier) → ℝ≥0∞ :=
        fun z => curvatureRadius (S k) ((Q.chart k).slice ⟨z.1, z.1.2.1.1⟩ z.2).val z.1
      have hg : Continuous g :=
        continuous_original_support_chart_curvatureRadius_open (S k) (hi k) (hleft k)
          (hreg k) (hf k) (hK k) (hT k) (pole k) (Q.chart k)
      have hh : Continuous (fun z => g (f z)) := hg.comp hf'
      simpa only [F, dite_eq_left hk, f, g] using hh
    · simpa only [F, dite_eq_right hk] using
        (continuous_const : Continuous
          (fun _ : ↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier => (0 : ℝ≥0∞)))
  refine ⟨hc, ?_⟩
  apply ENNReal.equicontinuous_of_eventual_add_modulus F hc
  intro x
  obtain ⟨R, hR, _, δ, hδ, _, _, hb⟩ :=
    exists_local_original_convergence_chart_radius_modulus S hi hleft hreg hf hK hT pole
      Pinf C Q x.1.2.1 x.1.2.2 x.2
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hb
  let e : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal 2 * riemannianEDistOf (Q.lim.metric x.1) x.2 y.2 +
      ENNReal.ofReal (Real.sqrt (2 * ((n : ℝ) ^ 2 + 1) * |(y.1 : ℝ) - x.1|))
  have ht : Continuous (fun y : ↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier =>
      (y.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have he : Tendsto e (𝓝 x) (𝓝 0) := by
    have hd : Continuous (fun q => riemannianEDistOf (Q.lim.metric x.1) x.2 q) :=
      DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (Q.lim.metric x.1) x.2
    have hd₀ : Tendsto
        (fun y : ↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier =>
          riemannianEDistOf (Q.lim.metric x.1) x.2 y.2) (𝓝 x) (𝓝 0) := by
      simpa only [Function.comp_def, riemannianEDistOf_self] using
        (hd.comp continuous_snd).tendsto x
    have hm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2) hd₀
      (Or.inr ENNReal.ofReal_ne_top)
    have htime : Tendsto
        (fun y : ↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier => ENNReal.ofReal
          (Real.sqrt (2 * ((n : ℝ) ^ 2 + 1) * |(y.1 : ℝ) - x.1|))) (𝓝 x) (𝓝 0) := by
      have hr : Continuous (fun t : ℝ => ENNReal.ofReal
          (Real.sqrt (2 * ((n : ℝ) ^ 2 + 1) * |t - x.1|))) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (continuous_const.mul ((continuous_id.sub continuous_const).abs)))
      simpa only [Function.comp_def, sub_self, abs_zero, mul_zero, Real.sqrt_zero,
        ENNReal.ofReal_zero] using (hr.tendsto (x.1 : ℝ)).comp (ht.tendsto x)
    simpa only [e, mul_zero, zero_add] using hm.add htime
  refine ⟨max N N', e, he, ?_⟩
  have htime : ∀ᶠ y in 𝓝 x, (y.1 : ℝ) ∈ Icc ((x.1 : ℝ) - δ) ((x.1 : ℝ) + δ) :=
    (ht.tendsto x).eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hdist : ∀ᶠ y in 𝓝 x,
      riemannianEDistOf (Q.lim.metric x.1) x.2 y.2 < ENNReal.ofReal R :=
    (continuous_snd.tendsto x).eventually
      (eventually_riemannianEDistOf_lt (Q.lim.metric x.1) x.2 (ENNReal.ofReal_pos.mpr hR))
  filter_upwards [htime, hdist] with y hy hd k hk
  have hkN : N ≤ k := (le_max_left N N').trans hk
  obtain ⟨hw, h₀, hh⟩ := hN' k ((le_max_right N N').trans hk)
  simpa only [F, dite_eq_left hkN, e] using hh y.2 ⟨y.1, hy⟩ hd

end Bamler.SmoothFlow
