/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartSquaredTime
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartTwoPointDistance
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

/-! # Spatial comparison for the actual original-radius chart limit

Intrinsic path comparison gives coefficient one for the limit chart metric. A uniform
all-pairs coordinate comparison supplies a separate local estimate for the same radius.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence

private theorem eventually_slice_edist_lt_of_intrinsic_lt
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (Q : ConvergenceChart P C J) {t : ℝ} (ht : t ∈ Q.lim.times)
    (p q : Q.lim.Carrier) {r : ℝ}
    (hr : riemannianEDistOf (Q.lim.metric t) p q < ENNReal.ofReal r) :
    ∀ᶠ k in atTop, ∀ hk : t ∈ (Q.chart k).times,
      edist ((Q.chart k).slice ⟨t, hk⟩ (Q.toCarrier k p))
        ((Q.chart k).slice ⟨t, hk⟩ (Q.toCarrier k q)) < ENNReal.ofReal r := by
  let : Nonempty Q.lim.Carrier := ⟨p⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt (Q.lim.metric t) hr
  let ℓ := metricPathELength (Q.lim.metric t) γ 0 1
  have hfin : ℓ ≠ ⊤ := ne_top_of_lt hlen
  have hrpos : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hlr : ℓ.toReal < r := by
    simpa only [ENNReal.toReal_ofReal hrpos.le] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlen
  let L : ℝ := (r + 1) / (ℓ.toReal + 1)
  have hden : 0 < ℓ.toReal + 1 := by positivity
  have hL : 1 < L := (lt_div_iff₀ hden).mpr (by linarith)
  have hLmul : L * ℓ.toReal < r := by
    have heq : L * (ℓ.toReal + 1) = r + 1 := div_mul_cancel₀ _ hden.ne'
    nlinarith only [heq, hL]
  have hLsq : 1 < L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 1)]
  let B := γ '' Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  filter_upwards [Q.metric_tendsto B hB t t (by simpa only [Icc_self] using
    (singleton_subset_iff.mpr ht)) 0 (1 - (L ^ 2)⁻¹)
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hLsq)), Q.eventually_embedding] with k hclose hemb hk
  obtain ⟨hdiff, hclose⟩ := hclose
  let Φ := partialDiffeomorphOfInjOnOpen (Q.toCarrier k) isOpen_univ
    (hdiff.isLocalDiffeomorphOn _) hemb.2.1.injOn
  have hmap : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (Q.chart k).dim) 1
      ((Φ : Q.lim.Carrier → (Q.chart k).Carrier) ∘ γ) (Icc 0 1) :=
    (Φ.contMDiffOn_toFun.of_le (by simp)).comp hγ (fun _ _ => mem_univ _)
  have hdist := edistOf_le_metricPathELength ((Q.chart k).metric t)
    (by norm_num : (0 : ℝ) ≤ 1) hmap
  simp only [Function.comp_apply, hγ0, hγ1] at hdist
  have hlength := Perelman.KappaSolutions.metricPathELength_comp_le
    (Q.lim.metric t) ((Q.chart k).metric t) Φ (le_of_lt (lt_trans zero_lt_one hL)) hγ
    (fun _ _ => mem_univ _) (fun s hs w => by
      have hinner := (inner_comparison_of_metricDerivNormSupOn_lt hB hLsq
        (hclose t ⟨le_rfl, le_rfl⟩) (mem_image_of_mem γ ⟨hs.1.le, hs.2.le⟩) w).2
      rw [localPullMetric_inner] at hinner
      exact hinner)
  calc
    _ ≤ riemannianEDistOf ((Q.chart k).metric t) (Q.toCarrier k p) (Q.toCarrier k q) :=
      (Q.chart k).edist_slice_le_riemannianEDistOf ⟨t, hk⟩ _ _
    _ ≤ ENNReal.ofReal L * ℓ := hdist.trans hlength
    _ < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one hL))]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hLmul

/-- The actual original-radius limit satisfies an intrinsic chart comparison with
coefficient one, and a separate uniform coordinate comparison on a neighborhood. -/
theorem original_convergence_chart_radius_limit_spatial
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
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
      (Q : ConvergenceChart P C J) (N : ℕ)
      (hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes),
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        ∀ g : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞,
          (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) →
          (∀ (t : ↥(interior Q.lim.times ∩ Iio T)) (p q : Q.lim.Carrier),
            g (t, p) ≤ g (t, q) + riemannianEDistOf (Q.lim.metric t) p q) ∧
          ∀ (t₀ : ↥(interior Q.lim.times ∩ Iio T)) (p : Q.lim.Carrier),
            ∃ U : Set Q.lim.Carrier, IsOpen U ∧ p ∈ U ∧
              U ⊆ (extChartAt (𝓡 Q.lim.dim) p).source ∧
              ∃ L : ℝ≥0, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
                ∃ hw : Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) ⊆
                    interior Q.lim.times ∩ Iio T,
                  ∀ (t : Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ))
                    (x : Q.lim.Carrier), x ∈ U → ∀ (y : Q.lim.Carrier), y ∈ U →
                    g (⟨t, hw t.2⟩, x) ≤ g (⟨t, hw t.2⟩, y) +
                      L * edist (extChartAt (𝓡 Q.lim.dim) p x)
                        (extChartAt (𝓡 Q.lim.dim) p y) := by
  intro sources domains P A J C Q N hadm F g hg
  constructor
  · intro t p q
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hfinite
    have hd : riemannianEDistOf (Q.lim.metric t) p q ≠ ⊤ :=
      (ENNReal.add_ne_top.mp (ne_of_lt hfinite)).2
    let r : ℝ := (riemannianEDistOf (Q.lim.metric t) p q).toReal + ε
    have hr : riemannianEDistOf (Q.lim.metric t) p q < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hd]
      apply (ENNReal.ofReal_lt_ofReal_iff (show 0 < r by dsimp only [r]; positivity)).mpr
      dsimp only [r]
      exact lt_add_of_pos_right _ hε
    have hb := eventually_slice_edist_lt_of_intrinsic_lt Q (interior_subset t.2.1) p q hr
    have hh : g (t, p) ≤ g (t, q) + ENNReal.ofReal r := by
      apply le_of_tendsto_of_tendsto (hg (t, p)) ((hg (t, q)).add tendsto_const_nhds)
      filter_upwards [hb, eventually_ge_atTop N] with k hk hkN
      have hsp := curvatureRadius_le_add_riemannianEDistOf (S k)
        ((Q.chart k).slice ⟨t, (hadm k hkN t.2.1).1⟩ (Q.toCarrier k p)).val
        ((Q.chart k).slice ⟨t, (hadm k hkN t.2.1).1⟩ (Q.toCarrier k q)).val t
      have hdist := hk (hadm k hkN t.2.1).1
      simpa only [F, dite_eq_left hkN] using hsp.trans (add_le_add le_rfl hdist.le)
    have he : ENNReal.ofReal r = riemannianEDistOf (Q.lim.metric t) p q + ε := by
      dsimp only [r]
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg,
        ENNReal.ofReal_toReal hd, ENNReal.ofReal_coe_nnreal]
    simpa only [he, add_assoc] using hh
  · intro t₀ p
    obtain ⟨U, hU, hp, hsource, L, hL, δ, hδ, hw, hb⟩ :=
      Q.exists_local_eventually_twoPoint_edist_le t₀.2.1 p
    let δ' : ℝ := min δ ((T - t₀) / 2)
    have hδ' : 0 < δ' := lt_min hδ (half_pos (sub_pos.mpr t₀.2.2))
    have hsub : Icc ((t₀ : ℝ) - δ') ((t₀ : ℝ) + δ') ⊆
        Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) := by
      have hle : δ' ≤ δ := min_le_left _ _
      apply Icc_subset_Icc <;> linarith
    have hw' : Icc ((t₀ : ℝ) - δ') ((t₀ : ℝ) + δ') ⊆
        interior Q.lim.times ∩ Iio T := by
      intro t ht
      refine ⟨hw (hsub ht), ?_⟩
      have hle : δ' ≤ (T - t₀) / 2 := min_le_right _ _
      have hbefore := t₀.2.2
      change t < T
      linarith [ht.2]
    refine ⟨U, hU, hp, hsource, L, hL, δ', hδ', hw', ?_⟩
    intro t x hx y hy
    apply le_of_tendsto_of_tendsto (hg (⟨t, hw' t.2⟩, x))
      ((hg (⟨t, hw' t.2⟩, y)).add tendsto_const_nhds)
    filter_upwards [hb, eventually_ge_atTop N] with k hk hkN
    obtain ⟨hwk, hpair⟩ := hk
    have hdist := (hpair ⟨t, hsub t.2⟩ x hx y hy).2
    have hsp := curvatureRadius_le_add_riemannianEDistOf (S k)
      ((Q.chart k).slice ⟨t, (hwk (hsub t.2)).1⟩ (Q.toCarrier k x)).val
      ((Q.chart k).slice ⟨t, (hwk (hsub t.2)).1⟩ (Q.toCarrier k y)).val t
    simpa only [F, dite_eq_left hkN] using hsp.trans (add_le_add le_rfl hdist)

/-- The unique continuous radius chosen from the original dense data retains the
full squared-time and convergence payload, together with both spatial comparisons. -/
theorem exists_continuous_original_convergence_chart_radius_limit_spatial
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
      (Q : ConvergenceChart P C J) (E : Set Pinf.flow.SpaceTime)
      (r : Pinf.flow.SpaceTime → ℝ≥0∞),
      Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
      (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin
          (fun o => (MetricFlow.SmoothConvergence.extend z xs o).time)
          (fun o => (MetricFlow.SmoothConvergence.extend z xs o).point) ∅ →
        Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
          atTop (𝓝 (r z))) →
      ∃ N : ℕ, ∃ hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes,
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        let e : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → Pinf.flow.SpaceTime :=
          fun z => Q.lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
        let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
        ∃! g : C(↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier, ℝ≥0∞),
          ((EqOn g (r ∘ e) (e ⁻¹' E) ∧
            (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) ∧
            ∀ K : Set (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier),
              IsCompact K → TendstoUniformlyOn F g atTop K) ∧
            ∀ (p : Q.lim.Carrier) (s t : ↥(interior Q.lim.times ∩ Iio T)),
              g (t, p) ^ 2 ≤ g (s, p) ^ 2 +
                  ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) ∧
                g (s, p) ^ 2 ≤ g (t, p) ^ 2 +
                  ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) ∧
                (g (t, p) = ⊤ ↔ g (s, p) = ⊤) ∧
                (g (s, p) ≠ ⊤ →
                  |(g (t, p)).toReal ^ 2 - (g (s, p)).toReal ^ 2| ≤
                    2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|)) ∧
          (∀ (t : ↥(interior Q.lim.times ∩ Iio T)) (p q : Q.lim.Carrier),
            g (t, p) ≤ g (t, q) + riemannianEDistOf (Q.lim.metric t) p q) ∧
          ∀ (t₀ : ↥(interior Q.lim.times ∩ Iio T)) (p : Q.lim.Carrier),
            ∃ U : Set Q.lim.Carrier, IsOpen U ∧ p ∈ U ∧
              U ⊆ (extChartAt (𝓡 Q.lim.dim) p).source ∧
              ∃ L : ℝ≥0, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
                ∃ hw : Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) ⊆
                    interior Q.lim.times ∩ Iio T,
                  ∀ (t : Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ))
                    (x : Q.lim.Carrier), x ∈ U → ∀ (y : Q.lim.Carrier), y ∈ U →
                    g (⟨t, hw t.2⟩, x) ≤ g (⟨t, hw t.2⟩, y) +
                      L * edist (extChartAt (𝓡 Q.lim.dim) p x)
                        (extChartAt (𝓡 Q.lim.dim) p y) := by
  classical
  intro sources domains P A J C Q E r hdense hdata
  obtain ⟨N, hadm, hlimit⟩ :=
    exists_continuous_original_convergence_chart_radius_limit_sq_time S hi hleft hreg hf hK hT
      pole Pinf C Q E r hdense hdata
  refine ⟨N, hadm, ?_⟩
  intro F e
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  obtain ⟨g, hg, huniq⟩ := hlimit
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · exact original_convergence_chart_radius_limit_spatial S hi hf hK hT pole Pinf C Q
      N hadm g hg.1.2.1
  · intro g' hg'
    exact huniq g' hg'.1

end Bamler.SmoothFlow
