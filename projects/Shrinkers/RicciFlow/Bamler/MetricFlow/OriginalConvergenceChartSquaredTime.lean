/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartRadiusLimit
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartSquaredTime
/-! # Squared-time control of the actual original-radius chart limit
The actual source-chart worldline comparison passes to the same continuous limit
constructed from dense original-radius data. Both extended inequalities retain
infinity; conversion to a real squared increment is guarded by finiteness.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

private theorem sq_bounds_top_and_toReal {a b : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hab : a ^ 2 ≤ b ^ 2 + ENNReal.ofReal c)
    (hba : b ^ 2 ≤ a ^ 2 + ENNReal.ofReal c) :
    (a = ⊤ ↔ b = ⊤) ∧ (b ≠ ⊤ → |a.toReal ^ 2 - b.toReal ^ 2| ≤ c) := by
  have transfer {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2 + ENNReal.ofReal c)
      (hx : x = ⊤) : y = ⊤ := by
    rw [hx, ENNReal.top_pow (by decide), top_le_iff, ENNReal.add_eq_top] at h
    exact ENNReal.eq_top_of_pow 2 (h.resolve_right ENNReal.ofReal_ne_top)
  have ht : a = ⊤ ↔ b = ⊤ := ⟨transfer hab, transfer hba⟩
  refine ⟨ht, fun hb => ?_⟩
  have ha : a ≠ ⊤ := fun h => hb (ht.mp h)
  have h₁ := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hb, ENNReal.ofReal_ne_top⟩) hab
  have h₂ := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top ha, ENNReal.ofReal_ne_top⟩) hba
  simp only [ENNReal.toReal_add (ENNReal.pow_ne_top hb) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.pow_ne_top ha) ENNReal.ofReal_ne_top,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hc] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Any pointwise limit of the actual original radii in one convergence chart
inherits both squared-time bounds, infinity propagation and finite real increments.
The comparison is along one fixed chart point at all admitted strict-past times. -/
theorem original_convergence_chart_radius_limit_sq_time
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
      (Q : ConvergenceChart P C J) (N : ℕ)
      (hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes),
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        ∀ g : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞,
          (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) →
          ∀ (p : Q.lim.Carrier) (s t : ↥(interior Q.lim.times ∩ Iio T)),
              g (t, p) ^ 2 ≤ g (s, p) ^ 2 +
                  ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) ∧
                g (s, p) ^ 2 ≤ g (t, p) ^ 2 +
                  ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) ∧
                (g (t, p) = ⊤ ↔ g (s, p) = ⊤) ∧
                (g (s, p) ≠ ⊤ →
                  |(g (t, p)).toReal ^ 2 - (g (s, p)).toReal ^ 2| ≤
                    2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) := by
  intro sources domains P A J C Q N hadm F g hg p s t
  have bound (s t : ↥(interior Q.lim.times ∩ Iio T)) :
      g (t, p) ^ 2 ≤ g (s, p) ^ 2 +
        ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) := by
    by_cases heq : s = t
    · subst t
      simp only [sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero, add_zero, le_refl]
    let a := min (s : ℝ) t
    let b := max (s : ℝ) t
    have hab : a < b := min_lt_max.mpr (fun h => heq (Subtype.ext h))
    have hw : Icc a b ⊆ interior Q.lim.times :=
      Q.lim.ordConnected_times.interior.uIcc_subset s.2.1 t.2.1
    have hbefore : b < T := max_lt s.2.2 t.2.2
    let ss : Icc a b := ⟨s, min_le_left _ _, le_max_left _ _⟩
    let tt : Icc a b := ⟨t, min_le_right _ _, le_max_right _ _⟩
    have hb : ∀ᶠ k in atTop,
        F k (t, p) ^ 2 ≤ F k (s, p) ^ 2 +
          ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hkw : Icc a b ⊆ (Q.chart k).openTimes := (hadm k hk).trans' hw
      have hh := original_support_chart_curvatureRadius_sq_comparison
        (S k) (hi k) (hleft k) (hreg k) (hf k) (hK k) (hT k) (pole k)
        (Q.chart k) hab hkw hbefore (Q.toCarrier k p) ss tt
      simpa only [F, dite_eq_left hk, ss, tt] using hh
    exact le_of_tendsto_of_tendsto (ENNReal.Tendsto.pow (hg (t, p)))
      ((ENNReal.Tendsto.pow (hg (s, p))).add tendsto_const_nhds) hb
  have hst := bound s t
  have hts := bound t s
  rw [abs_sub_comm (t : ℝ) s] at hts
  exact ⟨hst, hts, sq_bounds_top_and_toReal (by positivity) hst hts⟩

/-- The unique continuous chart radius selected by dense original-radius data
retains its dense agreement and pointwise/compact-uniform convergence, and also
satisfies the original-dimensional squared-time bounds on every chart worldline. -/
theorem exists_continuous_original_convergence_chart_radius_limit_sq_time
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
          (EqOn g (r ∘ e) (e ⁻¹' E) ∧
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
                    2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) := by
  classical
  intro sources domains P A J C Q E r hdense hdata
  obtain ⟨N, hadm, hlimit⟩ :=
    exists_continuous_original_convergence_chart_radius_limit S hi hleft hreg hf hK hT pole
      Pinf C Q E r hdense hdata
  refine ⟨N, hadm, ?_⟩
  intro F e
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  obtain ⟨g, hg, huniq⟩ := hlimit
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · exact original_convergence_chart_radius_limit_sq_time S hi hleft hreg hf hK hT pole
      Pinf C Q N hadm g hg.2.1
  · intro g' hg'
    exact huniq g' hg'.1

end Bamler.SmoothFlow
