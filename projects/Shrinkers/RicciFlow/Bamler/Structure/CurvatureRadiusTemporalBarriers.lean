/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartSquaredTime
/-! # Finite temporal control of the actual chart-limit curvature radius
The actual original-radius limit has integrated squared-time control wherever it is
finite. Explicit affine functions support it in the stated past or future direction
on admitted closed windows. A derivative bound requires a genuine derivative at an
interior time. These are temporal conclusions, not joint spatial PDE barriers.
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
/-- On a finite actual chart worldline, integrated squared-radius control yields
oriented affine temporal supports and bounds any genuine interior derivative. -/
theorem original_convergence_chart_radius_limit_temporal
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
          ∀ (p : Q.lim.Carrier) (s : ↥(interior Q.lim.times ∩ Iio T)),
            g (s, p) ≠ ⊤ →
            let Ω := interior Q.lim.times ∩ Iio T
            let Cn : ℝ := 2 * ((n : ℝ) ^ 2 + 1)
            let u : ℝ → ℝ := by
              classical
              exact fun t => if ht : t ∈ Ω then (g (⟨t, ht⟩, p)).toReal ^ 2 else 0
            (∀ t : Ω, g (t, p) ≠ ⊤) ∧
            LipschitzOnWith ⟨Cn, by positivity⟩ u Ω ∧
            (∀ a ∈ Ω, ∀ b ∈ Ω, |u b - u a| ≤ Cn * |b - a|) ∧
            (∀ t ∈ Ω, ∀ d : ℝ, HasDerivAt u d t → |d| ≤ Cn) ∧
            ∀ a b : ℝ, Icc a b ⊆ Ω → ∀ t₀ : Icc a b,
              let lowerPast : ℝ → ℝ := fun t => u t₀ - Cn * (t₀ - t)
              let upperPast : ℝ → ℝ := fun t => u t₀ + Cn * (t₀ - t)
              let lowerFuture : ℝ → ℝ := fun t => u t₀ - Cn * (t - t₀)
              let upperFuture : ℝ → ℝ := fun t => u t₀ + Cn * (t - t₀)
              ContDiff ℝ ∞ lowerPast ∧ ContDiff ℝ ∞ upperPast ∧
              ContDiff ℝ ∞ lowerFuture ∧ ContDiff ℝ ∞ upperFuture ∧
              lowerPast t₀ = u t₀ ∧ upperPast t₀ = u t₀ ∧
              lowerFuture t₀ = u t₀ ∧ upperFuture t₀ = u t₀ ∧
              HasDerivAt lowerPast Cn t₀ ∧ HasDerivAt upperPast (-Cn) t₀ ∧
              HasDerivAt lowerFuture (-Cn) t₀ ∧ HasDerivAt upperFuture Cn t₀ ∧
              (∀ t ∈ Icc a t₀, lowerPast t ≤ u t ∧ u t ≤ upperPast t) ∧
              (∀ t ∈ Icc (t₀ : ℝ) b, lowerFuture t ≤ u t ∧ u t ≤ upperFuture t) := by
  classical
  intro sources domains P A J C Q N hadm F g hg p s hs Ω Cn u
  have htime := original_convergence_chart_radius_limit_sq_time S hi hleft hreg hf hK hT
    pole Pinf C Q N hadm g hg p
  have hfinite (t : Ω) : g (t, p) ≠ ⊤ := fun ht => hs ((htime s t).2.2.1.mp ht)
  have hvalue (t : Ω) : u t = (g (t, p)).toReal ^ 2 := by
    dsimp only [u]
    rw [dite_eq_left t.2]
  have hinc : ∀ a ∈ Ω, ∀ b ∈ Ω, |u b - u a| ≤ Cn * |b - a| := by
    intro a ha b hb
    have hh := (htime ⟨a, ha⟩ ⟨b, hb⟩).2.2.2 (hfinite ⟨a, ha⟩)
    rw [← hvalue ⟨b, hb⟩, ← hvalue ⟨a, ha⟩] at hh
    simpa only [abs_sub_comm a b] using hh
  have hlip : LipschitzOnWith ⟨Cn, by positivity⟩ u Ω := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    change dist (u a) (u b) ≤ Cn * dist a b
    simpa only [Real.dist_eq] using hinc b hb a ha
  refine ⟨hfinite, hlip, hinc, ?_, ?_⟩
  · intro t ht d hd
    have hΩ : IsOpen Ω := isOpen_interior.inter isOpen_Iio
    have hh := hd.le_of_lipschitzOn (hΩ.mem_nhds ht) hlip
    change ‖d‖ ≤ Cn at hh
    simpa only [Real.norm_eq_abs] using hh
  · intro a b hw t₀ lowerPast upperPast lowerFuture upperFuture
    refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop,
      by simp [lowerPast], by simp [upperPast], by simp [lowerFuture],
      by simp [upperFuture], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [lowerPast, id_eq, mul_neg, mul_one, neg_neg] using
        ((((hasDerivAt_id (t₀ : ℝ)).const_sub (t₀ : ℝ)).const_mul Cn).const_sub (u t₀))
    · simpa only [upperPast, id_eq, mul_neg, mul_one] using
        ((((hasDerivAt_id (t₀ : ℝ)).const_sub (t₀ : ℝ)).const_mul Cn).const_add (u t₀))
    · simpa only [lowerFuture, id_eq, mul_one] using
        ((((hasDerivAt_id (t₀ : ℝ)).sub_const (t₀ : ℝ)).const_mul Cn).const_sub (u t₀))
    · simpa only [upperFuture, id_eq, mul_one] using
        ((((hasDerivAt_id (t₀ : ℝ)).sub_const (t₀ : ℝ)).const_mul Cn).const_add (u t₀))
    · intro t ht
      have h := abs_le.mp (hinc t₀ (hw t₀.2) t (hw ⟨ht.1, ht.2.trans t₀.2.2⟩))
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
      dsimp only [lowerPast, upperPast]
      constructor <;> linarith only [h.1, h.2]
    · intro t ht
      have h := abs_le.mp (hinc t₀ (hw t₀.2) t (hw ⟨t₀.2.1.trans ht.1, ht.2⟩))
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
      dsimp only [lowerFuture, upperFuture]
      constructor <;> linarith only [h.1, h.2]
end Bamler.SmoothFlow
