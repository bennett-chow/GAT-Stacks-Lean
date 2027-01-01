/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartModulus
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalDistance
/-! # A uniform local modulus for original radii in convergence charts
The actual chart distance comparison and original support-chart radius modulus
give one stage-independent error, measured in a fixed limit reference metric.
The chosen closed time window lies strictly before the original terminal pole.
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
/-- Actual original-source convergence charts have a local radius modulus uniform
in every sufficiently late stage, with one fixed limit-chart reference metric. -/
theorem exists_local_original_convergence_chart_radius_modulus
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
      (Q : ConvergenceChart P C J) {t₀ : ℝ}, t₀ ∈ interior Q.lim.times → t₀ < T →
      ∀ p : Q.lim.Carrier,
        ∃ R : ℝ, 0 < R ∧ IsCompact (riemannianClosedBallOf (Q.lim.metric t₀) p R) ∧
          ∃ δ : ℝ, 0 < δ ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ interior Q.lim.times ∧ t₀ + δ < T ∧
            ∀ᶠ k in atTop,
              ∃ hw : Icc (t₀ - δ) (t₀ + δ) ⊆ (Q.chart k).openTimes,
                ∃ h₀ : t₀ ∈ (Q.chart k).openTimes,
                  ∀ (q : Q.lim.Carrier) (s : Icc (t₀ - δ) (t₀ + δ)),
                    riemannianEDistOf (Q.lim.metric t₀) p q < ENNReal.ofReal R →
                    let e := ENNReal.ofReal 2 * riemannianEDistOf (Q.lim.metric t₀) p q +
                      ENNReal.ofReal (Real.sqrt (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t₀|))
                    curvatureRadius (S k) ((Q.chart k).slice ⟨t₀, h₀.1⟩ (Q.toCarrier k p)).val t₀ ≤
                        curvatureRadius (S k) ((Q.chart k).slice ⟨s, (hw s.2).1⟩
                          (Q.toCarrier k q)).val s + e ∧
                      curvatureRadius (S k) ((Q.chart k).slice ⟨s, (hw s.2).1⟩
                          (Q.toCarrier k q)).val s ≤
                        curvatureRadius (S k) ((Q.chart k).slice ⟨t₀, h₀.1⟩
                          (Q.toCarrier k p)).val t₀ + e := by
  intro sources domains P A J C Q t₀ ht₀ htT p
  obtain ⟨R, hR, hB, δ, hδ, hwin, hb⟩ := Q.exists_local_eventually_edist_le ht₀ p
  let η := min δ ((T - t₀) / 2)
  have hη : 0 < η := lt_min hδ (half_pos (sub_pos.mpr htT))
  have hsub : Icc (t₀ - η) (t₀ + η) ⊆ Icc (t₀ - δ) (t₀ + δ) := by
    intro t ht
    have hηδ : η ≤ δ := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hbefore : t₀ + η < T := by
    have hh : η ≤ (T - t₀) / 2 := min_le_right _ _
    linarith
  have hcenter : t₀ ∈ Icc (t₀ - η) (t₀ + η) := by constructor <;> linarith
  refine ⟨R, hR, hB, η, hη, hsub.trans hwin, hbefore, ?_⟩
  filter_upwards [hb] with k hk
  obtain ⟨hw, hdist⟩ := hk
  let hw' : Icc (t₀ - η) (t₀ + η) ⊆ (Q.chart k).openTimes := hsub.trans hw
  let h₀ : t₀ ∈ (Q.chart k).openTimes := hw' hcenter
  refine ⟨hw', h₀, ?_⟩
  intro q s hq e
  have hh := original_support_chart_curvatureRadius_comparison (S k) (hi k) (hleft k)
    (hreg k) (hf k) (hK k) (hT k) (pole k) (Q.chart k)
    (by linarith : t₀ - η < t₀ + η) hw' hbefore (Q.toCarrier k p) (Q.toCarrier k q)
    s ⟨t₀, hcenter⟩
  have hd := hdist ⟨t₀, hsub hcenter⟩ q hq
  have he : edist ((Q.chart k).slice ⟨t₀, h₀.1⟩ (Q.toCarrier k p))
        ((Q.chart k).slice ⟨t₀, h₀.1⟩ (Q.toCarrier k q)) +
        ENNReal.ofReal (Real.sqrt (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t₀|)) ≤ e :=
    add_le_add hd le_rfl
  exact ⟨hh.1.trans (add_le_add le_rfl he), hh.2.trans (add_le_add le_rfl he)⟩
end Bamler.SmoothFlow
