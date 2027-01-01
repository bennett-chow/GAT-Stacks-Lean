/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallSpacetime
import RicciFlow.VolumeDichotomy.ClosedMovingBallChartMass
import RicciFlow.VolumeDichotomy.ClosedMovingBallChartDomains

/-! # Transfer from curvature regions on the original rescaled closed flow -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace CandidateCanonicalLimitWitness

/-- Source-region bound for the ordinary ball. Each limiting interior point must eventually
map to the measurable closed-source estimate region. Only the actual source-region
mass requires time measurability. The all-time agreement domains are supplied by the witness. -/
theorem backwardMovingBall_integral_le_of_closed_source_regions
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p) {ε B q D : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hB : 1 ≤ B) (hq : 1 ≤ q) (hD : 0 ≤ D)
    (P : ℕ → ℝ → Set N) (hP : ∀ j s, MeasurableSet (P j s)) :
    let n := backwardMovingBallSourceDepth B q
    let Φ := fun j => W.commonMaps ((W.tail n).offset + j)
    let m := fun j s => comparisonSetCurvatureMass (W.closedComparisonMetric n j s) (P j s) ε
    (∀ s ∈ Icc (1-q) 0, ∀ x ∈ riemannianBallOf (scalarCanonicalMetric hn s) p (Real.sqrt q),
      ∀ᶠ j in atTop, Φ j x ∈ P j s) →
    (∀ j, AEMeasurable (m j) (volume.restrict (Icc (1-q) 0))) →
    (∃ᶠ j in atTop, (∫⁻ s in Icc (1-q) 0, m j s) ≤ ENNReal.ofReal D) →
    (∫ s in Icc (1-q) 0,
      openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε) ≤ D := by
  intro n Φ m hcap hm hbound
  let u := fun s => openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε
  let ν := volume.restrict (Icc (1-q) 0)
  have hslice (s : ℝ) (hs : s ∈ Icc (1-q) 0) :
      ENNReal.ofReal (u s) ≤ liminf (fun j => m j s) atTop := by
    let U := fun j => (W.closedChartAgreement n j : Set M) ∩ (Φ j : M → N) ⁻¹' P j s
    have hU (j : ℕ) : MeasurableSet (U j) :=
      closedChart_preimage_measurable (Φ j) _ (W.closedChartAgreement_subset n j) (hP j s)
    have hc : MetricCInfConvergenceOnCompacts (fun j => W.metricExtension n j s)
        (scalarCanonicalMetric hn s) g := by
      intro K hK k δ hδ
      obtain ⟨j,hj⟩ := W.backwardMovingBall_metric_jets B q hK k hδ
      exact ⟨j,fun l hl => (hj l hl).2 s (backwardMovingBall_estimate_window_subset hB
        (zero_le_one.trans hq) hs)⟩
    have hin (x : M) (hx : x ∈ riemannianBallOf (scalarCanonicalMetric hn s) p (Real.sqrt q)) :
        ∀ᶠ j in atTop, x ∈ U j := by
      filter_upwards [W.eventually_subset_closedChartAgreement n (isCompact_singleton (x := x)),
        hcap s hs x hx]
        with j hag hmem
      exact ⟨hag (mem_singleton x),hmem⟩
    apply (openBallCurvatureMoment_le_liminf_of_comparison_sets g _ _ hc U hU p _ ε hε1 hin).trans
    apply liminf_le_liminf (Eventually.of_forall fun j => ?_)
    change comparisonSetCurvatureMass _ ((W.closedChartAgreement n j : Set M) ∩
      (Φ j : M → N) ⁻¹' P j s) ε ≤ m j s
    rw [comparisonSetCurvatureMass_eq_chart_preimage _ _ (Φ j) (W.closedChartAgreement n j)
      (W.closedChartAgreement_subset n j)
      (fun _ hx => W.closedChartAgreement_metric n j hx s) _ (hP j s) ε]
    exact lintegral_mono_set inter_subset_right
  have hi : Integrable u ν :=
    backwardMovingBall_integrableOn_slab hn hdim p hp (zero_lt_one.trans_le hq) hε hε1
  apply (ENNReal.ofReal_le_ofReal_iff hD).mp
  change ENNReal.ofReal (∫ s, u s ∂ν) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ =>
    integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  apply le_trans (b := ∫⁻ s, liminf (fun j => m j s) atTop ∂ν)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (α := ℝ))] with s hs
    exact hslice s hs
  · exact (lintegral_liminf_le' hm).trans (liminf_le_of_frequently_le' hbound)

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
