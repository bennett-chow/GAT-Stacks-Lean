/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallCurvatureTransfer
import RicciFlow.VolumeDichotomy.BackwardMovingBallSourceWindow
import RicciFlow.VolumeDichotomy.BackwardMovingBallBound

/-! # The spacetime curvature comparison on the actual classical blow-up sequence -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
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

/-- Fatou in space and time transfers the spacetime bound from the captured regions in the
actual witness charts. Coverage is needed only at interior points of the open moving balls.
A single subsequence of bounded spacetime masses suffices. -/
theorem backwardMovingBall_integral_le_of_captured_sets
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (hdim : Module.finrank ℝ E = 4)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p) {ε B q D : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hB : 1 ≤ B) (hq : 1 ≤ q) (hD : 0 ≤ D)
    (U : ℕ → ℝ → Set M) (hU : ∀ j s, MeasurableSet (U j s))
    (hcap : ∀ s ∈ Icc (1 - q) 0,
      ∀ x ∈ riemannianBallOf (scalarCanonicalMetric hn s) p (Real.sqrt q),
      ∀ᶠ j in atTop, x ∈ U j s) :
    let n := backwardMovingBallSourceDepth B q
    let m := fun j s => comparisonSetCurvatureMass (W.metricExtension n j s) (U j s) ε
    (∀ j, AEMeasurable (m j) (volume.restrict (Icc (1 - q) 0))) →
    (∃ᶠ j in atTop, (∫⁻ s in Icc (1 - q) 0, m j s) ≤ ENNReal.ofReal D) →
    (∫ s in Icc (1 - q) 0,
      openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε) ≤ D := by
  intro n m hm hbound
  let u := fun s => openBallCurvatureMoment (scalarCanonicalMetric hn s) p (Real.sqrt q) ε
  let ν := volume.restrict (Icc (1 - q) 0)
  have hslice (s : ℝ) (hs : s ∈ Icc (1 - q) 0) :
      ENNReal.ofReal (u s) ≤ liminf (fun j => m j s) atTop := by
    have htime := backwardMovingBall_estimate_window_subset hB (zero_le_one.trans hq) hs
    have hc : MetricCInfConvergenceOnCompacts (fun j => W.metricExtension n j s)
        (scalarCanonicalMetric hn s) g := by
      intro K hK k δ hδ
      obtain ⟨j,hj⟩ := W.backwardMovingBall_metric_jets B q hK k hδ
      exact ⟨j,fun l hl => (hj l hl).2 s htime⟩
    exact openBallCurvatureMoment_le_liminf_of_comparison_sets g _ _ hc
      (fun j => U j s) (fun j => hU j s) p _ ε hε1 (hcap s hs)
  have hi : Integrable u ν :=
    backwardMovingBall_integrableOn_slab hn hdim p hp (zero_lt_one.trans_le hq) hε hε1
  apply (ENNReal.ofReal_le_ofReal_iff hD).mp
  change ENNReal.ofReal (∫ t, u t ∂ν) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ =>
    integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  apply le_trans (b := ∫⁻ t, liminf (fun j => m j t) atTop ∂ν)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (α := ℝ))] with s hs
    exact hslice s hs
  · exact (lintegral_liminf_le' hm).trans (liminf_le_of_frequently_le' hbound)

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
