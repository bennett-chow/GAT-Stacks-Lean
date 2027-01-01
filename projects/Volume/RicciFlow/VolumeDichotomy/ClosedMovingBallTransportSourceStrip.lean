/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportNormalizedJets
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportNormalizedCurvature
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportModelStability
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportCanonicalCompact
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportCapture
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportCurvature
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportBalls
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportRicci

/-! # Actual source Ricci control on one normalized strip -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness

variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
  (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A single constant precedes all backward scales. The conclusion controls
whole actual source balls, using the original common charts and one late column. -/
theorem exists_eventually_closed_source_strip_ricci_bound
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ c : ℝ, 1 ≤ c → ∀ n : ℕ,
      Icc (1 - 2 * c) (1 - c) ⊆ (classicalSlab n).carrier →
      ∀ᶠ j in atTop, ∀ s ∈ Icc (-1 : ℝ) 0,
        ∀ y ∈ riemannianBallOf (W.closedComparisonMetric n j (1 - c))
          (W.commonMaps ((W.tail n).offset+j) p) (Real.sqrt c),
          Real.sqrt (Tensor0SBundle.normSq0S (W.closedComparisonMetric n j (1 - c + c * s)) y 2
            (metricRicciAt (W.closedComparisonMetric n j (1 - c + c * s)) y)) ≤ K₀ / c := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; decide⟩
  obtain ⟨B, hB, hbound⟩ := closedMovingBall_exists_normalized_metric_jet_bound hn p 4
  let d : ℝ := Module.finrank ℝ E
  refine ⟨d^2 * B, mul_nonneg (sq_nonneg _) hB.le, ?_⟩
  intro c hc n hwin
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let r := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc0
  let Φ := canonicalPoleDiffeomorph hn (1 - c)
  let K := riemannianClosedBallOf (scalarCanonicalMetric hn (1 - c)) p (3 * r)
  have hK : IsCompact K := closedMovingBall_canonical_closed_ball_compact hn p (3 * r)
    (by linarith)
  have hanchor : Icc (1 - c) (1 - c) ⊆ (classicalSlab n).carrier := by
    intro t ht
    have he : t = 1 - c := le_antisymm ht.2 ht.1
    subst t
    exact hwin ⟨by linarith, le_rfl⟩
  have hcap := W.eventually_closed_source_ball_subset_image n le_rfl hanchor hK p
    (fun _ => r) (fun _ => 3 * r)
    (fun t ht => by
      have he : t = 1 - c := le_antisymm ht.2 ht.1
      subst t
      exact hK)
    (fun t ht => by
      have he : t = 1 - c := le_antisymm ht.2 ht.1
      subst t
      exact Subset.rfl)
    (fun _ _ => by linarith)
  have hC := closedMovingBall_model_closed_ball_compact hn p 4
  filter_upwards [hcap, W.eventually_subset_closedChartAgreement n hK,
    W.eventually_closed_normalized_relative_two_jets n hc hwin hC] with j hjcap hjU hjjet
  intro s hs y hy
  obtain ⟨z, hz, rfl⟩ := hjcap (1 - c) ⟨le_rfl, le_rfl⟩ hy
  have hz3 : Φ z ∈ riemannianClosedBallOf g p 3 := by
    have hz' : z ∈ riemannianClosedBallOf (scalarCanonicalMetric hn (1 - c)) p (r * 3) := by
      simpa only [scalarCanonicalMetric, mul_comm] using hz
    rw [closedMovingBall_anchor_closed_ball hn p hp c hc0 3] at hz'
    exact hz'
  have hz4 : Φ z ∈ riemannianClosedBallOf g p 4 :=
    hz3.trans (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 4))
  let H := closedMovingBallNormalizeMetric c hc0 Φ (W.metricExtension n j (1 - c + c * s))
  have hb := hbound s hs (Φ z) hz4 H (fun k hk => hjjet s hs (Φ z) hz4 k hk)
  have he := closedMovingBall_normalized_curvature_norm c hc0 Φ
    (W.metricExtension n j (1 - c + c * s)) (Φ z)
  simp only [Diffeomorph.symm_apply_apply] at he
  have hOld : c * curvDerivNorm 0 (W.metricExtension n j (1 - c + c * s)) z ≤ B := by
    rw [← he]
    exact hb
  rw [W.closedChartAgreement_curvature_norm n j 0 (1 - c + c * s) (hjU hz)] at hOld
  let G := W.closedComparisonMetric n j (1 - c + c * s)
  let y := W.commonMaps ((W.tail n).offset+j) z
  have hRic := closedMovingBall_ricci_norm_le_curvature_norm G y
  have he0 : curvDerivNorm 0 G y = Real.sqrt (Tensor0SBundle.normSq0S G y 4
      (metricRm04At G y)) := by
    rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
    rfl
  rw [← he0] at hRic
  apply hRic.trans
  apply (le_div_iff₀ hc0).mpr
  have hm := mul_le_mul_of_nonneg_left hOld (sq_nonneg d)
  dsimp [d, G, y] at *
  nlinarith only [hm]

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
