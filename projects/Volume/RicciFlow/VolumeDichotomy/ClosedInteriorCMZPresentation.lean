/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence
import RicciFlow.VolumeDichotomy.ClosedTangentBasedNormalized
import RicciFlow.VolumeDichotomy.ClosedPresentationIsometry

/-! # The closed-source hypothesis for Chan–Ma–Zhang on actual interior rescalings -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
variable {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
  (hN : P.AllPoleNashLower L) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
  (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
  (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
  (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] (κ : ℕ → ℕ)

include P hN hH in
/-- One fixed entropy floor gives an ordinary closed presentation of every
member of the actual interior tangent source family, at the prescribed
pole. Extracting a different subsequence of these members does not change
the floor. -/
theorem ClosedNoncollapsedLimitPresentation.interiorTangentSource_presentation (n : ℕ) :
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (interiorTangentSourceFamily Q full hb z T scale κ (some n))) := by
  let c := scale (κ n)
  let B := closedInteriorBasedPole Q full hb z
  have hB : (B : ℝ) < h := by
    simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hb
  obtain ⟨S⟩ := P.normalizedPast_presentation hN hH B hB z c
  let e := closedInteriorNormalizedPastPairIsometry Q full hb z c
  let e' : AEIsometry (interiorTangentSourceFamily Q full hb z T scale κ (some n))
      (normalizedPastPair Q B z c) :=
    {toAEFlowIsometry := e.toAEFlowIsometry, map_probability := e.map_probability}
  exact ⟨S.of_pair_isometry e'.symm⟩

include P hN hH in
/-- Apply the published geometric comparison for uniformly noncollapsed
F-limit flows to the exact interior-rescaling family at its prescribed
negative time. The original concentration is available for the selected
representative from its closed compactness bounds. -/
theorem ClosedNoncollapsedLimitPresentation.interiorTangentSource_pointedComparison
    (hCMZ : CMZPointedSliceComparisonStatement E N) (hdim : Module.finrank ℝ E = 4)
    (hT : ∃ B : ℝ, Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) B T)) :
    let A := interiorTangentSourceFamily Q full hb z T scale κ
    ∀ (C : Correspondence.{u,u} (fun o => (A o).flow) (Iic 0)) (J : Set ℝ),
      ConvergesWithinOnCompacts A C J → ∀ {s : ℝ}, s < 0 →
      ∀ hs : ∀ o, s ∈ (A o).times,
        (∀ x : T.flow.Slice ⟨s,hs none⟩, T.flow.IsRegularPoint ⟨⟨s,hs none⟩,x⟩) →
        ∀ (R : ∀ n, RiemannianSliceRealization (I := 𝓡 4) ((A (some n)).flow.Slice ⟨s,hs (some n)⟩))
          (R₀ : RiemannianSliceRealization (I := 𝓡 4) (T.flow.Slice ⟨s,hs none⟩)),
          Nonempty (CMZPointedSliceComparison A hs R R₀) := by
  intro A C J H s hs0 hs hreg R R₀
  have hsource := P.interiorTangentSource_presentation hN hH full hb z T scale κ
  obtain ⟨B,S⟩ := hT
  apply hCMZ hdim A C J H ⟨L,Eventually.of_forall hsource⟩ _ hs0 hs hreg R R₀
  refine ⟨B,?_⟩
  obtain ⟨T'⟩ := S
  have e : AEIsometry T (A none) :=
    {toAEFlowIsometry := AEFlowIsometry.refl T.flow,
      map_probability := (AEIsometry.refl T).map_probability}
  exact ⟨T'.of_pair_isometry e⟩

end RicciFlow.VolumeDichotomy
