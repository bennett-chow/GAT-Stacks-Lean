/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportJets
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportNormalize

/-! # Relative jets after fixed strip normalization -/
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

/-- One fixed strip inherits small normalized relative jets from the original
witness. The compact set is pulled back by the actual fixed pole diffeomorphism;
only the late-column threshold depends on c. -/
theorem eventually_closed_normalized_relative_two_jets
    (n : ℕ) {c : ℝ} (hc : 1 ≤ c)
    (hwin : Icc (1 - 2 * c) (1 - c) ⊆ (classicalSlab n).carrier)
    {C : Set M} (hC : IsCompact C) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc (-1 : ℝ) 0, ∀ x ∈ C, ∀ k ≤ 2,
      metricDerivNorm k
        (closedMovingBallNormalizeMetric c (lt_of_lt_of_le zero_lt_one hc)
          (canonicalPoleDiffeomorph hn (1 - c)) (W.metricExtension n j (1 - c + c * s)))
        (scalarCanonicalMetric hn s) (scalarCanonicalMetric hn s) x ≤ 1/2 := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let Φ := canonicalPoleDiffeomorph hn (1 - c)
  let K := (Φ.symm : M → M) '' C
  have hK : IsCompact K := hC.image Φ.symm.continuous
  let δ := (1/2 : ℝ) / (c + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [W.eventually_closed_relative_metric_jets n (by linarith) hwin hK 2 hδ]
    with j hj
  intro s hs x hx k hk
  have hτ : 1 - c + c * s ∈ Icc (1 - 2 * c) (1 - c) := by
    constructor <;> nlinarith [mul_nonneg hc0.le (show 0 ≤ s + 1 by linarith [hs.1]),
      mul_nonpos_of_nonneg_of_nonpos hc0.le hs.2]
  have hxK : Φ.symm x ∈ K := ⟨x, hx, rfl⟩
  have hd := (hj (1 - c + c * s) hτ (Φ.symm x) hxK k hk).le
  have he := closedMovingBall_normalized_relative_jet c hc0 Φ
    (W.metricExtension n j (1 - c + c * s)) (scalarCanonicalMetric hn (1 - c + c * s)) k x
  rw [closedMovingBall_normalized_canonical_metric hn c hc0
    (show s < 1 from hs.2.trans_lt zero_lt_one)] at he
  rw [he]
  have hf : Real.sqrt (c ^ k) ≤ c + 1 := by
    interval_cases k
    · simp only [pow_zero, Real.sqrt_one]; linarith
    · simp only [pow_one]
      apply (Real.sqrt_le_iff).mpr
      constructor <;> nlinarith
    · rw [Real.sqrt_sq hc0.le]
      linarith
  have hm := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (c ^ k))
  have hb := mul_le_mul_of_nonneg_right hf hδ.le
  have heδ : (c + 1)*δ = 1/2 := by
    dsimp [δ]
    field_simp [ne_of_gt (by linarith : 0 < c + 1)]
  change Real.sqrt (c ^ k) * _ ≤ 1/2
  exact hm.trans (hb.trans_eq heδ)

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
