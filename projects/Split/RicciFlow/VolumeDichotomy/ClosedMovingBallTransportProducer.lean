/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportSourceStrip
import RicciFlow.VolumeDichotomy.ClosedMovingBallDyadicMoment

/-! # The witness-only dyadic Ricci producer -/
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

/-- The genuine witness supplies the local Ricci consumer with α=1.
The finitely many relevant strips share one late source column at each q. -/
theorem exists_closedMomentDyadicRicciStatement
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ W.ClosedMomentDyadicRicciStatement p 1 K₀ := by
  obtain ⟨K₀, hK₀, hstrip⟩ := W.exists_eventually_closed_source_strip_ricci_bound p hp
  refine ⟨K₀, hK₀, ?_⟩
  intro B q hB hq
  let n := backwardMovingBallSourceDepth B q
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let F : Set ℕ := {k | (2 : ℝ)^k ≤ q}
  have hF : F.Finite := by
    apply (Set.finite_Iic ⌈q⌉₊).subset
    intro k hk
    have hk' : (k : ℝ) < (2 : ℝ)^k := by exact_mod_cast k.lt_two_pow_self
    have hle := hk'.le.trans (hk.trans (Nat.le_ceil q))
    exact_mod_cast hle
  have hfamily : ∀ᶠ j in atTop, ∀ k ∈ F,
      ∀ w ∈ Icc (closedMovingBallStripTime (k+1)) (closedMovingBallStripTime k),
      ∀ y ∈ riemannianBallOf (W.closedComparisonMetric n j (closedMovingBallStripTime k))
        (W.commonMaps ((W.tail n).offset+j) p) (closedMovingBallStripRadius k),
        Real.sqrt (Tensor0SBundle.normSq0S (W.closedComparisonMetric n j w) y 2
          (metricRicciAt (W.closedComparisonMetric n j w) y)) ≤
            K₀ / (closedMovingBallStripRadius k)^2 := by
    apply hF.eventually_all.mpr
    intro k hk
    let c : ℝ := 2^k
    have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
    have hc0 : 0 < c := zero_lt_one.trans_le hc
    have hwin : Icc (1 - 2 * c) (1 - c) ⊆ (classicalSlab n).carrier := by
      intro t ht
      apply backwardMovingBall_background_subset_classicalSlab B q
      have hBq := mul_le_mul_of_nonneg_right hB hq0.le
      have hcq : c ≤ q := hk
      exact ⟨by nlinarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [hstrip c hc n hwin] with j hj
    intro w hw y hy
    have hw' : w ∈ Icc (1 - 2 * c) (1 - c) := by
      simpa only [closedMovingBallStripTime, pow_succ, c, mul_comm] using hw
    let ζ := (w-(1-c))/c
    have hζ : ζ ∈ Icc (-1 : ℝ) 0 := by
      constructor
      · apply (le_div_iff₀ hc0).mpr
        linarith [hw'.1]
      · apply (div_le_iff₀ hc0).mpr
        linarith [hw'.2]
    have hwζ : 1 - c + c*ζ = w := by
      dsimp [ζ]
      field_simp [hc0.ne']
      ring
    have hr : Real.sqrt c = closedMovingBallStripRadius k := by
      change Real.sqrt ((2 : ℝ)^k) = _
      rw [← closedMovingBallStripRadius_sq, Real.sqrt_sq (closedMovingBallStripRadius_pos k).le]
    have hy' : y ∈ riemannianBallOf (W.closedComparisonMetric n j (1-c))
        (W.commonMaps ((W.tail n).offset+j) p) (Real.sqrt c) := by
      simpa only [closedMovingBallStripTime, c, hr] using hy
    have hh := hj ζ hζ y hy'
    rw [hwζ] at hh
    simpa only [closedMovingBallStripRadius_sq, c] using hh
  filter_upwards [hfamily] with j hj
  intro k hk w hw y hy
  exact hj k hk w hw y (by simpa only [one_mul] using hy)

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
