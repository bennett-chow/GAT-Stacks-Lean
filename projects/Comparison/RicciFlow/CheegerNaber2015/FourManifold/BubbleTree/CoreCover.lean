/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.ChildPatch
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Noncollapse

/-! Uniform covering of a whole terminal core by patches of strictly decreasing group order. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- A uniform mesh of every terminal core, with all centers in the core itself. -/
theorem exists_four_core_mesh {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (hR : RicciBoundedBelow g (-3)) (x : M)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    ∃ S : Finset M, S.card ≤ ⌈(Real.exp 6 * 99^4)^2⌉₊ ∧
      (S : Set M) ⊆ riemannianClosedBallOf g x s ∧
      ∀ y ∈ riemannianClosedBallOf g x s, ∃ q ∈ S, y ∈ riemannianBallOf g q (s / 16) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  have hcurv : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ)*(-(1^2))) := by
    simpa using hR
  obtain ⟨S,hS,hnet,hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower g hg
    zero_le_one hs.le (show 0 < s/32 by positivity) hcurv x
  let D := hyperbolicRadialVolume 1 3 (s+s/32) / hyperbolicRadialVolume 1 3 (s/32/3)
  have hD : 0 ≤ D := div_nonneg (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
    (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
  have hratio := hyperbolicRadialVolume_ratio_le_power 3 zero_le_one
    (show 0 < s/32/3 by positivity) (show s/32/3 ≤ s+s/32 by linarith)
  have hconst : D ≤ Real.exp 6 * 99^4 := by
    apply hratio.trans
    have hdiv : (s+s/32)/(s/32/3) = 99 := by field_simp; ring
    rw [hdiv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    norm_num; linarith
  have hcard' : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal D ^ 2 := by
    simpa only [D,finrank_euclideanSpace_fin] using hcard
  rw [← ENNReal.ofReal_pow hD,← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard'
  refine ⟨S,?_,hS,?_⟩
  · exact_mod_cast (hcard'.trans (pow_le_pow_left₀ hD hconst 2)).trans (Nat.le_ceil _)
  · intro y hy
    obtain ⟨q,hq,hd⟩ := hnet y hy
    rw [riemannianEDistOf_comm] at hd
    exact ⟨q,hq,hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))⟩

/-- At every parent generation satisfying (8.61), the whole closed terminal core is
covered by a bounded number of child patches. The same relative scale floor and both
cardinality bounds work at every generation. -/
theorem exists_terminal_core_refinement {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (r₀ : ℝ) (N K : ℕ), 0 < r₀ ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      HasFourVolumeLowerBound g v → ∀ (x : M) (i β : ℕ) (Q : RoundSphereQuotient.{0,0} E 3),
      IsLabeledBodyCenter g hg δ x i Q →
      IsGreatest {l : ℕ | Real.log (Nat.card Q.Γ) - δ ≤
        logVolumeRatio g δ x (dyadicRadius l / 4)} β →
      ∃ S : Finset M, S.card ≤ K ∧ (S : Set M) ⊆ riemannianClosedBallOf g x (dyadicRadius β) ∧
        (∀ y ∈ riemannianClosedBallOf g x (dyadicRadius β),
          ∃ q ∈ S, y ∈ riemannianBallOf g q (dyadicRadius β / 16)) ∧
        ∀ q ∈ S, HasSmallerOrderBodyPatch g hg δ r₀ N q (dyadicRadius β / 16)
          (div_pos (dyadicRadius_pos β) (by norm_num)) (Nat.card Q.Γ) := by
  obtain ⟨r₀,N,hr₀,H⟩ := exists_smaller_order_body_patches hv hδ hδ₁
  refine ⟨r₀,N,⌈(Real.exp 6 * 99^4)^2⌉₊,hr₀,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic hvol x i β Q hparent hβ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hR := ricciBoundedBelow_of_metricRicci_norm_le g 3 (fun z => (hRic z).trans (by linarith))
  have hs : 0 < dyadicRadius β := dyadicRadius_pos _
  have hs₁ : dyadicRadius β ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
  obtain ⟨S,hN,hS,hcov⟩ := exists_four_core_mesh g hg hR x hs hs₁
  refine ⟨S,hN,hS,hcov,?_⟩
  intro q hq
  exact H M g hg hRic x q i β Q hparent hβ (hS hq) _ (by positivity) (by linarith)
    (hvol q _ (by positivity) (by linarith))
end DifferentialGeometry.FourManifold
