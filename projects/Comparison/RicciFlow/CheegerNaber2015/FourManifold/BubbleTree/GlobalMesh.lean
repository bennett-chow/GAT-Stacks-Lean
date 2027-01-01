/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.Scale

/-! Covering a compact-diameter original manifold by a uniformly bounded number of unit balls. -/
noncomputable section
open Set Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The initial cover of Section 8.4, uniformly before every original manifold. -/
theorem exists_global_unit_mesh_of_diameter {D : ℝ} (hD : 0 ≤ D) :
    ∃ N : ℕ, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      RicciBoundedBelow g (-3) → (∀ x y, (riemannianEDistOf g x y).toReal ≤ D) →
      ∃ S : Finset M, S.card ≤ N ∧ ∀ x : M, ∃ q ∈ S, x ∈ riemannianBallOf g q 1 := by
  let R := D+1
  have hR : 0 < R := by dsimp [R]; linarith
  let V := hyperbolicRadialVolume 1 3 (R+1/2) / hyperbolicRadialVolume 1 3 (1/2/3)
  have hV : 0 ≤ V := div_nonneg (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
    (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
  refine ⟨⌈V^2⌉₊,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic hd
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let p := Classical.arbitrary M
  obtain ⟨S,_,hcov,hcount⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower g hg
    zero_le_one hR.le (by norm_num : (0:ℝ) < 1/2) (by simpa using hRic) p
  have hn : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal V ^ 2 := by
    simpa only [V,finrank_euclideanSpace_fin] using hcount
  rw [← ENNReal.ofReal_pow hV,← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hn
  refine ⟨S,by exact_mod_cast hn.trans (Nat.le_ceil _),?_⟩
  intro y
  have hy : y ∈ riemannianClosedBallOf g p R :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) hR.le).mpr
      ((hd p y).trans (by dsimp [R]; linarith))
  obtain ⟨q,hq,hyq⟩ := hcov y hy
  rw [riemannianEDistOf_comm] at hyq
  exact ⟨q,hq,hyq.trans_lt (by norm_num)⟩
end DifferentialGeometry.FourManifold
