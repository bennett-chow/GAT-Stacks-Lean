/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.SpecialFunctions.ClippedQuadraticProfile
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.AnnularClippedExponential
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! Genuine compact Lipschitz quadratic comparison functions on the metric annulus. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A capped quadratic about an annular point admits a genuine compact
Lipschitz extension, nonnegative everywhere and exactly one on the inner closed ball. -/
theorem exists_compact_lipschitz_annular_quadratic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o x : M)
    (hx : (riemannianEDistOf g o x).toReal ∈ Ioo 1 2)
    {c s : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsr : s ≤ (riemannianEDistOf g o x).toReal - 1) :
    ∃ (q : M → ℝ) (L : ℝ≥0), HasCompactSupport q ∧
      (∀ y z, edist (q y) (q z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g y z) ∧
      (∀ y, q y ∈ Icc 0 1) ∧
      (∀ y ∈ riemannianClosedBallOf g o 1, q y = 1) ∧
      q x = 1 - c * s ^ 2 ∧
      (∀ y, (riemannianEDistOf g o y).toReal ∈ Ioo 1 2 →
        q y = clippedQuadraticProfile c s (riemannianEDistOf g x y).toReal) ∧
      ∀ y, q y ≤ 1 - c * s ^ 2 + c * (riemannianEDistOf g x y).toReal ^ 2 := by
  have hball (r : ℝ) : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have h34 : riemannianClosedBallOf g o 3 ⊆ riemannianBallOf g o 4 := by
    intro y hy
    exact hy.trans_lt (by norm_num : ENNReal.ofReal (3 : ℝ) < ENNReal.ofReal 4)
  obtain ⟨η, hη, hηc, hηone, _, hηr⟩ := Analysis.exists_mfd_bump
    (I := I) (hg.closedEBall_isCompact o 3) (hball 4) h34
  have hηrange (y : M) : η y ∈ Icc 0 1 := hηr (mem_range_self y)
  have hηeq (y : M) (hy : (riemannianEDistOf g o y).toReal ≤ 3) : η y = 1 :=
    (hηone.filter_mono (nhds_le_nhdsSet
      ((ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o y)
        (by norm_num)).mpr hy))).eq_of_nhds
  obtain ⟨⟨Lq, hLq⟩, hQr, hQone, hQformula, hQle⟩ :=
    clipped_quadratic_profile_properties hc hc1 hs.le hs1
  let Q := fun y => clippedQuadraticProfile c s (riemannianEDistOf g x y).toReal
  have hQL (y z : M) : edist (Q y) (Q z) ≤ (Lq : ℝ≥0∞) * riemannianEDistOf g y z :=
    (hLq _ _).trans (mul_le_mul' (le_refl (Lq : ℝ≥0∞))
      (Geometry.Metric.riemannianDistance_toReal_lipschitz g x y z))
  have hQcs : HasCompactSupport (fun y => Q y - 1) := by
    apply (hg.closedEBall_isCompact x s).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hg.closedEBall_isCompact x s).isClosed
    intro y hy
    by_contra hnot
    have hr : s ≤ (riemannianEDistOf g x y).toReal :=
      ((ENNReal.ofReal_lt_iff_lt_toReal hs.le (riemannianEDistOf_ne_top g x y)).mp
        (lt_of_not_ge hnot)).le
    exact hy (sub_eq_zero.mpr (hQone _ hr))
  let q := fun y => η y + (Q y - 1)
  obtain ⟨Lη, _, hLη⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (hη.of_le (by simp)) hηc
  have hqL (y z : M) : edist (q y) (q z) ≤
      ((Lη + Lq : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g y z := by
    calc
      _ ≤ edist (η y) (η z) + edist (Q y - 1) (Q z - 1) := edist_add_add_le _ _ _ _
      _ = edist (η y) (η z) + edist (Q y) (Q z) := by rw [edist_sub_right]
      _ ≤ (Lη : ℝ≥0∞) * riemannianEDistOf g y z +
          (Lq : ℝ≥0∞) * riemannianEDistOf g y z := add_le_add (hLη y z) (hQL y z)
      _ = _ := by rw [ENNReal.coe_add, add_mul]
  have hqformula (y : M) (hy : (riemannianEDistOf g o y).toReal ≤ 3) : q y = Q y := by
    dsimp only [q]
    rw [hηeq y hy]
    ring
  refine ⟨q, Lη + Lq, hηc.add hQcs, hqL, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have hupper : q y ≤ 1 := by
      have h1 := (hηrange y).2
      have h2 := (hQr (riemannianEDistOf g x y).toReal).2
      dsimp only [q, Q]
      linarith
    refine ⟨?_, hupper⟩
    by_cases hy : s ≤ (riemannianEDistOf g x y).toReal
    · change 0 ≤ η y + (clippedQuadraticProfile c s _ - 1)
      rw [hQone _ hy, sub_self, add_zero]
      exact (hηrange y).1
    · have ht := riemannianEDistOf_toReal_triangle g o x y
        (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x y)
      have hro : (riemannianEDistOf g o y).toReal ≤ 3 := by linarith [hx.2]
      rw [hqformula y hro]
      exact (hQr _).1
  · intro y hy
    have hroy : (riemannianEDistOf g o y).toReal ≤ 1 :=
      (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o y) (by norm_num)).mp hy
    rw [hqformula y (hroy.trans (by norm_num))]
    apply hQone
    have ht := riemannianEDistOf_toReal_triangle g o y x
      (riemannianEDistOf_ne_top g o y) (riemannianEDistOf_ne_top g y x)
    rw [riemannianEDistOf_comm g y x] at ht
    linarith
  · rw [hqformula x (hx.2.le.trans (by norm_num))]
    dsimp only [Q]
    rw [riemannianEDistOf_self, ENNReal.toReal_zero, hQformula 0 ⟨le_rfl, hs.le⟩]
    ring
  · intro y hy
    exact hqformula y (hy.2.le.trans (by norm_num))
  · intro y
    have hh := hQle (riemannianEDistOf g x y).toReal ENNReal.toReal_nonneg
    have hη1 := (hηrange y).2
    dsimp only [q, Q]
    linarith
end DifferentialGeometry
