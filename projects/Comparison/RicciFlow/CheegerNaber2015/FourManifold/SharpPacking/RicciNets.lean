/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Cover
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension

/-! # Scale-uniform finite nets from the four-dimensional Bishop–Gromov estimate -/
noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

/-- Number of relative-mesh centers sufficient on all balls of radius at most two. -/
def annularNetCount (a : ℝ) : ℕ := max 1 ⌈(Real.exp 9 * (9 / a)^4)^2⌉₊

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_uniform_four_dimensional_mesh (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    (hRic : RicciBoundedBelow g (-3)) {s a : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1) (o : M) :
    ∃ T : Finset M, T.card ≤ annularNetCount a ∧
      ∀ x, (riemannianEDistOf g x o).toReal < 2 * s →
        ∃ t ∈ T, (riemannianEDistOf g x t).toReal ≤ a * s := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let := g.toPseudoMetricSpace
  have hR : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1^2))) := by
    simpa [hn] using hRic
  obtain ⟨T, _, hc, hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower g hg
    zero_le_one (by positivity : 0 ≤ 2*s) (mul_pos ha hs) hR o
  let D := hyperbolicRadialVolume 1 3 (2*s+a*s) / hyperbolicRadialVolume 1 3 (a*s/3)
  have hD : 0 ≤ D := div_nonneg (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
    (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
  have hratio : (2*s+a*s)/(a*s/3) ≤ 9/a := by
    apply (div_le_div_iff₀ (by positivity) ha).mpr
    nlinarith [mul_nonneg (mul_nonneg ha.le hs.le) (sub_nonneg.mpr ha₁)]
  have hd : D ≤ Real.exp 9 * (9/a)^4 := by
    have h := hyperbolicRadialVolume_ratio_le_power 3 zero_le_one
      (by positivity : 0 < a*s/3) (by linarith [mul_pos ha hs] : a*s/3 ≤ 2*s+a*s)
    apply h.trans
    apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hratio 4) (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right ha₁ hs.le]
  refine ⟨T, ?_, ?_⟩
  · have hc' : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal D ^ 2 := by simpa only [hn] using hcard
    rw [← ENNReal.ofReal_pow hD, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hc'
    apply le_trans _ (le_max_right _ _)
    exact_mod_cast (hc'.trans (pow_le_pow_left₀ hD hd 2)).trans (Nat.le_ceil _)
  · intro x hx
    have hx' : x ∈ riemannianClosedBallOf g o (2*s) := by
      change riemannianEDistOf g o x ≤ ENNReal.ofReal _
      rw [riemannianEDistOf_comm]
      exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _)
        (by positivity)).mpr hx.le
    obtain ⟨t, ht, hxt⟩ := hc _ hx'
    exact ⟨t, ht, ENNReal.toReal_le_of_le_ofReal (by positivity) hxt⟩

end DifferentialGeometry.FourManifold
