/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Transport.Neighborhoods

/-!
# Original entropy at transport-selected points

In the normalized source selection in Bamler I, Theorem 10.2, a point in a
small backward transport ball inherits almost zero original Nash entropy.
The scalar bound is produced from the actual slice at time zero. Comparison
uses the same kernel at common time `1 - δ²`, and reference time `1/2`.
Positive-scale monotonicity then retains every smaller original scale.

The explicit error depends only on dimension and the transport radius.
There is no supplied target-energy, scalar, or selected-point entropy bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual transport selection transfers the original entropy lower bound to
every smaller positive physical scale, with an explicit dimensional error. -/
theorem pointedNashEntropy_lower_on_transportBackwardBall
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric 0 1 K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric 0 1)
    (hcarrier : Icc (0 : ℝ) 1 ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) 1 ⊆ D.regular)
    (x : M) {δ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (q : SlabPoint M 0 1)
    (hq : q ∈ transportBackwardBall S.family.metric K hK
      (x, ⟨1, by norm_num, le_rfl⟩) δ)
    {σ : ℝ} (hσ : 0 < σ) (hσq : σ ≤ q.2.1 - 1 / 2) :
    pointedNashEntropy S.family.metric K 0 1 x -
        Real.sqrt (3 * (Module.finrank ℝ E : ℝ)) * δ -
        2 * (Module.finrank ℝ E : ℝ) * δ ^ 2 ≤
      pointedNashEntropy S.family.metric K (q.2.1 - σ) q.2.1 q.1 := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hnpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hd2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hden : 0 < 1 / 2 - δ ^ 2 := by linarith
  rcases hq with ⟨ha, hr, hrt, hqt, hd⟩
  change 0 ≤ 1 - δ ^ 2 at ha
  change 1 - δ ^ 2 ≤ 1 at hr
  change 1 - δ ^ 2 ≤ q.2.1 at hrt
  have ht : q.2.1 ≤ 1 := q.2.2.2
  have hhalf : 1 / 2 < q.2.1 := by linarith
  have hR (y : M) : -n ≤ metricScalarAt (S.family.metric (1 / 2)) y := by
    have hb := scalar_lower_bound_from_earlier_slice S hS
      (show (0 : ℝ) < 1 / 2 by norm_num)
      (fun t (ht : t ∈ Icc (0 : ℝ) (1 / 2)) => hcarrier ⟨ht.1, by linarith [ht.2]⟩)
      (fun t (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) => hregular ⟨ht.1, by linarith [ht.2]⟩) y
    rw [show -(Module.finrank ℝ E : ℝ) / (2 * ((1 / 2 : ℝ) - 0)) = -n by
      dsimp [n]; ring] at hb
    exact hb.le
  have hc := pointedNashEntropy_comparison S hS hK hg hregular hcarrier
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 - δ ^ 2 by linarith)
    hr hrt le_rfl ht hnpos (-n) hR x q.1
  change pointedNashEntropy S.family.metric K (1 / 2) 1 x -
      pointedNashEntropy S.family.metric K (1 / 2) q.2.1 q.1 ≤
    Real.sqrt (n / (2 * (1 - δ ^ 2 - 1 / 2)) - -n) *
      distanceAt S.family.metric K hK (x, ⟨1, by norm_num, le_rfl⟩) q ha hr hrt +
      n / 2 * Real.log ((q.2.1 - 1 / 2) / (1 - δ ^ 2 - 1 / 2)) at hc
  have hcroot : Real.sqrt (n / (2 * (1 - δ ^ 2 - 1 / 2)) - -n) ≤
      Real.sqrt (3 * n) := by
    apply Real.sqrt_le_sqrt
    have he : n / (2 * (1 - δ ^ 2 - 1 / 2)) ≤ 2 * n := by
      apply (div_le_iff₀ (by linarith : 0 < 2 * (1 - δ ^ 2 - 1 / 2))).mpr
      nlinarith [mul_nonneg hn (by linarith : 0 ≤ 1 / 4 - δ ^ 2)]
    linarith
  have hcspace :
      Real.sqrt (n / (2 * (1 - δ ^ 2 - 1 / 2)) - -n) *
        distanceAt S.family.metric K hK (x, ⟨1, by norm_num, le_rfl⟩) q ha hr hrt ≤
      Real.sqrt (3 * n) * δ :=
    (mul_le_mul_of_nonneg_left hd.le (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcroot hδ)
  have hratio : 0 < (q.2.1 - 1 / 2) / (1 - δ ^ 2 - 1 / 2) :=
    div_pos (by linarith) (by linarith)
  have hlog : Real.log ((q.2.1 - 1 / 2) / (1 - δ ^ 2 - 1 / 2)) ≤ 4 * δ ^ 2 := by
    apply (Real.log_le_sub_one_of_pos hratio).trans
    have hquot : (q.2.1 - 1 / 2) / (1 - δ ^ 2 - 1 / 2) ≤ 1 + 4 * δ ^ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - δ ^ 2 - 1 / 2)).mpr
      nlinarith [mul_nonneg (sq_nonneg δ) (by linarith : 0 ≤ 1 / 4 - δ ^ 2)]
    linarith
  have hclog := mul_le_mul_of_nonneg_left hlog (show 0 ≤ n / 2 by positivity)
  have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg le_rfl
    hregular hcarrier hnpos x
    (show (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 - 0) by norm_num)
    (show (1 : ℝ) ∈ Ioc (0 : ℝ) (1 - 0) by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  norm_num only [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmono
  have hmonoq := pointedNashEntropy_antitoneOn_scale S hS hK hg ht
    (fun t (ht' : t ∈ Ioo (0 : ℝ) q.2.1) => hregular ⟨ht'.1, ht'.2.trans_le ht⟩)
    (fun t (ht' : t ∈ Icc (0 : ℝ) q.2.1) => hcarrier ⟨ht'.1, ht'.2.trans ht⟩)
    hnpos q.1
    (show σ ∈ Ioc (0 : ℝ) (q.2.1 - 0) from ⟨hσ, by linarith⟩)
    (show q.2.1 - 1 / 2 ∈ Ioc (0 : ℝ) (q.2.1 - 0) from
      ⟨by linarith, by linarith⟩) hσq
  dsimp only at hmonoq
  rw [sub_sub_cancel] at hmonoq
  change pointedNashEntropy S.family.metric K 0 1 x -
    Real.sqrt (3 * n) * δ - 2 * n * δ ^ 2 ≤ _
  linarith

end RicciFlow.Bamler.Entropy
