/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.Selection
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder
import RicciFlow.Bamler.Transport.OrdinaryComparison
import RicciFlow.Geometry.Curvature.Bounds.RicciTensorNorm

/-!
# Ordinary cylinders from actual curvature-radius point selection

The selected transport cylinder supplies actual Ricci control for the
ordinary-to-transport comparison. The earlier reference is admitted by
the actual outer point-selection membership and radius ordering.
The kernel, solution and original two-sided curvature radius are retained.

This is the geometric comparison step at lines 2268–2271 of Bamler I,
arXiv:2008.07093v3, using Claim 10.5 and Corollary 9.6(a).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The actual selector output controls an ordinary terminal cylinder once
the dimensionless comparison threshold fits inside its transport radius.
Positive selected scale and the earlier time face are produced internally.
No Ricci bound, source-curvature estimate or ordinary inclusion is assumed. -/
theorem curvatureRadius_lower_on_ordinary_of_point_selection
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric 0 1 K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric 0 1)
    (hcarrier : Icc (0 : ℝ) 1 ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) 1 ⊆ D.regular)
    (x : M) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : curvatureRadius S x 1 ≠ ⊤)
    (hsmall : 2 * A * (curvatureRadius S x 1).toReal ≤ 1 / 2)
    (q : SlabPoint M 0 1)
    (hq : q ∈ transportBackwardBall S.family.metric K hK
      (x, ⟨1, by norm_num, le_rfl⟩) (2 * A * (curvatureRadius S x 1).toReal))
    (hqpos : 0 < curvatureRadius S q.1 q.2.1)
    (hqle : curvatureRadius S q.1 q.2.1 ≤ curvatureRadius S x 1)
    (hselected : ∀ z ∈ transportBackwardBall S.family.metric K hK q
        (A * (curvatureRadius S q.1 q.2.1).toReal),
      ENNReal.ofReal ((curvatureRadius S q.1 q.2.1).toReal / 10) ≤
        curvatureRadius S z.1 z.2.1)
    (hthreshold : ordinaryComparisonForwardThreshold (Module.finrank ℝ E) B B
      (400 * (Module.finrank ℝ E : ℝ) ^ 2) (B ^ 2) 0 ≤ A) :
    let r := (curvatureRadius S q.1 q.2.1).toReal
    0 < r ∧ 0 ≤ q.2.1 - (B * r) ^ 2 ∧
      ∀ t ∈ Icc (q.2.1 - (B * r) ^ 2) q.2.1,
        ∀ y ∈ riemannianBallOf (S.family.metric q.2.1) q.1 (B * r),
          ENNReal.ofReal (r / 10) ≤ curvatureRadius S y t := by
  let r := (curvatureRadius S q.1 q.2.1).toReal
  let rstar := (curvatureRadius S x 1).toReal
  let δ := 2 * A * rstar
  have hqfinite : curvatureRadius S q.1 q.2.1 ≠ ⊤ :=
    ne_top_of_le_ne_top hf hqle
  have hr : 0 < r := ENNReal.toReal_pos hqpos.ne' hqfinite
  have hrle : r ≤ rstar := ENNReal.toReal_mono hf hqle
  have hδnonneg : 0 ≤ δ := by dsimp [δ, rstar]; positivity
  have hδsmall : δ ≤ 1 / 2 := hsmall
  have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hqtime : 1 - δ ^ 2 ≤ q.2.1 := by
    rcases hq with ⟨_, _, ht, _, _⟩
    exact ht
  have hArnonneg : 0 ≤ A * r := (mul_pos hA hr).le
  have hAr : A * r ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left hrle hA.le
    dsimp only [δ] at hδsmall
    nlinarith
  have hArsq : (A * r) ^ 2 ≤ 1 / 16 := by nlinarith
  have hstart : 0 ≤ q.2.1 - (A * r) ^ 2 := by linarith
  have hBA : B < A := by
    have h := (le_max_left (B + 1)
      (2 * ordinaryTransportCoefficient (Module.finrank ℝ E) B B
        (400 * (Module.finrank ℝ E : ℝ) ^ 2) (B ^ 2 + 0) + 1)).trans hthreshold
    linarith
  have hBr : B * r ≤ A * r := mul_le_mul_of_nonneg_right hBA.le hr.le
  have hBrsq : (B * r) ^ 2 ≤ (A * r) ^ 2 :=
    (sq_le_sq₀ (mul_pos hB hr).le hArnonneg).mpr hBr
  have hstartB : 0 ≤ q.2.1 - (B * r) ^ 2 := by linarith
  have hstartB' : 0 ≤ q.2.1 - B ^ 2 * r ^ 2 := by
    simpa only [mul_pow] using hstartB
  have hSR (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric t) y v v ≤
        deriv (fun u => (S.family.metric u).inner y v v) t := by
    have h := metricDerivAt S hS ⟨t, hregular ht⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric t) y (vec2 v v)) t at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have hsubset : transportNeighborhood S.family.metric K hK q (A * r) (B ^ 2 * r ^ 2) 0 ⊆
      transportBackwardBall S.family.metric K hK q (A * r) := by
    apply transportNeighborhood_mono S.family.metric K hK hg hSR q le_rfl
      (by simpa only [mul_pow] using hBrsq) le_rfl hstart
  have hRic : ∀ z ∈ transportNeighborhood S.family.metric K hK q
      (A * r) (B ^ 2 * r ^ 2) (0 * r ^ 2),
      Real.sqrt (normSq0S (S.base.metric z.2.1) z.1 2 (S.ricciAt z.2.1 z.1)) ≤
        (400 * (Module.finrank ℝ E : ℝ) ^ 2) / r ^ 2 := by
    intro z hz
    have hz' : z ∈ transportBackwardBall S.family.metric K hK q (A * r) :=
      hsubset (by simpa only [zero_mul] using hz)
    have hrad := hselected z hz'
    have hlt : ENNReal.ofReal (r / 20) < curvatureRadius S z.1 z.2.1 :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r / 10)).mpr
        (by linarith only [hr])).trans_le hrad
    have hRm := curvDerivNorm_zero_le_of_lt_curvatureRadius S (hcarrier z.2.2)
      (by positivity : 0 < r / 20) hlt
    have hRm' : curvDerivNorm 0 (S.base.metric z.2.1) z.1 ≤ 400 / r ^ 2 := by
      simpa only [inv_div, div_pow, show (20 : ℝ) ^ 2 = 400 by norm_num] using hRm
    calc
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * curvDerivNorm 0 (S.base.metric z.2.1) z.1 :=
        sqrt_normSq_metricRicci_le_curvDerivNorm _ _
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (400 / r ^ 2) :=
        mul_le_mul_of_nonneg_left hRm' (sq_nonneg _)
      _ = _ := by ring
  have hinclusion := ordinaryNeighborhood_subset_transportNeighborhood S hS
    hr hB le_rfl (by positivity : 0 ≤ 400 * (Module.finrank ℝ E : ℝ) ^ 2)
    (sq_nonneg B) (le_refl (0 : ℝ)) hthreshold hcarrier hregular hg K hK
    q hstartB' (Or.inr hRic)
  refine ⟨hr, hstartB, ?_⟩
  intro t ht y hy
  let z : SlabPoint M 0 1 := (y, ⟨t, hstartB.trans ht.1, ht.2.trans q.2.2.2⟩)
  have hz : z ∈ ordinaryNeighborhood S.base.metric q (B * r) (B ^ 2 * r ^ 2) (0 * r ^ 2) := by
    refine ⟨?_, ?_, ENNReal.toReal_lt_of_lt_ofReal hy⟩
    · simpa only [mul_pow] using ht.1
    · simpa only [zero_mul, add_zero] using ht.2
  have hz' : z ∈ transportBackwardBall S.family.metric K hK q (A * r) :=
    hsubset (by simpa only [zero_mul, SolutionOn.family] using! hinclusion hz)
  exact hselected z hz'

end RicciFlow.Bamler.Regularity
