/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Cover
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Scaling
import RicciFlow.CheegerNaber2015.FourManifold.CurvatureEnergy.Measure

/-! # The good-scale reduction of the four-dimensional curvature integral -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Integral.Measure Tensor0SBundle VolumeScales

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reduction (8.80)–(8.83) to a local energy estimate on unit-scale pinched balls with
arbitrarily small two-sided Ricci bound. The geometric cover is constructed in the original
manifold. Its radii have a uniform positive lower bound. -/
theorem curvatureEnergy_le_of_good_blowup_balls (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4) (p : M)
    {v η K : ℝ} (hv : 0 < v) (hη : 0 < η)
    (hvol : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    (hRic : ∀ y : M, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ 3) (J : ℕ)
    (hlocal : ∀ (G : SmoothRiemannianMetric I M), RiemannianMetricComplete G →
      ∀ x : M, ∀ k : ℝ, 0 < k → k ≤ dyadicRadius J ^ 2 →
      (∀ y : M, Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ 3*k) →
      v/(3^4*Real.exp 9) ≤ (riemannianVolumeMeasure I M G).real (riemannianBallOf G x 1) →
      annularVolumeDrop G k x 1 < η →
      curvatureEnergy G (riemannianBallOf G x 1) ≤ ENNReal.ofReal K) :
    curvatureEnergy g (riemannianClosedBallOf g p 1) ≤
      (goodCoverCount v η J : ℝ≥0∞) * ENNReal.ofReal K := by
  classical
  obtain ⟨T,i,hT,hcent,hs,hcov⟩ := exists_good_scale_cover g hg hn hv hη
    (ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic) p hvol J
  let B (x : M) := riemannianBallOf g x (dyadicRadius (i x))
  have hsub : riemannianClosedBallOf g p 1 ⊆ ⋃ x ∈ T, B x := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hcov y hy
    exact mem_iUnion₂.mpr ⟨x,hx,hxy⟩
  have hE (x : M) (hx : x ∈ T) : curvatureEnergy g (B x) ≤ ENNReal.ofReal K := by
    let c := dyadicRadius (i x)
    have hc : 0 < c := dyadicRadius_pos _
    have hcJ : c ≤ dyadicRadius J := dyadicRadius_antitone (hs x hx).1
    have hc1 : c ≤ 1 := by
      calc c ≤ dyadicRadius 0 := dyadicRadius_antitone (Nat.zero_le _)
           _ = 1 := pow_zero _
    let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
    have hx2 : x ∈ riemannianBallOf g p 2 := (show riemannianEDistOf g p x ≤ ENNReal.ofReal 1
      from hcent hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    have hd := blowup_good_volume_data g hg hn p hv hvol hRic hx2 hc hc1 (hs x hx).2.2
    have hh := hlocal G (hg.scaleMetric _ _) x (c^2) (sq_pos_of_pos hc)
      (pow_le_pow_left₀ hc.le hcJ 2) hd.1 hd.2.1 hd.2.2
    have hscale := riemannianBallOf_scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g x c
    rw [Real.sqrt_sq (inv_pos.mpr hc).le,inv_mul_cancel₀ hc.ne'] at hscale
    rw [show riemannianBallOf G x 1 = B x from hscale,
      show curvatureEnergy G = curvatureEnergy g from
        curvatureEnergy_scaleMetric g hn c⁻¹ (inv_pos.mpr hc)] at hh
    exact hh
  calc
    _ ≤ curvatureEnergy g (⋃ x ∈ T, B x) := measure_mono hsub
    _ ≤ ∑ x ∈ T, curvatureEnergy g (B x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ T, ENNReal.ofReal K := Finset.sum_le_sum hE
    _ = (T.card : ℝ≥0∞) * ENNReal.ofReal K := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hT) le_rfl

end DifferentialGeometry.FourManifold
