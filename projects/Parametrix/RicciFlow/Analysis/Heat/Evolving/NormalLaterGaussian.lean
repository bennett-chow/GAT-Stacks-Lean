/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianRemainder
import RicciFlow.Geometry.Metric.Family.GaussianComparison
import RicciFlow.Geometry.Metric.Family.CompactUpperDistance

/-! # Later-time Gaussian bounds for the retained corrected kernel -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open HeatKernel
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- The existing corrected kernel and its retained order-`N` parametrix have
one Gaussian width in the actual later-time metric, uniform on the full closed
slab. The remainder has the original exponent `N + 1 - dim / 2`. -/
theorem NormalParametrixAtlas.correctedKernel_later_gaussian_bounds
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) :
    ∃ C > 0, ∃ D > 0, ∃ c > 0, ∀ s t : ℝ,
      a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |d.correctedKernel b q g (fun _ _ => 0) N a z s (t, y, x)| ≤
        C * riemannianGaussian (g t) c (t - s) x y ∧
      |d.correctedKernel b q g (fun _ _ => 0) N a z s (t, y, x) -
        normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        D * (t - s) ^ ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) x y).toReal ^ 2 / (c * (t - s))) := by
  have hloc : LocallySmoothOn g (Icc a z) := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds
      ⟨hJJ₀ (hKJ hp.1), mem_univ _⟩, fun z => (g z.1).inner z.2,
      hg, fun _ _ _ => rfl⟩
  obtain ⟨Cd, hCd, hdist⟩ := hloc.exists_slice_sq_distance_bound isCompact_Icc q
  obtain ⟨B, hB, c, hc, A, hA, hrem⟩ :=
    d.correctedKernel_gaussian_remainder b q g hJ₀ hJ hg hN hKJ hJJ₀ haz
  obtain ⟨CP, hCP, hseed⟩ := d.parametrix_spatial_gaussian_bound b g N hKJ
  let α : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let D : ℝ := B * (A * B * 2 ^ α) * Real.exp ((A * B * 2 ^ α) * (z - a) ^ (N + 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let w : ℝ := max 8 (2 * c * Cd)
  have hw : 0 < w := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hT : 0 ≤ z - a := sub_nonneg.mpr haz.le
  refine ⟨CP + (D + 1) * (z - a) ^ (N + 1) + 1, by positivity,
    D + 1, by positivity, w, hw, fun s t has hst htz x y => ?_⟩
  have hh : 0 < t - s := sub_pos.mpr hst
  have hτ : t - s ≤ z - a := by linarith
  have hG : 0 ≤ riemannianGaussian (g t) w (t - s) x y := by
    unfold riemannianGaussian
    positivity
  have hgq := riemannianGaussian_le_of_sq_distance_bound q (g t) hCd
    (by positivity : 0 < 2 * c) hh x y (hdist t ⟨has.trans hst.le, htz⟩ x y)
  have hgw := riemannianGaussian_mono_width (g t)
    (by positivity : 0 < 2 * c * Cd) (le_max_right 8 (2 * c * Cd)) hh x y
  have hR : |d.correctedKernel b q g (fun _ _ => 0) N a z s (t, y, x) -
      normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
      (D + 1) * (t - s) ^ (N + 1) * riemannianGaussian (g t) w (t - s) x y := by
    have hr := hrem s t has hst htz x y
    rw [Real.norm_eq_abs] at hr
    change _ ≤ D * (t - s) ^ (N + 1) * _ at hr
    calc
      _ ≤ D * (t - s) ^ (N + 1) * riemannianGaussian (g t) w (t - s) x y :=
        hr.trans (mul_le_mul_of_nonneg_left (hgq.trans hgw) (by positivity))
      _ ≤ _ := by gcongr; linarith
  have hP : |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
      CP * riemannianGaussian (g t) w (t - s) x y := by
    have hp := hseed s t has hst htz x y
    rw [riemannianEDistOf_comm (g t) y x] at hp
    have hp' : |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        CP * riemannianGaussian (g t) 8 (t - s) x y := by
      simpa only [riemannianGaussian, mul_assoc] using hp
    exact hp'.trans (mul_le_mul_of_nonneg_left
      (riemannianGaussian_mono_width (g t) (by norm_num) (le_max_left _ _) hh x y) hCP)
  constructor
  · have hpow := pow_le_pow_left₀ hh.le hτ (N + 1)
    have habs := abs_add_le
      (normalParametrix g d.coefficients d.domain d.radius N s (t, y, x))
      (d.correctedKernel b q g (fun _ _ => 0) N a z s (t, y, x) -
        normalParametrix g d.coefficients d.domain d.radius N s (t, y, x))
    rw [add_sub_cancel] at habs
    calc
      _ ≤ CP * riemannianGaussian (g t) w (t - s) x y +
          (D + 1) * (t - s) ^ (N + 1) * riemannianGaussian (g t) w (t - s) x y :=
        habs.trans (add_le_add hP hR)
      _ ≤ CP * riemannianGaussian (g t) w (t - s) x y +
          (D + 1) * (z - a) ^ (N + 1) * riemannianGaussian (g t) w (t - s) x y := by
        gcongr
      _ ≤ _ := by nlinarith
  · have hp : (t - s) ^ ((N : ℝ) + 1 - α) =
        (t - s) ^ (N + 1) * (t - s) ^ (-α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hh]
      congr 1
      push_cast
      ring
    simpa only [α, hp, riemannianGaussian, mul_assoc] using hR

end HeatParametrix
