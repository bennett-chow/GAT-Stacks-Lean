/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PoissonLogarithmic
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LogPoisson
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LogHarmonic
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension

/-! Local Cheng--Yau estimates for positive and bounded Poisson functions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- A local Cheng--Yau estimate for a function positive with constant nonpositive Laplacian only on
B_(4R), with the actual Ricci lower bound on that ball and a dimension-only constant. -/
theorem normGradSq_le_chengYau_of_positive_poisson
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q δ : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (4 * R)))
    (hpos : ∀ x ∈ riemannianBallOf g o (4 * R), 0 < u x)
    (hharm : ∀ x ∈ riemannianBallOf g o (4 * R), laplacian (LeviCivita g) g u x = -δ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {y : M} (hy : y ∈ riemannianClosedBallOf g o R) :
    normGradSqFun g u y ≤ chengYauEnergyConstant (Module.finrank ℝ E) *
      (R⁻¹ ^ 2 + q ^ 2) * u y ^ 2 := by
  have hopen (r : ℝ) : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hclosed (r : ℝ) : IsClosed (riemannianClosedBallOf g o r) :=
    isClosed_le (continuous_riemannianEDist g o) continuous_const
  have h34 : riemannianClosedBallOf g o (3 * R) ⊆ riemannianBallOf g o (4 * R) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 4 * R by positivity)).mpr
      (by linarith))
  have hlog : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (u x))
      (riemannianBallOf g o (4 * R)) := by
    intro x hx
    exact (Real.contDiffAt_log.mpr (hpos x hx).ne').comp_contMDiffWithinAt (hu x hx)
  obtain ⟨f, hf, hfu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (hclosed (3 * R)) (hopen (4 * R)) h34 hlog
  have hEq (x : M) (hx : x ∈ riemannianClosedBallOf g o (3 * R)) :
      normGradSqFun g f x = normGradSqFun g (fun z => Real.log (u z)) x := by
    have hh : gradFun g f x = gradFun g (fun z => Real.log (u z)) x := by
      simp only [gradFun_def]
      rw [(hfu x hx).mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hh]
  have hfPDE (x : M) (hx : x ∈ riemannianBallOf g o (3 * R)) :
      ΔG g ⟨f, hf⟩ x = -normGradSqFun g f x - δ / u x := by
    have hxK : x ∈ riemannianClosedBallOf g o (3 * R) := by
      exact (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R) from hx).le
    have hxU := h34 hxK
    rw [← laplacian_levi_eq g hf x,
      laplacian_congr_of_eventuallyEq (LeviCivita g) g hf.contMDiffAt
        (hlog.contMDiffAt ((hopen (4 * R)).mem_nhds hxU)) (hfu x hxK), hEq x hxK]
    rw [laplacian_log_eq_laplacian_div_sub_normGradSq g
      (hu.contMDiffAt ((hopen (4 * R)).mem_nhds hxU)) (hpos x hxU), hharm x hxU]
    ring
  have hRic3 : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro x hx
    exact hRic x (h34 (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 * R) from
      (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R) from hx).le))
  have hbSmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => δ / u x)
      (riemannianBallOf g o (3 * R)) := by
    intro x hx
    have hxU := h34 (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 * R) from
      (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R) from hx).le)
    exact (contMDiffAt_const.div₀
      (hu.contMDiffAt ((hopen (4 * R)).mem_nhds hxU)) (hpos x hxU).ne').contMDiffWithinAt
  have hbNonneg : ∀ x ∈ riemannianBallOf g o (3 * R), 0 ≤ δ / u x := by
    intro x hx
    exact div_nonneg hδ (hpos x (h34
      (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 * R) from
        (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R) from hx).le))).le
  have hbGrad : ∀ x ∈ riemannianBallOf g o (3 * R),
      gradFun g (fun z => δ / u z) x = -(δ / u x) • gradFun g f x := by
    intro x hx
    have hxK : x ∈ riemannianClosedBallOf g o (3 * R) :=
      (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R) from hx).le
    have hgg : gradFun g f x = gradFun g (fun z => Real.log (u z)) x := by
      simp only [gradFun_def]
      rw [(hfu x hxK).mfderiv_eq]
      rfl
    rw [hgg]
    exact gradFun_const_div_eq_neg_mul_log g
      ((hu.contMDiffAt ((hopen (4 * R)).mem_nhds (h34 hxK))).mdifferentiableAt (by simp))
      (hpos x (h34 hxK)) δ
  have hb := normGradSq_le_chengYau_of_log_poisson g hg o hR hq hf
    hbSmooth hbNonneg hbGrad hfPDE hRic3 hy
  have hyK : y ∈ riemannianClosedBallOf g o (3 * R) :=
    hy.trans (ENNReal.ofReal_le_ofReal (by linarith))
  rw [hEq y hyK] at hb
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (u y))
  rwa [normGradSq_log_mul_sq g
    ((hu.contMDiffAt ((hopen (4 * R)).mem_nhds (h34 hyK))).mdifferentiableAt (by simp))
    (hpos y (h34 hyK))] at hh

/-- The interior gradient of a normalized bounded constant-Poisson solution
has a dimension-only estimate. No harmonicity or gradient estimate is assumed. -/
theorem normGradSq_le_chengYau_of_bounded_poisson
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q δ : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    {k : M → ℝ} (hk : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k (riemannianBallOf g o (4 * R)))
    (hbound : ∀ x ∈ riemannianBallOf g o (4 * R), k x ∈ Icc (0 : ℝ) 1)
    (hPoisson : ∀ x ∈ riemannianBallOf g o (4 * R),
      laplacian (LeviCivita g) g k x = δ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {y : M} (hy : y ∈ riemannianClosedBallOf g o R) :
    normGradSqFun g k y ≤ 4 * chengYauEnergyConstant (Module.finrank ℝ E) *
      (R⁻¹ ^ 2 + q ^ 2) := by
  have hU : IsOpen (riemannianBallOf g o (4 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => 2 - k x)
      (riemannianBallOf g o (4 * R)) := contMDiffOn_const.sub hk
  have hu0 : ∀ x ∈ riemannianBallOf g o (4 * R), 0 < 2 - k x := by
    intro x hx
    have := (hbound x hx).2
    linarith
  have huPDE : ∀ x ∈ riemannianBallOf g o (4 * R),
      laplacian (LeviCivita g) g (fun z => 2 - k z) x = -δ := by
    intro x hx
    have hks := hk.contMDiffAt (hU.mem_nhds hx)
    have hknear : ∀ᶠ z in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) k z := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact (hk.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    rw [laplacian_sub_at (LeviCivita g) g
      (Eventually.of_forall fun _ => mdifferentiableAt_const) hknear
      ((gradientFun_contMDiffAt g contMDiffAt_const).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g hks).mdifferentiableAt (by simp)),
      laplacian_const, hPoisson x hx, zero_sub]
  have h := normGradSq_le_chengYau_of_positive_poisson g hg o hR hq hδ
    hu hu0 huPDE hRic hy
  have hyU : y ∈ riemannianBallOf g o (4 * R) :=
    hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 4 * R by positivity)).mpr
      (by linarith))
  have hnorm : normGradSqFun g (fun x => 2 - k x) y = normGradSqFun g k y := by
    simp only [normGradSqFun_def, ← gradient_eq_gradFun]
    rw [gradientFun_sub g mdifferentiableAt_const
      ((hk.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)),
      gradientFun_const, zero_sub]
    simp only [map_neg, neg_apply, neg_neg]
  rw [hnorm] at h
  have hs : (2 - k y) ^ 2 ≤ 4 := by
    obtain ⟨h0, h1⟩ := hbound y hyU
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hc : 0 ≤ chengYauEnergyConstant (Module.finrank ℝ E) :=
    (chengYauEnergyConstant_pos (NeZero.pos _)).le
  apply h.trans
  have hh := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) by positivity)
  nlinarith only [hh]

end DifferentialGeometry
