/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ChengYauLogarithmic
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LogHarmonic
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension

/-! Local Cheng--Yau estimate for positive harmonic functions on actual balls. -/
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

/-- A local Cheng--Yau estimate for a function positive and harmonic only on
B_(4R), with the actual Ricci lower bound on that ball and a dimension-only constant. -/
theorem normGradSq_le_chengYau_of_positive_harmonic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (4 * R)))
    (hpos : ∀ x ∈ riemannianBallOf g o (4 * R), 0 < u x)
    (hharm : ∀ x ∈ riemannianBallOf g o (4 * R), laplacian (LeviCivita g) g u x = 0)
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
      ΔG g ⟨f, hf⟩ x = -normGradSqFun g f x := by
    have hxK : x ∈ riemannianClosedBallOf g o (3 * R) := by
      exact (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R) from hx).le
    have hxU := h34 hxK
    rw [← laplacian_levi_eq g hf x,
      laplacian_congr_of_eventuallyEq (LeviCivita g) g hf.contMDiffAt
        (hlog.contMDiffAt ((hopen (4 * R)).mem_nhds hxU)) (hfu x hxK), hEq x hxK]
    exact laplacian_log_eq_neg_normGradSq_of_harmonic g
      (hu.contMDiffAt ((hopen (4 * R)).mem_nhds hxU)) (hpos x hxU) (hharm x hxU)
  have hRic3 : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro x hx
    exact hRic x (h34 (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 * R) from
      (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R) from hx).le))
  have hb := normGradSq_le_chengYau_of_log_harmonic g hg o hR hq hf hfPDE hRic3 hy
  have hyK : y ∈ riemannianClosedBallOf g o (3 * R) :=
    hy.trans (ENNReal.ofReal_le_ofReal (by linarith))
  rw [hEq y hyK] at hb
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (u y))
  rwa [normGradSq_log_mul_sq g
    ((hu.contMDiffAt ((hopen (4 * R)).mem_nhds (h34 hyK))).mdifferentiableAt (by simp))
    (hpos y (h34 hyK))] at hh

end DifferentialGeometry
