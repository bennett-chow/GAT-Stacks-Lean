/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicGradient

/-! Local Harnack control from the actual Cheng--Yau estimate and minimizing paths. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A positive harmonic function has local logarithmic and Harnack control along
actual minimizing paths, under a Ricci bound on the stated buffered ball only. -/
theorem log_sub_and_harnack_le_of_positive_harmonic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {r R q : ℝ} (hr : 0 ≤ r) (hR : 3 * r < R) (hq : 0 ≤ q)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (4 * R)))
    (hpos : ∀ z ∈ riemannianBallOf g o (4 * R), 0 < u z)
    (hharm : ∀ z ∈ riemannianBallOf g o (4 * R), laplacian (LeviCivita g) g u z = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x y : M} (hx : x ∈ riemannianClosedBallOf g o r)
    (hy : y ∈ riemannianClosedBallOf g o r) :
    let L := Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * (R⁻¹ + q) *
      (riemannianEDistOf g x y).toReal
    |Real.log (u y) - Real.log (u x)| ≤ L ∧ u y ≤ u x * Real.exp L := by
  have hRpos : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hC := (chengYauEnergyConstant_pos (NeZero.pos (Module.finrank ℝ E))).le
  let K : ℝ≥0 := ⟨Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * (R⁻¹ + q),
    by positivity⟩
  have hsmall : riemannianBallOf g o R ⊆ riemannianBallOf g o (4 * R) :=
    riemannianBallOf_mono g o (by linarith)
  have hclosed : riemannianClosedBallOf g o r ⊆ riemannianBallOf g o (4 * R) := by
    intro z hz
    exact hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 4 * R by positivity)).mpr
      (by linarith))
  have hopen : IsOpen (riemannianBallOf g o (4 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hlog : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun z => Real.log (u z))
      (riemannianBallOf g o (4 * R)) := by
    intro z hz
    exact (Real.contDiffAt_log.mpr (hpos z hz).ne').comp_contMDiffWithinAt (hu z hz)
  have hgrad (z : M) (hz : z ∈ riemannianBallOf g o R) :
      Real.sqrt (g.inner z (gradFun g (fun w => Real.log (u w)) z)
        (gradFun g (fun w => Real.log (u w)) z)) ≤ K := by
    have hb := normGradSq_le_chengYau_of_positive_harmonic g hg o hRpos hq hu hpos hharm hRic
      (show z ∈ riemannianClosedBallOf g o R from
        (show riemannianEDistOf g o z < ENNReal.ofReal R from hz).le)
    have huAt := (hu.contMDiffAt (hopen.mem_nhds (hsmall hz))).mdifferentiableAt (by simp)
    have henergy : normGradSqFun g (fun w => Real.log (u w)) z ≤
        chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) := by
      apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (hpos z (hsmall hz)))).mp
      rwa [normGradSq_log_mul_sq g huAt (hpos z (hsmall hz))]
    apply Real.sqrt_le_iff.mpr
    refine ⟨K.coe_nonneg, ?_⟩
    change normGradSqFun g (fun w => Real.log (u w)) z ≤ (K : ℝ) ^ 2
    apply henergy.trans
    change _ ≤ (Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * (R⁻¹ + q)) ^ 2
    rw [mul_pow, Real.sq_sqrt hC]
    have hh : 0 ≤ 2 * chengYauEnergyConstant (Module.finrank ℝ E) * R⁻¹ * q := by positivity
    nlinarith
  have hb := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg o hr hR
    ((hlog.mono hsmall).of_le (by simp)) hgrad hx hy
  rw [← ofReal_norm, Real.norm_eq_abs] at hb
  have hf : riemannianEDistOf g x y * (K : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (riemannianEDistOf_ne_top g x y) ENNReal.coe_ne_top
  have hh := ENNReal.toReal_mono hf hb
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at hh
  change |Real.log (u y) - Real.log (u x)| ≤ (riemannianEDistOf g x y).toReal *
    (Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) * (R⁻¹ + q)) at hh
  rw [mul_comm] at hh
  refine ⟨hh, ?_⟩
  have hlogle := (le_abs_self (Real.log (u y) - Real.log (u x))).trans hh
  have hexp := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hlogle)
  rw [Real.exp_add, Real.exp_log (hpos y (hclosed hy)),
    Real.exp_log (hpos x (hclosed hx))] at hexp
  simpa only [mul_comm] using hexp

end DifferentialGeometry
