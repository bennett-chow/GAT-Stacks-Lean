/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.WeakDefect

/-! Testing the Poisson correction against its actual zero-boundary radial comparison. -/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped ENNReal Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Integral.Measure Integral.L2
  Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weak Poisson correction has gradient energy bounded by the radial defect.
The solution agrees with negative χ on the boundary in the H¹₀ sense. The test uses
the one-sided height bound w≥−Kχ, where w is the correction itself. -/
theorem poisson_correction_energy_le_radial_defect (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g o R
    let χ := quadraticBallCutoff g o R
    let c := 2 * (Module.finrank ℝ E : ℝ) + 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * R
    let D := tensorCovGradL2Compl g 0 0
    let J := tensorH1ScalarLpNoncompact g
    ∀ (z w : TensorH1Compl g 0 0), z ∈ scalarH10 g U → (J z : M → ℝ) =ᵐ[μ] χ →
      w ∈ scalarH10 g U → ∀ K : ℝ, (∀ᵐ x ∂μ, -K * χ x ≤ J w x) →
      (⟪D (w - z), D w⟫_ℝ = -c * ∫ x in U, J w x ∂μ) →
      ‖D w‖ ^ 2 ≤ K * (c * (∫ x, χ x ∂μ) - ‖D z‖ ^ 2) := by
  intro μ U χ c D J z w hz hrep hw K hheight hsolve
  have hU : MeasurableSet U :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfin : μ U ≠ ⊤ := ((measure_mono (t := riemannianClosedBallOf g o R)
    (fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).le)).trans_lt
      (hg.closedEBall_isCompact o R).measure_lt_top).ne
  let P := indicatorConstLp 2 hU hfin (1 : ℝ)
  have hP : ∀ᵐ x ∂μ, x ∈ U → P x = 1 := by
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2) (c := (1 : ℝ))] with x hx hxU
    exact hx.trans (indicator_of_mem hxU _)
  have htest := quadraticBallCutoff_weak_energy_le g hg o hq hR hRic z hrep P hP
    (w + K • z) ((scalarH10 g U).add_mem hw ((scalarH10 g U).smul_mem K hz))
  have hpos : ∀ᵐ x ∂μ, 0 ≤ J (w + K • z) x := by
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (J w) (K • J z), Lp.coeFn_smul K (J z), hrep, hheight]
      with x hx hsm hre hh
    rw [hx]
    change 0 ≤ J w x + (K • J z) x
    rw [hsm]
    change 0 ≤ J w x + K * J z x
    rw [hre]
    linarith only [hh]
  have hh := htest hpos
  change ⟪D z, D (w + K • z)⟫_ℝ ≤ c * ⟪P, J (w + K • z)⟫_ℝ at hh
  rw [map_add, map_add, map_smul, map_smul, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
  have pair (a : TensorH1Compl g 0 0) : ⟪P, J a⟫_ℝ = ∫ x in U, J a x ∂μ := by
    simpa only [real_inner_comm, RCLike.inner_apply', conj_trivial, one_mul] using
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hU hfin (1 : ℝ) (J a)
  obtain ⟨_, hout, _, _⟩ := quadraticBallCutoff_properties g hg o hR
  have hmass : (∫ x in U, J z x ∂μ) = ∫ x, χ x ∂μ :=
    (integral_congr_ae (ae_restrict_of_ae hrep)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout)
  rw [pair, pair, hmass] at hh
  rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq] at hsolve
  nlinarith only [hh, hsolve]

end DifferentialGeometry
