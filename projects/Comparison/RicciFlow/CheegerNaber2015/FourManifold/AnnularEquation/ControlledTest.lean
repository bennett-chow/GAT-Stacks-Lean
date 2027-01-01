import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonTest

/-! # Two-sided control of the weak radial Laplacian by the centered tent -/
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

/-- The weak Laplacian error on a signed H¹ test is bounded by the defect on the centered
tent, multiplied by the absolute pointwise test-to-tent bound. -/
theorem abs_radial_laplacian_test_le_tent_defect (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g o R
    let χ := quadraticBallCutoff g o R
    let c := 2 * (Module.finrank ℝ E : ℝ) + 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * R
    let D := tensorCovGradL2Compl g 0 0
    let J := tensorH1ScalarLpNoncompact g
    ∀ (z w : TensorH1Compl g 0 0), z ∈ scalarH10 g U → (J z : M → ℝ) =ᵐ[μ] χ →
      w ∈ scalarH10 g U → ∀ K : ℝ, (∀ᵐ x ∂μ, |J w x| ≤ K * χ x) →
      |c * (∫ x in U, J w x ∂μ) - ⟪D z, D w⟫_ℝ| ≤ K * (c * (∫ x, χ x ∂μ) - ‖D z‖ ^ 2) := by
  intro μ U χ c D J z w hz hrep hw K hheight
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
  have pair (a : TensorH1Compl g 0 0) : ⟪P, J a⟫_ℝ = ∫ x in U, J a x ∂μ := by
    simpa only [real_inner_comm, RCLike.inner_apply', conj_trivial, one_mul] using
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hU hfin (1 : ℝ) (J a)
  obtain ⟨_, hout, _, _⟩ := quadraticBallCutoff_properties g hg o hR
  have hmass : (∫ x in U, J z x ∂μ) = ∫ x, χ x ∂μ :=
    (integral_congr_ae (ae_restrict_of_ae hrep)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout)
  let L := c • (innerSL ℝ P).comp J - (innerSL ℝ (D z)).comp D
  have hL (u : TensorH1Compl g 0 0) : L u = c * ⟪P, J u⟫_ℝ - ⟪D z, D u⟫_ℝ := rfl
  have hpos (u : TensorH1Compl g 0 0) (hu : u ∈ scalarH10 g U) (h : ∀ᵐ x ∂μ, 0 ≤ J u x) :
      0 ≤ L u := sub_nonneg.mpr (quadraticBallCutoff_weak_energy_le g hg o hq hR hRic z hrep P hP
        u hu h)
  have hplus := hpos (K • z + w) ((scalarH10 g U).add_mem ((scalarH10 g U).smul_mem K hz) hw)
    (by
      rw [map_add, map_smul]
      filter_upwards [Lp.coeFn_add (K • J z) (J w), Lp.coeFn_smul K (J z), hrep, hheight]
        with x hx hsm he hh
      rw [hx]
      change 0 ≤ (K • J z) x + J w x
      rw [hsm]
      change 0 ≤ K * J z x + J w x
      rw [he]
      linarith [(abs_le.mp hh).1])
  have hsub := hpos (K • z - w) ((scalarH10 g U).sub_mem ((scalarH10 g U).smul_mem K hz) hw)
    (by
      rw [map_sub, map_smul]
      filter_upwards [Lp.coeFn_sub (K • J z) (J w), Lp.coeFn_smul K (J z), hrep, hheight]
        with x hx hsm he hh
      rw [hx]
      change 0 ≤ (K • J z) x - J w x
      rw [hsm]
      change 0 ≤ K * J z x - J w x
      rw [he]
      linarith [(abs_le.mp hh).2])
  rw [map_add, map_smul] at hplus
  rw [map_sub, map_smul] at hsub
  change 0 ≤ K * L z + L w at hplus
  change 0 ≤ K * L z - L w at hsub
  have hab : |L w| ≤ K * L z := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [hL, pair, hmass, real_inner_self_eq_norm_sq] using hab

end DifferentialGeometry
