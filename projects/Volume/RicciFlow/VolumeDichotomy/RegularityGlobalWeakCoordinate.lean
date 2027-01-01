/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityGlobalWeakSlice
import RicciFlow.VolumeDichotomy.RegularityWeakHeatArbitraryCoordinate

/-! # The full strict-band weak equation for the original coordinate

Interior regularity is first obtained from the local simultaneous tests.
The original unsaturated coordinate is then tested on the entire compact
support of each spacetime test, with the same fixed volume and kernel.
-/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal normalized original admissible coordinate satisfies the
unsaturated distributional heat equation on its whole strict test band.
Minimality and the same interior PDE theorem suffice; no global-in-time
smoothness or extra integrability of the original coordinate is assumed. -/
theorem SingleHeatCoordinateTest.distributional_heat_on_strict_band
    [MeasurableSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] [SFinite ν]
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) ν)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹ * Y (t / q) x
    DistributionalHeatEquationOn (G 0) G u (Ioo (-ε⁻¹) (-ε)) univ := by
  intro q G u
  let J := Ioo (-ε⁻¹) (-ε)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite _
  have hu := hY.interior_contMDiff_of_parabolic_regularity ν hinterior κ hmin p
  change ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (J ×ˢ univ) at hu
  refine ⟨SingleHeatCoordinateTest.locallyIntegrableOn_unit_coordinate κ hmin p hY,?_⟩
  intro φ hφ hc hs
  let F := fun t x => u t x * φ t x
  have hFs : tsupport (uncurry F) ⊆ tsupport (uncurry φ) :=
    tsupport_mul_subset_right (f := uncurry u) (g := uncurry φ)
  have hFc : HasCompactSupport (uncurry F) := hc.of_isClosed_subset (isClosed_tsupport _) hFs
  have hF : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry F) := by
    apply contMDiff_of_tsupport
    intro z hz
    have hzJ := hs (hFs hz)
    exact (hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hzJ)).mul hφ.contMDiffAt
  let D := fun z : ℝ × M => deriv (fun t => F t z.2) z.1
  have hD : Continuous D := (regularity_spacetime_test_time_derivative_contMDiff hF).continuous
  have hDc : HasCompactSupport D := HasCompactSupport.intro hFc fun z hz =>
    (regularity_heat_test_operators_zero_off_tsupport (G 0) (fun _ => G 0) F hz).2.1
  have hDi : Integrable D (volume.prod μ) := hD.integrable_of_hasCompactSupport hDc
  have hcoeff := (SingleHeatCoordinateTest.integrable_weak_test_coefficients κ hmin p hY hφ hc hs).1
  let A := fun z : ℝ × M => u z.1 z.2 * (deriv (fun t => φ t z.2) z.1 +
    regularityFixedVolumeAdjoint (G 0) (G z.1) (φ z.1) z.2)
  have hAi : Integrable A (volume.prod μ) := hcoeff
  have hslice (t : ℝ) : (∫ x, A (t,x) ∂μ) = ∫ x, D (t,x) ∂μ := by
    by_cases ht : t ∈ J
    · have htime : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
        rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
        exact ⟨mul_le_mul_of_nonneg_right ht.1.le (sq_nonneg _),
          mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg _)⟩
      exact regularity_integral_unsaturated_slice (G 0) (G t)
        (contMDiff_const.mul (hY.spatial_smooth _ htime))
        (fun x => ((hY.unit_tests.1 t (Ioo_subset_Icc_self ht)).2 x).1) hφ hc
    · have hzero (x : M) : A (t,x) = 0 ∧ D (t,x) = 0 := by
        have hz : (t,x) ∉ tsupport (uncurry φ) := fun h => ht (hs h).1
        have hφzero := regularity_heat_test_operators_zero_off_tsupport (G 0) G φ hz
        have hFzero := regularity_heat_test_operators_zero_off_tsupport
          (G 0) (fun _ => G 0) F (fun h => hz (hFs h))
        constructor
        · change u t x * (_ + _) = 0
          rw [hφzero.2.1,hφzero.2.2,zero_add,mul_zero]
        · exact hFzero.2.1
      simp only [(show (fun x => A (t,x)) = 0 from funext fun x => (hzero x).1),
        (show (fun x => D (t,x)) = 0 from funext fun x => (hzero x).2)]
  change (∫ z in J ×ˢ univ, A z ∂volume.prod μ) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    have hout : z ∉ tsupport (uncurry φ) := fun h => hz (hs h)
    have hh := regularity_heat_test_operators_zero_off_tsupport (G 0) G φ hout
    change u z.1 z.2 * (_ + _) = 0
    rw [hh.2.1,hh.2.2,zero_add,mul_zero])]
  rw [integral_prod A hAi]
  calc
    _ = ∫ t, ∫ x, D (t,x) ∂μ := integral_congr_ae (ae_of_all _ hslice)
    _ = ∫ z, D z ∂volume.prod μ := (integral_prod D hDi).symm
    _ = 0 := regularity_integral_compact_time_derivative (G 0) F hF hFc

end RicciFlow.VolumeDichotomy
