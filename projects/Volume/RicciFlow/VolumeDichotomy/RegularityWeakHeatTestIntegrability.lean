/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatPhysicalIntegrability
import RicciFlow.VolumeDichotomy.RegularityWeakHeatAdjointTest

/-! # Ordinary integrability of the two pairings in the saturated distributional equation -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

/-- A continuous multiplier supported on a compact part of the local
integrability domain gives a globally integrable product. -/
theorem integrable_product_compact_test
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) {U K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    {u A : X → ℝ} (hu : LocallyIntegrableOn u U μ) (hA : ContinuousOn A K)
    (hz : ∀ z ∉ K, A z = 0) : Integrable (fun z => u z*A z) μ := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hA
  have hi := (hu.integrableOn_compact_subset hKU hK).mul_bdd
    (hA.aestronglyMeasurable hK.measurableSet) (ae_restrict_of_forall_mem hK.measurableSet hB)
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero hi (fun z h => by rw [hz z h,mul_zero])

private theorem integrable_nonneg_of_iterated_mass {T X : Type*}
    [MeasurableSpace T] [MeasurableSpace X] (τ : Measure T) (σ : Measure X) [SFinite σ]
    (F : T × X → ℝ) (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hf : (∫⁻ t, ∫⁻ x, ENNReal.ofReal (F (t, x)) ∂σ ∂τ) < ⊤) :
    Integrable F (τ.prod σ) :=
  ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (f := F) (μ := τ.prod σ) (ae_of_all _ hn)).mpr
      ((lintegral_prod (fun z => ENNReal.ofReal (F z))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable).trans_lt hf)⟩

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The gradient energy is locally integrable against the fixed *physical*
spacetime volume on the entire interior of the normalized test. -/
theorem SingleHeatCoordinateTest.locallyIntegrableOn_unit_gradient
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹*Y (t/q) x
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
    LocallyIntegrableOn (fun z : ℝ × M => normGradSqFun (G z.1) (u z.1) z.2)
      (Ioo (-ε⁻¹) (-ε) ×ˢ univ) (volume.prod μ) := by
  intro q G u μ z hz
  obtain ⟨c,hc1,hc2⟩ := exists_between hz.1.1
  obtain ⟨d,hd1,hd2⟩ := exists_between hz.1.2
  have hcd := hc2.trans hd1
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K,hK,hKnh⟩ := exists_compact_mem_nhds z.2
  refine ⟨Icc c d ×ˢ K,mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hc2 hd1) hKnh),?_⟩
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite _
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  have hsub : Icc c d ⊆ Icc (-ε⁻¹) (-ε) := Icc_subset_Icc hc1.le hd2.le
  let F := fun z : Icc c d × M => normGradSqFun (G z.1.val) (u z.1.val) z.2
  have hF : Measurable F := hY.measurable_unit_gradient_energy hcd.le hsub
  apply integrableOn_time_rectangle_of_subtype μ
  change Integrable F ((volume : Measure (Icc c d)).prod (μ.restrict K))
  apply integrable_nonneg_of_iterated_mass _ _ F hF
    (fun z => normGradSqFun_nonneg (G z.1.val) (u z.1.val) z.2)
  exact SingleHeatCoordinateTest.compact_gradient_energy_lt_top κ hmin p hY hcd hsub hK

/-- For the literal coordinate both the weak adjoint pairing and the
energy forcing paired with each compact spacetime test are integrable.
This uses neither joint smoothness of the coordinate nor its weak equation. -/
theorem SingleHeatCoordinateTest.integrable_weak_test_coefficients
    [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    {φ : ℝ → M → ℝ} (hφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ))
    (hc : HasCompactSupport (uncurry φ)) (hs : tsupport (uncurry φ) ⊆ Ioo (-ε⁻¹) (-ε) ×ˢ univ) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹*Y (t/q) x
    let μ := (volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0))
    Integrable (fun z : ℝ × M => u z.1 z.2*(deriv (fun t => φ t z.2) z.1 +
      regularityFixedVolumeAdjoint (G 0) (G z.1) (φ z.1) z.2)) μ ∧
      Integrable (fun z : ℝ × M => normGradSqFun (G z.1) (u z.1) z.2*φ z.1 z.2) μ := by
  intro q G u μ
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let J := Ioo (-ε⁻¹) (-ε)
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hg : LocallySmoothOn G J := by
    have h := localSignScaledMetric_locallySmoothOn (a := -ε⁻¹) hn hq
      (show -ε < q from (neg_lt_zero.mpr hY.epsilon_pos).trans hq)
    exact LocallySmoothOn.mono (show LocallySmoothOn G (Icc (-ε⁻¹) (-ε)) from h) Ioo_subset_Icc_self
  have hcoef := regularity_heat_test_operators_continuousOn (G 0) G isOpen_Ioo hg hφ
  have hzero (z : ℝ × M) (hz : z ∉ tsupport (uncurry φ)) :=
    regularity_heat_test_operators_zero_off_tsupport (G 0) G φ (t := z.1) (x := z.2) hz
  refine ⟨integrable_product_compact_test μ hc hs
    (SingleHeatCoordinateTest.locallyIntegrableOn_unit_coordinate κ hmin p hY)
    ((hcoef.1.add hcoef.2).mono hs) ?_,integrable_product_compact_test μ hc hs
      (SingleHeatCoordinateTest.locallyIntegrableOn_unit_gradient κ hmin p hY)
      hφ.continuous.continuousOn (fun z hz => (hzero z hz).1)⟩
  exact fun z hz => by rw [(hzero z hz).2.1,(hzero z hz).2.2,zero_add]

end RicciFlow.VolumeDichotomy
