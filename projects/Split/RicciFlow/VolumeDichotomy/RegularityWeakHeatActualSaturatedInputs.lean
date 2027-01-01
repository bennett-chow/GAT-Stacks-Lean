/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTestIntegrability
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSaturatedFamilyBasic
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTestSamples

/-! # Actual continuity and integrability for all members of the common family -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All four integrability premises of the simultaneous weak tests follow
from the ordinary L² and gradient estimates in the original chosen kernel. -/
theorem SingleHeatCoordinateTest.saturated_family_integrability_on
    [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    {J : Set ℝ} {O : Set M} (hJ : IsOpen J) (hO : IsOpen O) (hs : J ⊆ Ioo (-ε⁻¹) (-ε)) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹ * Y (t / q) x
    RegularitySaturatedFamilyTestIntegrability (G 0) G u J O := by
  intro q G u
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hGS := localSignScaledMetric_locallySmoothOn (a := -ε⁻¹) hn hq
    (show -ε < q from (neg_lt_zero.mpr hY.epsilon_pos).trans hq)
  have hg : LocallySmoothOn G J := LocallySmoothOn.mono
    (show LocallySmoothOn G (Icc (-ε⁻¹) (-ε)) from hGS) (hs.trans Ioo_subset_Icc_self)
  have hdom := prod_mono hs (subset_univ O)
  have hpair (φ : RegularityWeakHeatSpacetimeTest (E := E) J O) :=
    SingleHeatCoordinateTest.integrable_weak_test_coefficients κ hmin p hY
      φ.property.1 φ.property.2.1 (φ.property.2.2.trans hdom)
  refine ⟨((SingleHeatCoordinateTest.locallyIntegrableOn_unit_coordinate κ hmin p hY).mono_set
    hdom).aestronglyMeasurable,?_,
    fun φ => (hpair φ).1.integrableOn,fun φ => (hpair φ).2.integrableOn⟩
  intro φ
  have h := regularity_heat_test_operators_continuousOn (G 0) G hJ hg φ.property.1
  exact ((h.1.add h.2).mono (prod_mono_right (subset_univ O))).aestronglyMeasurable
    (hJ.measurableSet.prod hO.measurableSet)

omit [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The actual bounded sample is the whole-manifold integral of the same
test. Its spatial support is contained in the projection of the full
compact spacetime support, at every time including the slab ends. -/
theorem regularity_saturated_sample_eq_full
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ) {J : Set ℝ} {O : Set M}
    (φ : RegularityWeakHeatSpacetimeTest (E := E) J O) (n : ℕ) (t : ℝ) :
    regularitySaturatedFamilySample q u O n φ.val t =
      ∫ x, regularityValueTruncation ((n : ℝ)+1) (u t x)*φ.val t x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M q := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : φ.val t x = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry φ.val)
    (x := (t,x)) (fun h => hx (φ.property.2.2 h).2)
  rw [hz,mul_zero]

/-- Every member of the actual common family has a continuous time
sample, including the two ends. The original coordinate need only be
separately continuous on the slab. -/
theorem SingleHeatCoordinateTest.continuousOn_actual_saturated_family
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} {ν : ℝ → Measure M}
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn ν ε r Y)
    (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε)) {O : Set M}
    (i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo c d) O) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹ * Y (t / q) x
    ContinuousOn (regularitySaturatedFamilySamples (G 0) u (Ioo c d) O i) (Icc c d) := by
  intro q G u
  let φ := i.2.val
  let K := Prod.snd '' tsupport (uncurry φ)
  have hK : IsCompact K := i.2.property.2.1.image continuous_snd
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hc := hY.continuousOn_saturated_test_pairing hband μ hK φ
    i.2.property.1.continuous.continuousOn
    (fun t _ x hx => image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (t,x))
      (fun h => hx ⟨(t,x),h,rfl⟩)) (by positivity : 0 < (i.1 : ℝ)+1)
  exact hc.congr (fun t _ => regularity_saturated_sample_eq_full (G 0) u i.2 i.1 t)

end RicciFlow.VolumeDichotomy
