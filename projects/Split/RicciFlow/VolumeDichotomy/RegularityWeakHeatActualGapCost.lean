/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityKernelGapCost
import RicciFlow.VolumeDichotomy.RegularityWeakHeatCoreLocalization
import RicciFlow.VolumeDichotomy.RegularityWeakHeatEnergyCost
import RicciFlow.VolumeDichotomy.RegularityWeakHeatFrozenCutoff
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassFlow

/-! # One integrable cost for the localized actual heat coordinate on every good gap -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Only the left endpoint belongs to the retained set. The cost is
chosen before either endpoint. Each good gap uses the same scaled Ricci
flow, the same fundamental density and the same fixed reference volume. -/
theorem SingleHeatCoordinateTest.exists_localized_gap_cost
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε)) {K O : Set M}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hz : ∀ x ∉ K, χ x = 0) {m : ℝ} (hm : 0 < m) {S : Set ℝ} (hSJ : S ⊆ Icc c d) {L : ℝ} :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹ * Y (t / q) x
    let v := fun t x => regularityValueTruncation m (u t x)*χ x
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
    (∀ a ∈ S, ∀ t ∈ Icc c d, ∀ x ∈ K, normGradSqFun (G t) (u a) x ≤ L ∧
       |laplacian (LeviCivita (G t)) (G t) (u a) x| ≤ L) →
    ∃ w : ℝ → ℝ, IntegrableOn w (Icc c d) ∧ ∀ a ∈ S, ∀ b ∈ Icc c d, a < b →
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (Ioo a b ×ˢ O) →
      (∫ x, |v b x-v a x| ∂μ) ≤ ∫ t in a..b, w t := by
  intro q G u v μ hL
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hd0 : d < 0 := (hband ⟨hcd.le,le_rfl⟩).2.trans_lt (neg_lt_zero.mpr hY.epsilon_pos)
  let l := c-1
  have hlc : l < c := by dsimp only [l]; linarith
  obtain ⟨k,H⟩ := hmin q l 0 hq (hlc.trans (hcd.trans hd0)) hq p
  have hg := localSignScaledMetric_locallySmoothOn (a := c) hn hq (hd0.trans hq)
  obtain ⟨densityLower,B,hDensityLower,hB,hdens⟩ := H.fundamental.exists_compact_volume_comparison
    hlc hd0 hg (G 0) hK
  obtain ⟨P,hP,hχ⟩ := exists_uniform_spatial_test_operator_bound hg hcd hK χ.contMDiff
  let A := P*(2/m)+1
  let D := (m*(Real.pi/2))*P+P + (P*(L+(2/m)*L)+(m*(Real.pi/2))*P+L+P)
  let e := fun t x => normGradSqFun (G t) (u t) x
  let w := fun t => (B/densityLower)*(A*(∫ x in K, e t x ∂μ)+D*μ.real K)
  have he : IntegrableOn (fun t => ∫ x in K, e t x ∂μ) (Icc c d) :=
    SingleHeatCoordinateTest.integrableOn_compact_gradient_cost κ hmin p hY hcd hband hK
  have hi : IntegrableOn w (Icc c d) := ((he.const_mul A).add
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)).const_mul (B/densityLower)
  have hus (t : ℝ) (ht : t ∈ Icc c d) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t) := by
    have htime : t / q ∈ Icc (-ε⁻¹*r ^ 2) (-ε*r ^ 2) := by
      rw [show t / q = t*r ^ 2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg _)⟩
    exact contMDiff_const.mul (hY.spatial_smooth _ htime)
  have hut (t : ℝ) (ht : t ∈ Icc c d) (x : M) :=
    ((hY.unit_tests.1 t (hband ht)).2 x).1
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  refine ⟨w,hi,?_⟩
  intro a ha b hb hab hgood
  have haJ := hSJ ha
  have hJ : Icc a b ⊆ Icc c d := Icc_subset_Icc haJ.1 hb.2
  have hvs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) :=
    ((regularityValueTruncation_spatial (hus t (hJ ht)) hm).1).mul χ.contMDiff
  have hflow := (localSignScaledMetric_isRicciFlowOn hn hq).mono
    (show Icc a b ⊆ Iio q from fun _ h => (hJ h).2.trans_lt (hd0.trans hq))
  apply H.fundamental.compact_heat_gap_increment_of_energy_cost (hlc.trans_le haJ.1)
    (hb.2.trans_lt hd0) hab.le hflow (G 0) hK v
    (regularity_localized_truncation_contMDiffOn hO hK.isClosed hKO χ hz hgood m) hvs
    (fun x _ t ht => (((regularityValueTruncation_contDiff m).continuous.continuousAt.comp
      (hut t (hJ ht) x).continuousAt).mul continuousAt_const).continuousWithinAt)
    (fun t _ x hx => by simp only [v,hz x hx,mul_zero])
    (V := (m*(Real.pi/2))*P)
    (fun t ht x hx => by
      change |regularityValueTruncation m (u t x)*χ x| ≤ _
      rw [abs_mul]
      exact mul_le_mul (regularityValueTruncation_abs_le hm _) (hχ t (hJ ht) x hx).1
        (abs_nonneg _) (by positivity))
    hDensityLower hB (fun t ht => hdens t (hJ ht)) e
    (fun t ht => by
      have hc := normGradSqFun_continuous (G t) (hus t (hJ (Ioo_subset_Icc_self ht)))
      exact hc.continuousOn.integrableOn_compact hK) (he.mono_set hJ)
  intro t ht x hx
  have htJ := hJ (Ioo_subset_Icc_self ht)
  have hc := hχ t htJ x hx
  have hr := regularity_cutoff_truncation_heat_bound (G t) (hus t htJ) (hut t htJ) χ.contMDiff hm x
  have hfr := regularity_cutoff_truncation_frozen_laplacian_bound (G t) (hus a haJ) χ.contMDiff
    hm x (hL a ha t htJ x hx).2 (hL a ha t htJ x hx).1 hc.1 hc.2.1 hc.2.2
  have hg0 := normGradSqFun_nonneg (G t) (u t) x
  have hcoef := mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ 2/m)
  have henergy := mul_le_mul_of_nonneg_right (add_le_add_right hcoef 1) hg0
  have hlt := mul_le_mul_of_nonneg_left hc.2.1 (by positivity : 0 ≤ m*(Real.pi/2))
  change _ + _ ≤ A*e t x+D
  dsimp only [A,e,D,v]
  linarith only [hr,hfr,henergy,hlt,hc.2.2]

end RicciFlow.VolumeDichotomy
