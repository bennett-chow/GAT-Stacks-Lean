/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatActualGapCost
import RicciFlow.VolumeDichotomy.RegularityWeakHeatMovingTestGap
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSourceSlice

/-! # One integrable absolute-increment cost for each moving spacetime test -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For any test supported inside the open chart there is an integrable
bound for its absolute increments across all smooth gaps with retained
left endpoint. The uniform raw frozen-slice bounds were chosen before φ. -/
theorem SingleHeatCoordinateTest.exists_saturated_test_gap_cost
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε)) {O : Set M} (hO : IsOpen O)
    {S : Set ℝ} (hSJ : S ⊆ Icc c d) {L : ℝ}
    (φ : RegularityWeakHeatSpacetimeTest (E := E) (Ioo c d) O) {m : ℝ} (hm : 0 < m) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹*Y (t/q) x
    let F := fun t x => regularityValueTruncation m (u t x)*φ.val t x
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
    (∀ a ∈ S, ∀ t ∈ Icc c d, ∀ x ∈ O, normGradSqFun (G t) (u a) x ≤ L ∧
      |laplacian (LeviCivita (G t)) (G t) (u a) x| ≤ L) →
    ∃ w : ℝ → ℝ, IntegrableOn w (Icc c d) ∧ ∀ a ∈ S, ∀ b ∈ Icc c d, a < b →
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (Ioo a b ×ˢ O) →
      (∫ x, |F b x-F a x| ∂μ) ≤ ∫ t in a..b, w t := by
  intro q G u F μ hL
  obtain ⟨K,χ,hK,hKO,hz,hunit,hone⟩ :=
    exists_spatial_cutoff_for_spacetime_test (E := E) (φ := φ.val) hO φ.property.2.1 φ.property.2.2
  let P := Prod.snd '' tsupport (uncurry φ.val)
  have hP : IsCompact P := φ.property.2.1.image continuous_snd
  have h1 (x : M) (hx : x ∈ P) : χ x = 1 := by
    obtain ⟨⟨t,y⟩,hy,rfl⟩ := hx
    exact hone t y hy
  have h0 (t : ℝ) (x : M) (hx : x ∉ P) : φ.val t x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := uncurry φ.val) (x := (t,x)) (fun h => hx ⟨(t,x),h,rfl⟩)
  let v := fun t x => regularityValueTruncation m (u t x)
  let vχ := fun t x => v t x*χ x
  obtain ⟨w,hw,hgap⟩ := SingleHeatCoordinateTest.exists_localized_gap_cost κ hmin p hY hcd hband
    hK hO hKO χ hz hm hSJ (fun a ha t ht x hx => hL a ha t ht x (hKO hx))
  obtain ⟨P₀,hP₀⟩ := ((isCompact_Icc : IsCompact (Icc c d)).prod hP).exists_bound_of_continuousOn
    φ.property.1.continuous.continuousOn
  obtain ⟨H,hH⟩ := ((isCompact_Icc : IsCompact (Icc c d)).prod hP).exists_bound_of_continuousOn
    (regularity_spacetime_test_time_derivative_contMDiff φ.property.1).continuous.continuousOn
  let A := max 0 P₀
  let B := m*(Real.pi/2)
  let T := B*H*μ.real P
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hA : 0 ≤ A := le_max_left _ _
  have hs (t : ℝ) (ht : t ∈ Icc c d) : Continuous (v t) := by
    have htime : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
      rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg _)⟩
    exact (regularityValueTruncation_contDiff m).continuous.comp
      (continuous_const.mul (hY.spatial_smooth _ htime).continuous)
  refine ⟨fun t => A*w t+T,
    (hw.const_mul A).add (integrableOn_const isCompact_Icc.measure_lt_top.ne),?_⟩
  intro a ha b hb hab hu
  have haJ := hSJ ha
  have hJ := Icc_subset_Icc haJ.1 hb.2
  have hiχ : Integrable (fun x => |vχ b x-vχ a x|) μ :=
    (((hs b hb).mul χ.contMDiff.continuous).sub
      ((hs a haJ).mul χ.contMDiff.continuous)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun x hx => by simp [hz x hx]))
  have hcφ (t : ℝ) : Continuous (φ.val t) :=
    φ.property.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hdφ (x : M) (t : ℝ) : DifferentiableAt ℝ (fun s => φ.val s x) t :=
    ((φ.property.1.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) t
  have h1gap := integral_moving_test_gap_le μ hP (u := v) (v := vχ) (φ := φ.val)
    (hs a haJ) (hs b hb) (hcφ a) (hcφ b) (h0 a) (h0 b) hA (by dsimp [B]; positivity : 0 ≤ B)
    (fun _ _ => regularityValueTruncation_abs_le hm _) (fun x hx =>
      (hP₀ (b,x) ⟨hb,hx⟩).trans (le_max_right _ _))
    (fun x hx => compact_test_time_variation_of_derivative_bound hab.le (fun t _ => hdφ x t)
      (fun t ht => hH (t,x) ⟨hJ ht,hx⟩))
    (fun x hx => by simp only [vχ,h1 x hx,mul_one,and_self]) hiχ
  have hwi : IntervalIntegrable w volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (hw.mono_set hJ)
  rw [intervalIntegral.integral_add (hwi.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  apply h1gap.trans
  have hbase := mul_le_mul_of_nonneg_left (hgap a ha b hb hab hu) hA
  dsimp only [T]
  linarith only [hbase]

end RicciFlow.VolumeDichotomy
