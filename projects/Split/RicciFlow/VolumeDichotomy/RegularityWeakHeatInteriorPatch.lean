/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatInteriorStatement

/-! # Recovering literal smoothness on a good open chart cylinder -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On any open physical cylinder, separate continuity identifies the
distributional representative with the original function pointwise.
Only spatial points in O and times in J are needed. -/
theorem contMDiffOn_of_distributional_heat_patch
    [MeasurableSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] [SFinite ν]
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) ν)
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {J : Set ℝ} {O : Set M} (hJ : IsOpen J) (hO : IsOpen O) (hG : LocallySmoothOn G J)
    {u : ℝ → M → ℝ} (hs : ∀ t ∈ J, ContinuousOn (u t) O)
    (ht : ∀ x ∈ O, ContinuousOn (fun t => u t x) J)
    (hweak : DistributionalHeatEquationOn q G u J O) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (J ×ˢ O) := by
  rintro ⟨t,x⟩ ⟨htJ,hxO⟩
  let e := extChartAt 𝓘(ℝ, E) x
  obtain ⟨T,Ω,w,hT,htT,hTJ,hΩ,hxΩ,hΩe,hOmap,hw,he⟩ :=
    hinterior q G J O hJ hO hG u hweak t htJ x hxO
  let F := fun s y => u s (e.symm y)
  have hf := contDiffOn_of_ae_chart_heat_representative ν hT hΩ F
    (fun s hsT => (hs s (hTJ hsT)).comp ((continuousOn_extChartAt_symm x).mono hΩe) hOmap)
    (fun y hy => (ht (e.symm y) (hOmap hy)).mono hTJ) hw he
  let j := fun z : ℝ × M => (z.1,e z.2)
  have hj : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞ j (t,x) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E))
      (mem_chart_source E x)).comp (t,x) contMDiffAt_snd)
  have hf' : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ (uncurry F) (t,e x) :=
    (hf.contDiffAt ((hT.prod hΩ).mem_nhds (show (t,e x) ∈ T ×ˢ Ω from ⟨htT,hxΩ⟩))).contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (hf'.comp (t,x) hj).congr_of_eventuallyEq
  have hx : e.source ∈ 𝓝 x := by
    simpa only [e,extChartAt_source] using (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hx] with z hz
  change u z.1 z.2 = u z.1 (e.symm (e z.2))
  rw [e.left_inv hz]

/-- A tested weak equation on a local time-space cylinder gives exactly
the good-gap smoothness needed by the localized Kato argument there. -/
theorem SingleHeatCoordinateTest.smooth_on_distributional_patch
    [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
    [MeasurableSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] [SFinite ν]
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) ν)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} {μ : ℝ → Measure M}
    {ε r : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn μ ε r Y)
    {J : Set ℝ} {O : Set M} (hJ : IsOpen J) (hO : IsOpen O) (hsub : J ⊆ Ioo (-ε⁻¹) (-ε)) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹ * Y (t / q) x
    DistributionalHeatEquationOn (G 0) G u J O →
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (J ×ˢ O) := by
  intro q G u hweak
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hg := localSignScaledMetric_locallySmoothOn (a := -ε⁻¹) hn hq
    (show -ε < q from (neg_lt_zero.mpr hY.epsilon_pos).trans hq)
  have hG : LocallySmoothOn G J := LocallySmoothOn.mono
    (show LocallySmoothOn G (Icc (-ε⁻¹) (-ε)) from hg) (hsub.trans Ioo_subset_Icc_self)
  apply contMDiffOn_of_distributional_heat_patch ν hinterior (G 0) G hJ hO hG _ _ hweak
  · intro t ht
    have hp := hsub ht
    have htime : t / q ∈ Icc (-ε⁻¹*r ^ 2) (-ε*r ^ 2) := by
      rw [show t / q = t*r ^ 2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right hp.1.le (sq_nonneg _),
        mul_le_mul_of_nonneg_right hp.2.le (sq_nonneg _)⟩
    exact (continuous_const.mul (hY.spatial_smooth _ htime).continuous).continuousOn
  · intro x _ t ht
    have hd := ((hY.unit_tests.1 t (Ioo_subset_Icc_self (hsub ht))).2 x).1
    exact hd.continuousAt.continuousWithinAt

end RicciFlow.VolumeDichotomy
