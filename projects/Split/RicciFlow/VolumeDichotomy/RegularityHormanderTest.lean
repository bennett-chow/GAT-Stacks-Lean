/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityHormanderFixedAdjoint

/-! # Lifting a genuine Euclidean test through the fixed positive q-density -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The genuine native compact test associated to a Euclidean test. Dividing
by the fixed q-density makes its weighted coordinate test exactly the input. -/
def regularityHormanderNativeTest
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) (ψ : ℝ × E → ℝ) (t : ℝ) (x : M) : ℝ :=
  (extChartAt 𝓘(ℝ, E) α).source.indicator
    (fun y => ψ (t,extChartAt 𝓘(ℝ, E) α y)/chartDensity q α y) x

omit [SigmaCompactSpace M] in
/-- Every smooth compact Euclidean test strictly inside the chart lifts to
an actual globally smooth compact native test. Its support is tied to the
inverse chart image of the original support, rather than an arbitrary witness. -/
theorem regularityHormanderNativeTest_data
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {ψ : ℝ × E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {J : Set ℝ}
    (hψs : tsupport ψ ⊆ J ×ˢ (extChartAt 𝓘(ℝ, E) α).target) :
    let φ := regularityHormanderNativeTest q α ψ
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ) ∧ HasCompactSupport (uncurry φ) ∧
      tsupport (uncurry φ) ⊆
        (fun p : ℝ × E => (p.1,(extChartAt 𝓘(ℝ, E) α).symm p.2)) '' tsupport ψ ∧
      ∀ t y, y ∈ (extChartAt 𝓘(ℝ, E) α).target →
        chartDensityOnE q α y*φ t ((extChartAt 𝓘(ℝ, E) α).symm y) = ψ (t,y) := by
  classical
  intro φ
  let e := extChartAt 𝓘(ℝ, E) α
  have heval (t : ℝ) (x : M) : φ t x = e.source.indicator
      (fun y => ψ (t,e y) / chartDensity q α y) x := rfl
  let K := (fun p : ℝ × E => (p.1,e.symm p.2)) '' tsupport ψ
  have hc : ContinuousOn (fun p : ℝ × E => (p.1,e.symm p.2)) (tsupport ψ) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt_symm α).comp continuousOn_snd
      (fun p hp => (hψs hp).2))
  have hK : IsCompact K := hψc.image_of_continuousOn hc
  have hKs : K ⊆ J ×ˢ e.source := by
    rintro p ⟨z,hz,rfl⟩
    exact ⟨(hψs hz).1,e.map_target (hψs hz).2⟩
  have hFK : tsupport (uncurry φ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    rintro ⟨t,x⟩ hx
    have hs : x ∈ e.source := by
      by_contra hn
      apply hx
      change φ t x = 0
      rw [heval]
      exact indicator_of_notMem hn _
    have hval : ψ (t,e x) ≠ 0 := by
      intro hz
      apply hx
      change φ t x = 0
      rw [heval,indicator_of_mem hs,hz,zero_div]
    exact ⟨(t,e x),subset_tsupport ψ hval,by exact Prod.ext rfl (e.left_inv hs)⟩
  have hS : IsOpen ((univ : Set ℝ) ×ˢ e.source) :=
    isOpen_univ.prod (by simpa only [e,extChartAt_source] using (chartAt E α).open_source)
  have hsnd : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (Prod.snd : ℝ × M → M) (univ ×ˢ e.source) := contMDiffOn_snd
  have hφS : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ) (univ ×ˢ e.source) := by
    have hC : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (p.1,e p.2)) (univ ×ˢ e.source) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := α)).comp
        hsnd (fun p hp => by
          change p.2 ∈ (chartAt E α).source
          simpa only [e,extChartAt_source] using hp.2))
    have hψM : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ ψ := by
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hψ.contMDiff
    have hd : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartDensity q α p.2) (univ ×ˢ e.source) :=
      (chartDensity_contMDiffOn q α).comp hsnd (fun p hp => by
        change p.2 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet
        simpa only [e,extChartAt_source,trivializationAt_baseSet_eq_chartAt_source] using hp.2)
    have hraw := (hψM.comp_contMDiffOn hC).div₀ hd (fun p hp =>
      (chartDensity_pos q α (by
        simpa only [e,extChartAt_source,trivializationAt_baseSet_eq_chartAt_source]
          using hp.2)).ne')
    apply hraw.congr
    intro p hp
    change φ p.1 p.2 = ψ (p.1,e p.2) / chartDensity q α p.2
    rw [heval,indicator_of_mem hp.2]
  refine ⟨?_,hK.of_isClosed_subset (isClosed_tsupport _) hFK,hFK,?_⟩
  · apply contMDiff_of_tsupport
    intro p hp
    exact hφS.contMDiffAt (hS.mem_nhds ⟨mem_univ _,(hKs (hFK hp)).2⟩)
  · intro t y hy
    have hx := e.map_target hy
    dsimp only [φ,regularityHormanderNativeTest,chartDensityOnE]
    rw [indicator_of_mem hx,e.right_inv hy]
    have hd : chartDensity q α (e.symm y) ≠ 0 :=
      (chartDensity_pos q α (by
        simpa only [e,extChartAt_source,trivializationAt_baseSet_eq_chartAt_source]
          using hx)).ne'
    field_simp [hd]
    ring

end RicciFlow.VolumeDichotomy
