/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatGapPairing

/-! # Compact conjugate Kato pairing frozen at the left gap endpoint

The frozen slice is only spatially smooth. All joint smoothness hypotheses
are confined to the open good gap, and compact support proves integrability.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Cost
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual residual cost frozen at `a` is spatially integrable from
compact support, without joint smoothness at `a` or any kernel mass premise. -/
theorem regularity_heat_gap_left_cost_integrable
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {a b t : ℝ} {v : ℝ → M → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v a)) (ht : t ∈ Ioo a b)
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, v s x = 0)
    (hzeroa : ∀ x ∉ K, v a x = 0)
    {k : M → ℝ} (hk : Continuous k) :
    Integrable (fun x => k x * (|deriv (fun s => v s x) t -
      laplacian (LeviCivita g) g (v t) x| + |laplacian (LeviCivita g) g (v a) x|)) μ := by
  have hvt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) := by
    apply contMDiffOn_univ.mp
    exact hv.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun x _ => ⟨ht, mem_univ x⟩)
  have hdt := (regularity_heat_gap_time_derivative_smooth hv ht).continuous
  have hlt := (contMDiff_laplacian_leviCivita g hvt).continuous
  have hla := (contMDiff_laplacian_leviCivita g ha).continuous
  apply (hk.mul ((hdt.sub hlt).abs.add hla.abs)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  by_contra hxK
  have hd0 : deriv (fun s => v s x) t = 0 := by
    have he : (fun s => v s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hzero s hs x hxK
    rw [he.deriv_eq]
    exact deriv_const t 0
  have hlt0 : laplacian (LeviCivita g) g (v t) x = 0 := by
    have he : v t =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hzero t ht y hy
    exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).1
  have hla0 : laplacian (LeviCivita g) g (v a) x = 0 := by
    have he : v a =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hzeroa y hy
    exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).1
  apply hx
  change k x * (|deriv (fun s => v s x) t - laplacian (LeviCivita g) g (v t) x| +
    |laplacian (LeviCivita g) g (v a) x|) = 0
  rw [hd0, hlt0, hla0]
  simp

end Cost

section Pairing
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal compact conjugate pairing has an actual derivative and the
Kato upper bound while freezing at the left endpoint `a`. Only spatial
smoothness and compact support of `v a` are required there. -/
theorem IsConjugateFundamentalDensity.compact_heat_gap_left_pairing_deriv_le
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hbh : b < h) (hflow : IsRicciFlowOn G (Icc a b))
    (v : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v a))
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, v s x = 0)
    (hzeroa : ∀ x ∉ K, v a x = 0)
    {t η : ℝ} (ht : t ∈ Ioo a b) (hη : 0 < η) :
    let ψ := regularityHeatGapTest η v a
    let F := fun s => ∫ x, ψ s x * k s x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s)
    DifferentiableAt ℝ F t ∧ deriv F t ≤
      ∫ x, k t x * (|deriv (fun s => v s x) t -
        laplacian (LeviCivita (G t)) (G t) (v t) x| +
        |laplacian (LeviCivita (G t)) (G t) (v a) x|)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) := by
  intro ψ F
  have hs (s : ℝ) (hs : s ∈ Ioo a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v s) := by
    apply contMDiffOn_univ.mp
    exact hv.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun x _ => ⟨hs, mem_univ x⟩)
  have hψ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo a b ×ˢ univ) :=
    ((Real.smoothAbs.contDiff η).contMDiff.comp_contMDiffOn
      (hv.sub (ha.comp contMDiff_snd).contMDiffOn)).sub contMDiffOn_const
  have hψzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, ψ s x = 0 := by
    intro s hs x hx
    simp [ψ, regularityHeatGapTest, hzero s hs x hx, hzeroa x hx]
  have hst : t ∈ Ioo l h := ⟨hla.trans ht.1, ht.2.trans hbh⟩
  have hk := H.continuous_slice hst
  have hkpos (x : M) : 0 ≤ k t x := (H.positive t hst x).le
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)
  have : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hcost := regularity_heat_gap_left_cost_integrable (G t) μ hv ha ht hK hzero hzeroa hk
  have hψcost := regularity_heat_gap_cost_integrable (G t) μ hψ ht ht hK hψzero hk
  have hψs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ t) := by
    apply contMDiffOn_univ.mp
    exact hψ.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun x _ => ⟨ht, mem_univ x⟩)
  have hrc : Continuous (fun x => k t x * (deriv (fun s => ψ s x) t -
      laplacian (LeviCivita (G t)) (G t) (ψ t) x)) :=
    hk.mul ((regularity_heat_gap_time_derivative_smooth hψ ht).continuous.sub
      (contMDiff_laplacian_leviCivita (G t) hψs).continuous)
  have hri := hψcost.mono' hrc.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkpos x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (hkpos x))
  have hd := H.compact_pairing_hasDerivAt hla hbh (ht.1.le.trans ht.2.le) hflow
    ψ hψ hK hψzero ht
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  apply integral_mono hri hcost
  intro x
  have htm : DifferentiableAt ℝ (fun s => v s x) t :=
    ((hv.comp ((contMDiff_id.prodMk contMDiff_const).contMDiffOn)
      (fun s hs => ⟨hs, mem_univ x⟩)).contDiffOn.contDiffAt
        (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  exact mul_le_mul_of_nonneg_left
    (regularityHeatGapTest_residual_le (G t) v hη (hs t ht) ha x htm) (hkpos x)

end Pairing
end RicciFlow.VolumeDichotomy
