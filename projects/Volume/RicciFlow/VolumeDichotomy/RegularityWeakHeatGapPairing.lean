/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatGapIntegrability
import RicciFlow.VolumeDichotomy.ConjugateCompactPairing

/-! # The actual compact conjugate pairing obeys the local Kato gap bound -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a good gap the literal smooth absolute-increment pairing has an
upper derivative bounded by the residual cost plus the frozen-slice Laplacian.
All slice integrability is derived from common compact support. No row-mass
or stochasticity input occurs, and the bound is independent of the smoothing η. -/
theorem IsConjugateFundamentalDensity.compact_heat_gap_pairing_deriv_le
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hbh : b < h) (hab : a ≤ b) (hflow : IsRicciFlowOn G (Icc a b))
    (v : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    {K : Set M} (hK : IsCompact K) (hzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, v s x = 0)
    {τ t η : ℝ} (hτ : τ ∈ Ioo a b) (ht : t ∈ Ioo a b) (hη : 0 < η) :
    let ψ := regularityHeatGapTest η v τ
    let F := fun s => ∫ x, ψ s x*k s x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s)
    DifferentiableAt ℝ F t ∧ deriv F t ≤
      ∫ x, k t x*(|deriv (fun s => v s x) t-laplacian (LeviCivita (G t)) (G t) (v t) x|+
        |laplacian (LeviCivita (G t)) (G t) (v τ) x|)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) := by
  intro ψ F
  have hs (s : ℝ) (hs : s ∈ Ioo a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v s) := by
    apply contMDiffOn_univ.mp
    exact hv.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun x _ => ⟨hs,mem_univ x⟩)
  have hψ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo a b ×ˢ univ) :=
    ((Real.smoothAbs.contDiff η).contMDiff.comp_contMDiffOn
      (hv.sub ((hs τ hτ).comp contMDiff_snd).contMDiffOn)).sub contMDiffOn_const
  have hψzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, ψ s x = 0 := by
    intro s hs x hx
    simp [ψ,regularityHeatGapTest,hzero s hs x hx,hzero τ hτ x hx]
  have hst : t ∈ Ioo l h := ⟨hla.trans ht.1,ht.2.trans hbh⟩
  have hk := H.continuous_slice hst
  have hkpos (x : M) : 0 ≤ k t x := (H.positive t hst x).le
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hcost := regularity_heat_gap_cost_integrable (G t) μ hv hτ ht hK hzero hk
  have hψcost := regularity_heat_gap_cost_integrable (G t) μ hψ hτ ht hK hψzero hk
  have hψs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ t) := by
    apply contMDiffOn_univ.mp
    exact hψ.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun x _ => ⟨ht,mem_univ x⟩)
  have hrc : Continuous (fun x => k t x*(deriv (fun s => ψ s x) t-
      laplacian (LeviCivita (G t)) (G t) (ψ t) x)) :=
    hk.mul ((regularity_heat_gap_time_derivative_smooth hψ ht).continuous.sub
      (contMDiff_laplacian_leviCivita (G t) hψs).continuous)
  have hri := hψcost.mono' hrc.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hkpos x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (hkpos x))
  have hd := H.compact_pairing_hasDerivAt hla hbh hab hflow ψ hψ hK hψzero ht
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  apply integral_mono hri hcost
  intro x
  have htm : DifferentiableAt ℝ (fun s => v s x) t :=
    ((hv.comp ((contMDiff_id.prodMk contMDiff_const).contMDiffOn)
      (fun s hs => ⟨hs,mem_univ x⟩)).contDiffOn.contDiffAt
        (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  exact mul_le_mul_of_nonneg_left
    (regularityHeatGapTest_residual_le (G t) v hη (hs t ht) (hs τ hτ) x htm) (hkpos x)

end RicciFlow.VolumeDichotomy
