/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateRows
import RicciFlow.Analysis.Heat.Evolving.LocalPairing
import RicciFlow.Geometry.RicciFlowConjugateHeat

/-! # Compact moving tests of a literal conjugate fundamental density -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A literal fundamental density is a classical conjugate solution on every
closed interior band. Positivity and terminal trace do not require stochasticity. -/
theorem IsConjugateFundamentalDensity.isConjugateHeatOn_interior
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hbh : b < h) (hflow : IsRicciFlowOn G (Icc a b)) :
    IsConjugateHeatOn G a b k := by
  have hclosed : Icc a b ⊆ Ioo l h := fun t ht =>
    ⟨hla.trans_le ht.1,ht.2.trans_lt hbh⟩
  have hinner : Ioo a b ⊆ Ioo l h := fun t ht => hclosed (Ioo_subset_Icc_self ht)
  apply (hflow.isConjugateHeatOn_iff Ioo_subset_Icc_self).mpr
  refine ⟨H.smooth.mono (prod_mono hinner subset_rfl),
    (H.smooth.mono (prod_mono hclosed subset_rfl)).continuousOn,?_,?_⟩
  · intro t ht
    apply contMDiffOn_univ.mp
    exact H.smooth.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨hclosed ht,mem_univ y⟩)
  · intro t ht y
    convert H.backward t (hinner ht) y using 1
    dsimp [sliceLaplacian]
    ring

/-- Moving compact-test pairing for a literal fundamental density on a smooth
Ricci-flow band. There is no minimality or stochasticity premise. -/
theorem IsConjugateFundamentalDensity.compact_pairing_hasDerivAt
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hbh : b < h) (hab : a ≤ b)
    (hflow : IsRicciFlowOn G (Icc a b))
    (ψ : ℝ → M → ℝ)
    (hψ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo a b ×ˢ univ))
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, ψ s x = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, ψ s x*k s x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s))
      (∫ x, k t x*(deriv (fun s => ψ s x) t-
        laplacian (LeviCivita (G t)) (G t) (ψ t) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) t := by
  have hG := (hflow.locallySmooth a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab).metricFamilySmoothOn hab
  have hψs : ∀ t ∈ Ioo a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ t) := by
    intro t ht
    apply contMDiffOn_univ.mp
    exact hψ.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨ht,mem_univ y⟩)
  have hd := hasDerivAt_integral_mul_of_isConjugateHeatOn hab hG hK
    (hψ.of_le (by simp)) hψs hzero (H.isConjugateHeatOn_interior hla hbh hflow) ht
  convert hd using 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp [DifferentialGeometry.Analysis.Parabolic.heatOperator]
    ring

end RicciFlow.VolumeDichotomy
