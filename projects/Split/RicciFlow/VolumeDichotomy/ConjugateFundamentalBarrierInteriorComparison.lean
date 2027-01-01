/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierTrace
import RicciFlow.VolumeDichotomy.ConjugateCompactPairing

/-! # Compact subsolutions compare with every positive fundamental density -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Native compact pairing and the moving terminal trace give the subsolution
comparison even for competitors with unrestricted total mass. -/
theorem IsConjugateFundamentalDensity.compact_subsolution_pairing_comparison_of_interior_smooth
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hah : a < h) (hflow : IsRicciFlowOn G (Icc a h))
    (ψ : ℝ → M → ℝ)
    (hψc : ContinuousOn (Function.uncurry ψ) (Icc a h ×ˢ (univ : Set M)))
    (hψ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo a h ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ t ∈ Icc a h, ∀ x ∉ K, ψ t x = 0)
    (hsub : ∀ t ∈ Ioo a h, ∀ x,
      deriv (fun s => ψ s x) t - laplacian (LeviCivita (G t)) (G t) (ψ t) x ≤ 0) :
    ψ h p ≤ ∫ x, ψ a x*k a x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G a) := by
  let F := fun t => ∫ x, ψ t x*k t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)
  have hpair (t : ℝ) (ht : t ∈ Ioo a h) :
      HasDerivAt F (∫ x, k t x*(deriv (fun s => ψ s x) t-
        laplacian (LeviCivita (G t)) (G t) (ψ t) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) t := by
    let c := (a+t)/2
    let d := (t+h)/2
    have hac : a ≤ c := by dsimp [c]; linarith [ht.1]
    have hdh : d < h := by dsimp [d]; linarith [ht.2]
    have htcd : t ∈ Ioo c d := by dsimp [c,d]; constructor <;> linarith [ht.1,ht.2]
    have hcd : c ≤ d := htcd.1.le.trans htcd.2.le
    have hclosed : Icc c d ⊆ Icc a h :=
      Icc_subset_Icc hac hdh.le
    have hopen : Ioo c d ⊆ Icc a h := Ioo_subset_Icc_self.trans hclosed
    have hopenSmooth : Ioo c d ⊆ Ioo a h := fun s hs =>
      ⟨hac.trans_lt hs.1,hs.2.trans hdh⟩
    exact H.compact_pairing_hasDerivAt (hla.trans_le hac) hdh hcd (hflow.mono hclosed)
      ψ (hψ.mono (prod_mono hopenSmooth subset_rfl)) hK
      (fun s hs x hx => hzero s (hopen hs) x hx) htcd
  have hd (t : ℝ) (ht : t ∈ Ioo a h) : DifferentiableAt ℝ F t :=
    (hpair t ht).differentiableAt
  have hb (t : ℝ) (ht : t ∈ Ioo a h) : deriv F t ≤ 0 := by
    rw [(hpair t ht).deriv]
    apply integral_nonpos
    intro x
    exact mul_nonpos_of_nonneg_of_nonpos (H.positive t ⟨hla.trans ht.1,ht.2⟩ x).le
      (hsub t ht x)
  have htrace := H.moving_density_trace hla.le hah ψ hψc hK
    (fun t ht x hx => by
      by_contra hn
      exact hx (hzero t ht x hn))
  have hbound : ∀ᶠ s in 𝓝[<] h, F s ≤ F a := by
    filter_upwards [Ioo_mem_nhdsLT hah] with s hs
    have hmetric := (hflow.locallySmooth a ⟨le_rfl,hah.le⟩ s
      ⟨hs.1.le,hs.2.le⟩ hs.1.le).metricFamilySmoothOn hs.1.le
    have hsubtime : Icc a s ⊆ Icc a h := Icc_subset_Icc le_rfl hs.2.le
    have hkcont : ContinuousOn (Function.uncurry k) (Icc a s ×ˢ (univ : Set M)) :=
      H.smooth.continuousOn.mono (fun z hz =>
        ⟨⟨hla.trans_le hz.1.1,hz.1.2.trans_lt hs.2⟩,hz.2⟩)
    have hc : ContinuousOn F (Icc a s) := continuousOn_integral_mul_of_compact_support
      hs.1.le hmetric hK (hψc.mono (prod_mono hsubtime subset_rfl)) hkcont
      (fun t ht x hx => hzero t (hsubtime ht) x hx)
    have hdi : DifferentiableOn ℝ F (interior (Icc a s)) := by
      intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨ht.1,ht.2.trans hs.2⟩).differentiableWithinAt
    have hbi : ∀ t ∈ interior (Icc a s), deriv F t ≤ 0 := by
      intro t ht
      rw [interior_Icc] at ht
      exact hb t ⟨ht.1,ht.2.trans hs.2⟩
    have hmvt := (convex_Icc a s).image_sub_le_mul_sub_of_deriv_le hc hdi hbi
      a ⟨le_rfl,hs.1.le⟩ s ⟨hs.1.le,le_rfl⟩ hs.1.le
    exact sub_nonpos.mp (by simpa only [zero_mul] using hmvt)
  exact le_of_tendsto htrace hbound

end RicciFlow.VolumeDichotomy
