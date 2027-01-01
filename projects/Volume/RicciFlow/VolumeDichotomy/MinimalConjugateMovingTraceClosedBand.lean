/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateMovingTrace

/-! # Closed-band moving terminal trace for the actual fundamental density -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The terminal Dirac trace remains valid for a jointly continuous test on
a closed terminal band with one compact spatial support. The represented
rows are only required to have mass at most one on the open slab. -/
theorem IsConjugateFundamentalDensity.moving_trace
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l h p k)
    (hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
      (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1) {a : ℝ} (hla : l ≤ a) (hah : a < h)
    (ψ : ℝ → M → ℝ)
    (hψ : ContinuousOn (Function.uncurry ψ) (Icc a h ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t ∈ Icc a h, Function.support (ψ t) ⊆ K) :
    Tendsto (fun t => ∫ x, ψ t x ∂ν t) (𝓝[<] h) (𝓝 (ψ h p)) := by
  let time := fun t : ℝ => (projIcc a h hah.le t).val
  let Ψ := fun t x => ψ (time t) x
  have htime : Continuous time := continuous_subtype_val.comp continuous_projIcc
  have hΨ : Continuous (Function.uncurry Ψ) := hψ.comp_continuous
    (htime.prodMap continuous_id) (fun z => ⟨(projIcc a h hah.le z.1).property, mem_univ _⟩)
  have hΨh : Ψ h = ψ h := by dsimp [Ψ,time]; simp
  have hterminal : Continuous (ψ h) := by
    rw [← hΨh]
    exact hΨ.comp (continuous_const.prodMk continuous_id)
  have hcompact : HasCompactSupport (ψ h) :=
    HasCompactSupport.of_support_subset_isCompact hK (hsupp h ⟨hah.le,le_rfl⟩)
  have hfixed : Tendsto (fun t => ∫ x, ψ h x ∂ν t) (𝓝[<] h) (𝓝 (ψ h p)) := by
    apply (H.trace (ψ h) hterminal hcompact).congr'
    filter_upwards [Ioo_mem_nhdsLT (hla.trans_lt hah)] with t ht
    rw [← hrep t ht]
    have hmeas : Measurable (fun x => ENNReal.ofReal (k t x)) :=
      (ENNReal.continuous_ofReal.comp (H.continuous_slice ht)).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [ENNReal.toReal_ofReal (H.positive t ht x).le,
        smul_eq_mul, mul_comm]
  have hmass : ∀ᶠ t in 𝓝[<] h, ν t univ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT (hla.trans_lt hah)] with t ht
    exact hm t ht
  have hlim := moving_compact_test_tendsto
    (show Tendsto id (𝓝[<] h) (𝓝 h) from nhdsWithin_le_nhds) ν
    hmass Ψ hΨ hK
    (fun t => hsupp (time t) (projIcc a h hah.le t).property)
    (by simpa only [hΨh] using hfixed)
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT hah] with t ht
  have he : time t = t := by dsimp [time,projIcc]; simp [ht.1.le,ht.2.le]
  simp only [Ψ,he]

end RicciFlow.VolumeDichotomy
