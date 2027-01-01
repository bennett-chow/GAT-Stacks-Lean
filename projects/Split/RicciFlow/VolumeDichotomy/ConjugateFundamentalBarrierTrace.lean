/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierLocalMass

/-! # Moving compact-test traces for arbitrary positive fundamental densities -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The terminal Dirac trace remains valid for a jointly continuous test on
a closed terminal band with one compact spatial support. The represented
local mass bound follows from the fixed terminal trace; no global mass bound is supplied. -/
theorem IsConjugateFundamentalDensity.moving_trace_of_compact_support
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l h p k)
    (hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
      (fun x => ENNReal.ofReal (k t x)) = ν t)
    {a : ℝ} (hla : l ≤ a) (hah : a < h)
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
  have hmass := H.eventually_compact_mass_le_two hrep (hla.trans_lt hah) hK
  have hlim := moving_compact_test_tendsto_of_local_mass
    (show Tendsto id (𝓝[<] h) (𝓝 h) from nhdsWithin_le_nhds) ν
    Ψ hΨ hK (fun t => hsupp (time t) (projIcc a h hah.le t).property)
    (by norm_num : (0 : ℝ) < 2) hmass
    (by simpa only [hΨh] using hfixed)
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT hah] with t ht
  have he : time t = t := by dsimp [time,projIcc]; simp [ht.1.le,ht.2.le]
  simp only [Ψ,he]

/-- Literal density version of the moving compact trace, valid for positive
competitors with no total-mass hypothesis. -/
theorem IsConjugateFundamentalDensity.moving_density_trace
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    {a : ℝ} (hla : l ≤ a) (hah : a < h) (ψ : ℝ → M → ℝ)
    (hψ : ContinuousOn (Function.uncurry ψ) (Icc a h ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t ∈ Icc a h, Function.support (ψ t) ⊆ K) :
    Tendsto (fun t => ∫ x, ψ t x*k t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t))
      (𝓝[<] h) (𝓝 (ψ h p)) := by
  let ν := fun t => (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
    (fun x => ENNReal.ofReal (k t x))
  have hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
      (fun x => ENNReal.ofReal (k t x)) = ν t := fun _ _ => rfl
  apply (H.moving_trace_of_compact_support hrep hla hah ψ hψ hK hsupp).congr'
  filter_upwards [Ioo_mem_nhdsLT (hla.trans_lt hah)] with t ht
  exact H.integral_eq_density hrep ht _

end RicciFlow.VolumeDichotomy
