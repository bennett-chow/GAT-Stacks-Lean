/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierMeasure
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Local mass control for arbitrary positive fundamental competitors -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Moving compact tests require only a local mass bound on their common
support. No upper bound on the total masses is required. -/
theorem moving_compact_test_tendsto_of_local_mass
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Filter A} {a : A}
    (ha : Tendsto id L (𝓝 a)) (ν : A → Measure X) (ψ : A → X → ℝ)
    (hψ : Continuous (Function.uncurry ψ)) {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ t, Function.support (ψ t) ⊆ K) {B : ℝ} (hB : 0 < B)
    (hm : ∀ᶠ t in L, ν t K ≤ ENNReal.ofReal B) {c : ℝ}
    (hfixed : Tendsto (fun t => ∫ x, ψ a x ∂ν t) L (𝓝 c)) :
    Tendsto (fun t => ∫ x, ψ t x ∂ν t) L (𝓝 c) := by
  let ν' := fun t => (ENNReal.ofReal B)⁻¹ • (ν t).restrict K
  have heval (t s : A) : (∫ x, ψ s x ∂ν' t) = B⁻¹*(∫ x, ψ s x ∂ν t) := by
    dsimp only [ν']
    rw [integral_smul_measure,← integral_indicator hK.isClosed.measurableSet]
    have hind : K.indicator (ψ s) = ψ s := by
      funext x
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx (ψ s)
      · have hz : ψ s x = 0 := by
          by_contra hn
          exact hx (hsupp s hn)
        simp only [indicator_of_notMem hx,hz]
    rw [hind]
    simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal hB.le,smul_eq_mul]
  have hm' : ∀ᶠ t in L, ν' t univ ≤ 1 := by
    filter_upwards [hm] with t ht
    calc
      ν' t univ = (ENNReal.ofReal B)⁻¹*(ν t K) := by
        simp only [ν',Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
      _ ≤ (ENNReal.ofReal B)⁻¹*ENNReal.ofReal B := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel
        (ne_of_gt (ENNReal.ofReal_pos.mpr hB)) ENNReal.ofReal_ne_top
  have hf' : Tendsto (fun t => ∫ x, ψ a x ∂ν' t) L (𝓝 (B⁻¹*c)) := by
    simpa only [heval] using hfixed.const_mul B⁻¹
  have hlim := moving_compact_test_tendsto ha ν' hm' ψ hψ hK hsupp hf'
  simpa only [heval,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul] using hlim.const_mul B

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compactly supported continuous test is integrable against every represented
positive smooth fundamental density, regardless of its total mass. -/
theorem IsConjugateFundamentalDensity.integrable_compact_test
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l h p k)
    (hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
      (fun x => ENNReal.ofReal (k t x)) = ν t)
    {t : ℝ} (ht : t ∈ Ioo l h) {ψ : M → ℝ}
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) : Integrable ψ (ν t) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (G t)
  have hmeas : Measurable (fun x => ENNReal.ofReal (k t x)) :=
    (ENNReal.continuous_ofReal.comp (H.continuous_slice ht)).measurable
  rw [← hrep t ht,integrable_withDensity_iff_integrable_smul' hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun x => k t x*ψ x)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) :=
    ((H.continuous_slice ht).mul hψ).integrable_of_hasCompactSupport hsupp.mul_left
  apply hi.congr
  exact ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (H.positive t ht x).le,smul_eq_mul]

/-- A smooth compact bump can equal one on any prescribed compact set. -/
theorem exists_fundamental_compact_bump {K : Set M} (hK : IsCompact K) :
    ∃ ζ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, ζ x = 1 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨U,hU,hKU,hUc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨ζ,hs,hr,hsupp,hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n := ⊤) 𝓘(ℝ, E) hU hK.isClosed hKU
  refine ⟨ζ,hs,HasCompactSupport.of_support_subset_isCompact hUc
    (hsupp.le.trans subset_closure),fun x => hr (mem_range_self x),?_⟩
  exact fun x hx => (hone x).mp hx

/-- The fixed fundamental trace on a compact smooth bump controls local mass
near the pole time, without a global subprobability assumption. -/
theorem IsConjugateFundamentalDensity.eventually_compact_mass_le_two
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l h p k)
    (hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
      (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hlh : l < h) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[<] h, ν t K ≤ ENNReal.ofReal 2 := by
  obtain ⟨ζ,hζ,hζc,hunit,hone⟩ := exists_fundamental_compact_bump (E := E) hK
  have htrace : Tendsto (fun t => ∫ x, ζ x ∂ν t) (𝓝[<] h) (𝓝 (ζ p)) := by
    apply (H.trace ζ hζ.continuous hζc).congr'
    filter_upwards [Ioo_mem_nhdsLT hlh] with t ht
    exact (H.integral_eq_density hrep ht ζ).symm
  have htwo : ζ p < 2 := by linarith [(hunit p).2]
  filter_upwards [Ioo_mem_nhdsLT hlh,htrace.eventually (gt_mem_nhds htwo)] with t ht hlt
  have hi := H.integrable_compact_test hrep ht hζ.continuous hζc
  calc
    ν t K = ∫⁻ x, K.indicator (fun _ => (1 : ENNReal)) x ∂ν t :=
      (lintegral_indicator_one hK.isClosed.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (ζ x) ∂ν t := lintegral_mono fun x => by
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx,hone x hx,ENNReal.ofReal_one]
        exact le_rfl
      · simp only [indicator_of_notMem hx]
        exact zero_le
    _ = ENNReal.ofReal (∫ x, ζ x ∂ν t) :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hunit x).1)).symm
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hlt.le

end RicciFlow.VolumeDichotomy
