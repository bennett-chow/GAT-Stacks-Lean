/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerKernelWeakRows
import RicciFlow.VolumeDichotomy.CompactModelBounds

/-! # Uniform convergence of kernel integrals for varying compact corrections -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open RicciFlow.Geometry
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A varying continuous test on the closed rows can have any fixed value
outside the comparison chart. A compactly supported scalar test has value
zero there and a cutoff coordinate's Gram defect has value one there. The
actual integrals against the two kernel probabilities converge uniformly in
time, so their size may vary across the interval. -/
theorem InnerKernelComparison.eventually_integral_sub_le
    {l T a b : ℝ} (hdim : Module.finrank ℝ E = 4) (hab : a ≤ b)
    (hwin : Icc a b ⊆ Ioo l T)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N)
    (cmp : InnerKernelComparison l T g h Φ)
    (hg : IsRicciFlowOn g (Icc l T)) (hK : ∀ j, IsEvolvingHeatKernel (h j) a T (K j))
    (p : M) (ν : ℝ → Measure M) (hν : ∀ t, IsProbabilityMeasure (ν t))
    (k : ℝ → M → ℝ) (hk : IsMinimalConjugateDensity g l T p ν k)
    {C : Set M} (hC : IsCompact C)
    (hraw : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      |K j (Φ j p) T (Φ j x) t - k t x| < ε)
    (c : ℝ) (e : ℝ → M → ℝ) (ej : ℕ → ℝ → N → ℝ)
    (he : ∀ t ∈ Icc a b, Continuous (e t))
    (hec : ContinuousOn (uncurry e) (Icc a b ×ˢ C))
    (hout : ∀ t ∈ Icc a b, ∀ x ∉ C, e t x = c)
    (hclosed : ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      Continuous (ej j t) ∧ ∀ y ∉ Φ j '' C, ej j t y = c)
    (heconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      |ej j t (Φ j x) - e t x| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      |(∫ y, ej j t y ∂conjugateKernelMeasure (h j) (K j) T (Φ j p) t) -
        ∫ x, e t x ∂ν t| ≤ ε := by
  have htime := hwin.trans Ioo_subset_Icc_self
  have hs := (hg.locallySmooth a (htime ⟨le_rfl,hab⟩) b (htime ⟨hab,le_rfl⟩) hab).contMDiffOn
  obtain ⟨L,V,hL,hV,href,hvol⟩ := exists_compact_reference_volume_bounds cmp.reference g hab hs hC
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn
    (hk.fundamental.smooth.continuousOn.mono (prod_mono hwin (subset_univ C)))
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn
    (hec.sub (continuousOn_const (c := c)))
  let A := max 0 D
  let mass := (riemannianVolumeMeasure 𝓘(ℝ, E) M cmp.reference).real C
  let τ := ε / (1+A*mass)
  have hA : 0 ≤ A := le_max_left _ _
  have hmass : 0 ≤ mass := measureReal_nonneg
  have hτ : 0 < τ := div_pos hε (by positivity)
  have hcost : τ + A * τ * mass = ε := by
    have hh := div_mul_cancel₀ ε (show 1 + A*mass ≠ 0 by positivity)
    dsimp only [τ]
    linarith only [show ε / (1+A*mass) + A*(ε/(1+A*mass))*mass =
      ε/(1+A*mass)*(1+A*mass) by ring, hh]
  have hdensity := eventually_kernel_times_volumeDensity_difference_le hdim cmp.reference g
    cmp.extensionMetric hC (Icc a b) (fun η hη => (cmp.jets C hC 0 η hη).mono
      fun j hj t ht => hj t (htime ht)) hL hV (le_max_left (0:ℝ) B) hvol href k
      (fun j t x => K j (Φ j p) T (Φ j x) t)
      (fun t ht x hx => by
        have hb := hB (t,x) ⟨ht,hx⟩
        change ‖k t x‖ ≤ B at hb
        simpa only [Real.norm_eq_abs] using hb.trans (le_max_right 0 B))
      (fun η hη => (hraw η hη).mono fun _ hj t ht x hx => (hj t ht x hx).le) hτ
  filter_upwards [cmp.agrees C hC, hclosed, heconv τ hτ, hdensity] with j hag hs' hj hd
  obtain ⟨U,hU,hCU,hUs,hm⟩ := hag
  intro t ht
  let ρ : M → ℝ≥0 := fun x => Real.toNNReal (k t x)
  have hρ := continuous_real_toNNReal.comp (hk.fundamental.continuous_slice (hwin ht))
  have hρval (x : M) : (ρ x : ℝ) = k t x :=
    Real.coe_toNNReal _ (hk.fundamental.positive t (hwin ht) x).le
  have hrep : (riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)).withDensity (fun x => (ρ x : ℝ≥0∞)) =
      ν t := hk.represents t (hwin ht)
  let : IsProbabilityMeasure _ := hrep.symm ▸ hν t
  have hmodel := model_error_integral_eq_baseline_compact cmp.reference (g t) ρ hρ hC c
    (e t) (he t ht) (hout t ht)
  rw [hrep] at hmodel
  simp only [hρval] at hmodel
  let θ : N → ℝ≥0 := fun y => Real.toNNReal (K j (Φ j p) T y t)
  have htT := (hwin ht).2
  have hθ : Continuous θ := continuous_real_toNNReal.comp
    (((hK j).smooth.contMDiff_spatial ht.1 htT le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hθval (y : N) : (θ y : ℝ) = K j (Φ j p) T y t :=
    Real.coe_toNNReal _ ((hK j).positive t T ht.1 htT le_rfl _ _).le
  have hμ : conjugateKernelMeasure (h j) (K j) T (Φ j p) t =
      (riemannianVolumeMeasure 𝓘(ℝ, E) N (h j t)).withDensity (fun y => (θ y : ℝ≥0∞)) := by
    rw [conjugateKernelMeasure_of_lt _ _ htT]; rfl
  let : IsProbabilityMeasure _ :=
    hμ ▸ (hK j).isProbabilityMeasure_conjugate ht.1 htT.le le_rfl (Φ j p)
  rw [hμ,hmodel,← hcost]
  apply actual_compact_error_integral_difference_le (Φ j) cmp.reference (cmp.extensionMetric j t)
    (h j t) ⟨U,hU⟩ hUs (hm t (htime ht)) hC hCU θ hθ c (ej j t)
    (hs' t ht).1 (hs' t ht).2 _ _ ((he t ht).sub continuous_const).continuousOn
    (((hk.fundamental.continuous_slice (hwin ht)).mul
      (riemannianVolumeDensity_contMDiff cmp.reference (g t)).continuous).continuousOn) hτ.le
  · intro x hx
    have hb := hD (t,x) ⟨ht,hx⟩
    change ‖e t x - c‖ ≤ D at hb
    change |e t x-c| ≤ max 0 D
    simpa only [Real.norm_eq_abs] using hb.trans (le_max_right 0 D)
  · intro x hx
    change |ej j t (Φ j x) - c - (e t x - c)| ≤ τ
    rw [sub_sub_sub_cancel_right]
    exact hj t ht x hx
  · intro x hx
    rw [hθval]
    exact hd t ht x hx

end RicciFlow.VolumeDichotomy
