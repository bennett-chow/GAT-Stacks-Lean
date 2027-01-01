/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientResolventRegularity
import RicciFlow.Analysis.IntegralKernel.AmbientIntervalCarrier

/-! # Full ambient finite regularity of the original causal correction -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An ambient Cq causal residual on the original open interval produces
an ambient Cq actual alternating correction on that same interval. The
integration slab stays fixed, and the original slab faces have ordinary
ambient derivatives. The finite order q is unchanged. -/
theorem ambient_causal_resolvent_contMDiffOn
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry (leftKernelResolvent (spacetimeMeasure μ a b ρ) R))
      ((O ×ˢ univ) ×ˢ (O ×ˢ univ)) := by
  intro w hw
  obtain ⟨A, B, hAB, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hw.1.1 hw.2.1
  have h := ambient_causal_resolvent_contMDiffOn_carrier μ a b V hV ρ hρ hmass hO hR hz
    hAB.le hJO (hJAB.trans Ioo_subset_Icc_self)
  exact (h.contMDiffAt (((isOpen_Ioo.prod isOpen_univ).prod
    (isOpen_Ioo.prod isOpen_univ)).mem_nhds
      (show w ∈ (Ioo A B ×ˢ univ) ×ˢ (Ioo A B ×ˢ univ) from
        ⟨⟨ht, mem_univ _⟩, hs, mem_univ _⟩))).contMDiffWithinAt

/-- Every actual finite iterate has ambient Cq regularity on the original
open endpoint interval, with the original fixed integration slab. -/
theorem ambient_causal_iterates_contMDiffOn
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0) :
    ∀ n, ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry (leftKernelIterate (spacetimeMeasure μ a b ρ) R n))
      ((O ×ˢ univ) ×ˢ (O ×ˢ univ)) := by
  intro n w hw
  obtain ⟨A, B, hAB, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hw.1.1 hw.2.1
  have h := ambient_causal_iterates_contMDiffOn_carrier μ a b V hV ρ hρ hmass hO hR hz
    hAB.le hJO (hJAB.trans Ioo_subset_Icc_self) n
  exact (h.contMDiffAt (((isOpen_Ioo.prod isOpen_univ).prod
    (isOpen_Ioo.prod isOpen_univ)).mem_nhds
      (show w ∈ (Ioo A B ×ˢ univ) ×ˢ (Ioo A B ×ˢ univ) from
        ⟨⟨ht, mem_univ _⟩, hs, mem_univ _⟩))).contMDiffWithinAt

/-- Every ordinary coordinate derivative through the original finite order
is the locally uniform limit of the derivatives of the actual signed
integral iterates, on the original open endpoint domain. -/
theorem ambient_causal_resolvent_derivative_series
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (c d : M) (k : ℕ) (hk : k ≤ m) :
    TendstoLocallyUniformlyOn
      (fun N w => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ k
        (fun z : (ℝ × E) × (ℝ × E) => (-1 : ℝ) ^ (n + 1) *
          leftKernelIterate (spacetimeMeasure μ a b ρ) R n
            (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w)
      (fun w => iteratedFDeriv ℝ k
        (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
          (spacetimeChartPoint (I := I) c z.1) (spacetimeChartPoint (I := I) d z.2)) w)
      atTop ((O ×ˢ (extChartAt I c).target) ×ˢ (O ×ˢ (extChartAt I d).target)) := by
  intro D hD w hw
  obtain ⟨A, B, hAB, hJO, hJAB, ht, hs⟩ :=
    exists_ambient_interval_carrier hO hOI hab hJ hw.1.1 hw.2.1
  obtain ⟨K, hK, hwK, hKU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) c))
    (show w.1 ∈ Ioo A B ×ˢ (extChartAt I c).target from ⟨ht, hw.1.2⟩)
  obtain ⟨L, hL, hwL, hLU⟩ := exists_compact_subset
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) d))
    (show w.2 ∈ Ioo A B ×ˢ (extChartAt I d).target from ⟨hs, hw.2.2⟩)
  have h := ambient_causal_resolvent_chart_limits μ a b V hV ρ hρ hmass hO hR hz
    hAB.le hJO (hJAB.trans Ioo_subset_Icc_self) c d hK hL hKU hLU
  refine ⟨interior K ×ˢ interior L,
    mem_nhdsWithin_of_mem_nhds ((isOpen_interior.prod isOpen_interior).mem_nhds
      (show w ∈ interior K ×ˢ interior L from ⟨hwK, hwL⟩)), ?_⟩
  exact (h.2.2 k hk).1 D hD

/-- In particular, the actual scalar signed integral series itself converges
locally uniformly on every original product coordinate domain. -/
theorem ambient_causal_resolvent_value_series
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (c d : M) :
    TendstoLocallyUniformlyOn
      (fun N w => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate (spacetimeMeasure μ a b ρ) R n
          (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2))
      (fun w : (ℝ × E) × (ℝ × E) => leftKernelResolvent (spacetimeMeasure μ a b ρ) R
        (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2))
      atTop ((O ×ˢ (extChartAt I c).target) ×ˢ (O ×ˢ (extChartAt I d).target)) := by
  have h := ambient_causal_resolvent_derivative_series μ a b V hab hV ρ hρ hmass
    hO hOI hJ hR hz c d 0 (Nat.zero_le m)
  have he := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (𝕜 := ℝ) (F := ℝ) (0 : Fin 0 → (ℝ × E) × (ℝ × E))).comp_tendstoLocallyUniformlyOn h
  simpa only [Function.comp_def, sum_apply,
    iteratedFDeriv_zero_apply] using he

end MeasureTheory

