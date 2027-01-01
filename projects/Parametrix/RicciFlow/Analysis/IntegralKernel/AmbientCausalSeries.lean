/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientResolventJets
import RicciFlow.Analysis.IntegralKernel.AmbientVolterraConvolution

/-! # The original ambient finite-order causal-series contract -/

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

/-- The original causal-series contract, starting with a density defined
only on the original closed slab. All conclusions refer to its actual
finite integral iterates and canonical alternating correction. -/
theorem causal_series_on_original_slab
    (μ : Measure M) [IsFiniteMeasure μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : Icc a b × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r : Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0) :
    let ρ' := extendTimeSlabDensity a b hab ρ
    let ν := spacetimeMeasure μ a b ρ'
    let K := leftKernelIterate ν R
    let F := leftKernelResolvent ν R
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry F) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)) ∧
    (∀ n, ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry (K n)) ((O ×ˢ univ) ×ˢ (O ×ˢ univ))) ∧
    (∀ c d : M,
      let U := (O ×ˢ (extChartAt I c).target) ×ˢ (O ×ˢ (extChartAt I d).target)
      let P := fun w : (ℝ × E) × (ℝ × E) =>
        (spacetimeChartPoint (I := I) c w.1, spacetimeChartPoint (I := I) d w.2)
      TendstoLocallyUniformlyOn
        (fun N w => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * K n (P w).1 (P w).2)
        (fun w => F (P w).1 (P w).2) atTop U ∧
      ∀ k ≤ m,
        TendstoLocallyUniformlyOn
          (fun N w => ∑ n ∈ Finset.range N,
            iteratedFDeriv ℝ k (fun z => (-1 : ℝ) ^ (n + 1) * K n (P z).1 (P z).2) w)
          (fun w => iteratedFDeriv ℝ k (fun z => F (P z).1 (P z).2) w) atTop U ∧
        ∀ w ∈ U,
          HasSum (fun n => iteratedFDeriv ℝ k
            (fun z => (-1 : ℝ) ^ (n + 1) * K n (P z).1 (P z).2) w)
            (iteratedFDeriv ℝ k (fun z => F (P z).1 (P z).2) w) ∧
          (w.1.1 ≤ w.2.1 → iteratedFDeriv ℝ k (fun z => F (P z).1 (P z).2) w = 0)) ∧
    (∀ x y : ℝ × M, x.1 ∈ O → y.1 ∈ O →
      Integrable (fun z => R x z * F z y) ν ∧
      R x y + F x y + (∫ z, R x z * F z y ∂ν) = 0 ∧
      (x.1 ≤ y.1 → F x y = 0) ∧
      (∀ n, Integrable (fun z => R x z * K n z y) ν)) := by
  let ρ' := extendTimeSlabDensity a b hab ρ
  have hρ' := measurable_extendTimeSlabDensity a b hab ρ hρ
  have hmass' := extendTimeSlabDensity_mass_bound μ a b V hab ρ hmass
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ambient_causal_resolvent_contMDiffOn μ a b V hab hV ρ' hρ' hmass'
      hO hOI hJ hR hz
  · exact ambient_causal_iterates_contMDiffOn μ a b V hab hV ρ' hρ' hmass'
      hO hOI hJ hR hz
  · intro c d
    refine ⟨ambient_causal_resolvent_value_series μ a b V hab hV ρ' hρ' hmass'
      hO hOI hJ hR hz c d, ?_⟩
    intro k hk
    refine ⟨ambient_causal_resolvent_derivative_series μ a b V hab hV ρ' hρ' hmass'
      hO hOI hJ hR hz c d k hk, ?_⟩
    intro w hw
    exact ⟨ambient_causal_resolvent_hasSum_derivatives μ a b V hab hV ρ' hρ' hmass'
      hO hOI hJ hR hz c d k hk w hw,
      ambient_causal_resolvent_joint_jets_zero μ a b V hab hV ρ' hρ' hmass'
        hO hOI hJ hR hz c d k hk w hw⟩
  · intro x y hx hy
    obtain ⟨hi, he⟩ := ambient_leftKernelResolvent_identity μ a b V hab hV ρ' hρ' hmass'
      hO hOI hJ R hR.continuousOn hz x y hx hy
    exact ⟨hi, he, ambient_leftKernelResolvent_causal μ a b hab ρ' hO hOI hJ R hz x y hx hy,
      fun n => ambient_leftKernelIterate_integrable_product μ a b V hab ρ' hρ' hmass'
        hO hOI hJ R hR.continuousOn hz n x y hx hy⟩

end MeasureTheory
