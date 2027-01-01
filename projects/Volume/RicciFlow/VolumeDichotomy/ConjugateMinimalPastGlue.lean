/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalPastCoherence

/-! # Gluing coherent finite-past fundamental densities -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Equality on the open slab suffices for every fundamental-solution clause. -/
theorem IsConjugateFundamentalDensity.congr_on_slab
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {k k' : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hlh : l < h) (he : ∀ t ∈ Ioo l h, k' t = k t) :
    IsConjugateFundamentalDensity G l h p k' := by
  refine ⟨?_,?_,?_,?_⟩
  · exact H.smooth.congr fun z hz => congrFun (he z.1 hz.1) z.2
  · intro t ht x
    rw [he t ht]
    exact H.positive t ht x
  · intro t ht x
    have hg : (fun s => k' s x) =ᶠ[𝓝 t] (fun s => k s x) :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (fun s hs => congrFun (he s hs) x)
    rw [he t ht]
    exact (H.backward t ht x).congr_of_eventuallyEq hg
  · intro ψ hψ hc
    apply (H.trace ψ hψ hc).congr'
    filter_upwards [Ioo_mem_nhdsLT hlh] with t ht
    rw [he t ht]

/-- Select a slab strictly containing each time. Coherence makes the choice immaterial. -/
def gluedPastDensity (k : ℕ → ℝ → M → ℝ) (t : ℝ) : M → ℝ := k ⌈-t⌉₊ t

private theorem pastSlab_index_contains (t : ℝ) : -((⌈-t⌉₊ : ℝ)+1) < t := by
  have hh := Nat.le_ceil (-t)
  linarith

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- Every finite slab agrees literally with the glued density on its domain. -/
theorem gluedPastDensity_eq (k : ℕ → ℝ → M → ℝ)
    (hcoh : ∀ n m : ℕ, ∀ t ∈ Ioo (-((n : ℝ)+1)) 0,
      t ∈ Ioo (-((m : ℝ)+1)) 0 → k n t = k m t)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-((n : ℝ)+1)) 0) : gluedPastDensity k t = k n t :=
  hcoh _ n t ⟨pastSlab_index_contains t,ht.2⟩ ht

/-- A coherent collection gives one literal fundamental density on every
finite past interval; its terminal trace is inherited, not postulated. -/
theorem gluedPastDensity_fundamental
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {p : M} (k : ℕ → ℝ → M → ℝ)
    (hfund : ∀ n : ℕ, IsConjugateFundamentalDensity G (-((n : ℝ)+1)) 0 p (k n))
    (hcoh : ∀ n m : ℕ, ∀ t ∈ Ioo (-((n : ℝ)+1)) 0,
      t ∈ Ioo (-((m : ℝ)+1)) 0 → k n t = k m t)
    {l : ℝ} (hl : l < 0) : IsConjugateFundamentalDensity G l 0 p (gluedPastDensity k) := by
  let n := ⌈-l⌉₊
  have hnl : -((n : ℝ)+1) ≤ l := (pastSlab_index_contains l).le
  apply ((hfund n).restrict_left hnl).congr_on_slab hl
  intro t ht
  exact gluedPastDensity_eq k hcoh n ⟨hnl.trans_lt ht.1,ht.2⟩

/-- Subprobability survives gluing pointwise on the entire strict past. -/
theorem gluedPastDensity_subprobability
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ → ℝ → M → ℝ)
    (hm : ∀ n : ℕ, ∀ t ∈ Ioo (-((n : ℝ)+1)) 0, ∫⁻ x, ENNReal.ofReal (k n t x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) ≤ 1) :
    ∀ t < 0, ∫⁻ x, ENNReal.ofReal (gluedPastDensity k t x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) ≤ 1 := by
  intro t ht
  exact hm _ t ⟨pastSlab_index_contains t,ht⟩

end RicciFlow.VolumeDichotomy
