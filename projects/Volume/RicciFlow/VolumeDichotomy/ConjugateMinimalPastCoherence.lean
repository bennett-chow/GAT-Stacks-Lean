/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierForward

/-! # Forward duality identifies finite-past fundamental densities on overlaps -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M] in
/-- Restricting the earlier end leaves the literal fundamental terminal trace unchanged. -/
theorem IsConjugateFundamentalDensity.restrict_left
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l l' h : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k) (hll : l ≤ l') :
    IsConjugateFundamentalDensity G l' h p k := by
  have hsub : Ioo l' h ⊆ Ioo l h := fun _ ht => ⟨hll.trans_lt ht.1,ht.2⟩
  exact ⟨H.smooth.mono (prod_mono hsub subset_rfl),
    fun t ht => H.positive t (hsub ht),fun t ht => H.backward t (hsub ht),H.trace⟩

/-- The density form of proper-barrier minimality needs no externally chosen row measures. -/
theorem IsConjugateFundamentalDensity.le_of_subprobability_forward_solver
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q l h : ℝ} (hQ : 0 < Q) (hh : h < Q) {p : M} {k k' : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hm : ∀ t ∈ Ioo l h, ∫⁻ x, ENNReal.ofReal (k t x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t) ≤ 1)
    (hsolve : HasBoundedForwardCompactSolutions (localSignScaledMetric hn Q hQ) l h)
    (H' : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k') :
    ∀ t ∈ Ioo l h, ∀ x, k t x ≤ k' t x := by
  let ν := fun t => (riemannianVolumeMeasure 𝓘(ℝ, E) M
    (localSignScaledMetric hn Q hQ t)).withDensity (fun x => ENNReal.ofReal (k t x))
  have hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M
      (localSignScaledMetric hn Q hQ t)).withDensity (fun x => ENNReal.ofReal (k t x)) = ν t :=
    fun _ _ => rfl
  have hmν : ∀ t ∈ Ioo l h, ν t univ ≤ 1 := by
    intro t ht
    simpa only [ν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using hm t ht
  exact (H.minimal_of_bounded_forward_compact_solutions hn hdim hQ hh hrep hmν hsolve).minimal
    k' H'

/-- On the common slab both candidates are minimal by forward duality.
Neither direction assumes prior minimality or equality of their measures. -/
theorem fundamental_subprobability_eq_on_overlap
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q l₀ l₁ h : ℝ} (hQ : 0 < Q) (hh : h < Q) {p : M} {k₀ k₁ : ℝ → M → ℝ}
    (H₀ : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l₀ h p k₀)
    (H₁ : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l₁ h p k₁)
    (hm₀ : ∀ t ∈ Ioo l₀ h, ∫⁻ x, ENNReal.ofReal (k₀ t x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t) ≤ 1)
    (hm₁ : ∀ t ∈ Ioo l₁ h, ∫⁻ x, ENNReal.ofReal (k₁ t x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t) ≤ 1)
    (hsolve : HasBoundedForwardCompactSolutions
      (localSignScaledMetric hn Q hQ) (max l₀ l₁) h) :
    ∀ t ∈ Ioo (max l₀ l₁) h, k₀ t = k₁ t := by
  have H₀' := H₀.restrict_left (le_max_left l₀ l₁)
  have H₁' := H₁.restrict_left (le_max_right l₀ l₁)
  have hm₀' := fun t (ht : t ∈ Ioo (max l₀ l₁) h) =>
    hm₀ t ⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  have hm₁' := fun t (ht : t ∈ Ioo (max l₀ l₁) h) =>
    hm₁ t ⟨(le_max_right _ _).trans_lt ht.1,ht.2⟩
  have h01 := H₀'.le_of_subprobability_forward_solver hn hdim hQ hh hm₀' hsolve H₁'
  have h10 := H₁'.le_of_subprobability_forward_solver hn hdim hQ hh hm₁' hsolve H₀'
  intro t ht
  funext x
  exact le_antisymm (h01 t ht x) (h10 t ht x)

end RicciFlow.VolumeDichotomy
