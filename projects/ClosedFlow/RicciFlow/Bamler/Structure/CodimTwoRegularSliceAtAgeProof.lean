/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRadialSliceLimit

/-! # The regular slice at one age over density convergence and pointwise capture

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5915–5949; Paper II, Theorems 9.31 and 9.58.

The child `CodimTwoRegularSliceAtAgeStatement E n` of `CodimTwoRadialSliceLimit.lean` is
closed here (`codimTwoRegularSliceAtAge_of_child`) over one named child,
`CodimTwoRegularSliceDensityCaptureAtAgeStatement E n`, which separates the two analytic
inputs behind the mass clause:

* (density convergence) on every compact `K' ⊆ N`, the row measures of chart images of
  measurable `A ⊆ K'` are eventually at most `∫_A v dg + ε`, uniformly in `A`;
* (pointwise capture) for every `r₀, δ₀ > 0` the regular-scale row points lie eventually in
  the chart image of one compact `K' ⊆ N`.

The mass clause then follows by measure theory alone: a regular-scale point outside
`ψᵢ(K)` is `ψᵢ(z)` with `z ∈ K' \ K`, so its mass is at most `ν^∞(K' \ K) + ε ≤ ν^∞(Kᶜ) + ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Child (the regular slice with density convergence and pointwise capture; Paper II,
Theorems 9.31 and 9.58; lines 5915–5949).** Under the hypotheses of
`CodimTwoRegularSliceAtAgeStatement`, there are an `n`-manifold `(N, g)` (the regular slice
`ℛ_{-a}` with `g∞_{-a}`), a slice convergence `L` along `φ` at time `-a`, and a density
`v` (`ν^∞_{-a} = v dg` on `ℛ_{-a}`) of finite total mass, such that

* for every compact `K' ⊆ N` and `ε > 0`, eventually, for every measurable `A ⊆ K'`, the row
  measure of `L.chart i '' A` at time `Tᵢ - a` is at most `∫_A v dg + ε`;
* for every `r₀, δ₀ > 0` there is a compact `K' ⊆ N` whose chart images eventually contain
  the regular-scale set `{r_Rm ≥ r₀, K ≥ δ₀}` of the rows at time `Tᵢ - a`.

Why true. Take `N = ℛ_{-a}`. Density: on `K' ⊆ domain i` (eventually) the chart is a smooth
injective immersion, and by change of variables the row measure of `ψᵢ(A)` is
`∫_A (Kᵢ ∘ ψᵢ) Jᵢ dg` with `Jᵢ → 1` (metric convergence) and `Kᵢ ∘ ψᵢ → v` uniformly on
`K'` (kernel convergence on `ℛ`, Theorem 9.31); so the error is at most
`∫_{K'} |(Kᵢ ∘ ψᵢ) Jᵢ - v| dg → 0`, uniformly in `A`. Capture: a row point with `r_Rm ≥ r₀`
and `K ≥ δ₀` is at bounded `H_n`-distance from the `H_n`-center and subconverges within
`C` to a point of `ℛ_{-a}` with `r_Rm ≥ r₀` and `K∞ ≥ δ₀`; the set
`{r_Rm ≥ r₀/2, K∞ ≥ δ₀/2} ⊆ ℛ_{-a}` is compact (noncollapsing, completeness of the slice),
and, by the point convergence of Theorem 9.31, points converging into the interior of a
compact `K'` lie eventually in `ψᵢ(K')`; a contradiction argument gives one `K'`.
The age-`a` null hypothesis is kept (it is not needed for these two clauses). -/
def CodimTwoRegularSliceDensityCaptureAtAgeStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, SingularNullAt R (-a) →
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) φ (-a) g) (v : N → ℝ≥0∞),
          (∫⁻ z, v z ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            (𝓡 n) N g) ≠ ⊤ ∧
          (∀ K' : Set N, IsCompact K' → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            ∀ A : Set N, @MeasurableSet N (borel N) A → A ⊆ K' →
              (X (φ i)).sliceMeasure ((X (φ i)).T - a) (L.chart i '' A) ≤
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  (𝓡 n) N g).withDensity v A + ENNReal.ofReal ε) ∧
          ∀ r₀ δ₀ : ℝ, 0 < r₀ → 0 < δ₀ → ∃ K' : Set N, IsCompact K' ∧ ∀ᶠ i in atTop,
            (X (φ i)).regularScaleSet r₀ δ₀ ((X (φ i)).T - a) ⊆ L.chart i '' K'

/-- A point of `f '' K'` outside `f '' K` is in `f '' (K' \ K)`. -/
theorem diff_image_subset_image_diff' {α β : Type*} (f : α → β) {S : Set β} {K K' : Set α}
    (h : S ⊆ f '' K') : S \ f '' K ⊆ f '' (K' \ K) := by
  rintro x ⟨hx, hxK⟩
  obtain ⟨z, hz, rfl⟩ := h hx
  exact ⟨z, ⟨hz, fun hzK => hxK ⟨z, hzK, rfl⟩⟩, rfl⟩

/-- **The regular slice at one age over its child.** -/
theorem codimTwoRegularSliceAtAge_of_child {n : ℕ}
    (hA : CodimTwoRegularSliceDensityCaptureAtAgeStatement.{u} E n) :
    CodimTwoRegularSliceAtAgeStatement.{u} E n := by
  intro _ hdim Y X hlim φ R C hL a ha hnull
  obtain ⟨N, _, _, _, _, _, g, L, v, hv, hdens, hcap⟩ := hA hdim Y X hlim φ R C hL a ha hnull
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, g, L, v,
    hv, fun r₀ δ₀ hr₀ hδ₀ K hK ε hε => ?_⟩
  let _ : MeasurableSpace N := borel N
  have _ : BorelSpace N := ⟨rfl⟩
  obtain ⟨K', hK', hev⟩ := hcap r₀ δ₀ hr₀ hδ₀
  filter_upwards [hev, hdens K' hK' ε hε] with i hi hdi
  have hmeas : MeasurableSet (K' \ K) := hK'.isClosed.measurableSet.diff hK.isClosed.measurableSet
  calc (X (φ i)).sliceMeasure ((X (φ i)).T - a)
        ((X (φ i)).regularScaleSet r₀ δ₀ ((X (φ i)).T - a) \ L.chart i '' K)
      ≤ (X (φ i)).sliceMeasure ((X (φ i)).T - a) (L.chart i '' (K' \ K)) :=
        measure_mono (diff_image_subset_image_diff' _ hi)
    _ ≤ (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (𝓡 n) N g).withDensity v (K' \ K) + ENNReal.ofReal ε := hdi _ hmeas sdiff_subset
    _ ≤ (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (𝓡 n) N g).withDensity v Kᶜ + ENNReal.ofReal ε := by
        gcongr
        exact fun z hz => hz.2

end RicciFlow.Bamler.Structure
