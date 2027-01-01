import Continuation.SignatureChartMixedForcing.Weight
import Continuation.SignatureL2Observation.Value

/-! Directional derivatives of the actual metric-density weighted chart observation. -/
noncomputable section
open Bundle Filter Set TopologicalSpace MeasureTheory Smoothability DifferentialGeometry
open TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Distributions
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The metric density in model coordinates is smooth on an open subset of the chart target. -/
theorem contDiffOn_chartDensity_comp_symm (g : SmoothRiemannianMetric I M) (a : M)
    {Ω : Opens E} (ht : (Ω : Set E) ⊆ (extChartAt I a).target) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ContDiffOn ℝ ∞ (fun z => chartVolumeDensity (I := I) a ((extChartAt I a).symm z)) Ω := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let χ := extChartAt I a
  let e := trivializationAt E (TangentSpace I) a
  change ContDiffOn ℝ ∞ (fun z => chartVolumeDensity (I := I) a (χ.symm z)) (Ω : Set E)
  intro y hy
  have hx : χ.symm y ∈ e.baseSet := by
    simpa only [e, χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using
      χ.map_target (ht hy)
  have hinv : ContMDiffAt 𝓘(ℝ, E) I ∞ χ.symm y :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) y (ht hy)).contMDiffAt
      (Filter.mem_of_superset (Ω.isOpen.mem_nhds hy) ht)
  exact ((((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).comp y hinv).contDiffAt).contDiffWithinAt

/-- Local L² forcing and its test identity for the given metric's actual chart volume density
and the Haar measure associated with the same model basis. -/
theorem exists_chartDensity_weak_forcing (g : SmoothRiemannianMetric I M) (a : M)
    {V Ω : Opens E} (ht : (Ω : Set E) ⊆ (extChartAt I a).target)
    {K : Set E} (hK : IsCompact K) (hVK : (V : Set E) ⊆ K) (hKΩ : K ⊆ Ω) (v : E)
    (u : Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict Ω))
    (U : Lp (E →L[ℝ] ℝ) 2 ((Module.finBasis ℝ E).addHaar.restrict Ω))
    (hu : HasWeakFDerivOn (Module.finBasis ℝ E).addHaar Ω u U) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ E).addHaar
    let J := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    MemLp (fun y => J y * u y) 2 (μ.restrict V) ∧
    ∃ F : Lp ℝ 2 (μ.restrict V),
      (F =ᵐ[μ.restrict V] fun y => J y * U y v + fderiv ℝ J y v * u y) ∧
      HasWeakLineDerivOn μ V (fun y => J y * u y) F v ∧
      ∀ φ : 𝓓(V, ℝ), (∫ y in (V : Set E), J y * fderiv ℝ (φ : E → ℝ) y v * u y ∂μ) =
        -(∫ y in (V : Set E), φ y * F y ∂μ) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact exists_weighted_weak_forcing_on_inner_patch (Module.finBasis ℝ E).addHaar hK hVK hKΩ
    _ (contDiffOn_chartDensity_comp_symm g a ht) v u U hu

end Smoothability
