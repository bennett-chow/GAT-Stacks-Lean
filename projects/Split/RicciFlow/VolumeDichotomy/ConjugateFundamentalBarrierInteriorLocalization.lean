/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierLocalization
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierInteriorComparison
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierProfile
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierComparison
import RicciFlow.Analysis.Parabolic.HeatResidualComposition

/-! # Proper caloric localization of forward solutions -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsConjugateFundamentalDensity.proper_localized_pairing_of_interior_smooth
    [NeZero (Module.finrank ℝ E)] (hn : normalizedGradientRicciSoliton g f)
    {Q a l h η C δ : ℝ} (hQ : 0 < Q) (hh : h < Q) (hη : 0 < η) (hC : 0 ≤ C)
    {p : M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hla : l < a) (hah : a < h)
    (hflow : IsRicciFlowOn (localSignScaledMetric hn Q hQ) (Icc a h))
    {φ : ℝ → ℝ} (hφ : ConjugateBarrierPositivePart δ φ) (z : ℝ → M → ℝ)
    (hzc : ContinuousOn (Function.uncurry z) (Icc a h ×ˢ (univ : Set M)))
    (hz : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry z) (Ioo a h ×ˢ (univ : Set M)))
    (hbound : ∀ t ∈ Icc a h, ∀ x,
      z t x ≤ C - η * scalarCanonicalPotential hn (t / Q) x)
    (hheat : ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => z s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (z t) x) t) :
    φ (z h p) ≤ ∫ x, φ (z a x)*k a x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ a) := by
  obtain ⟨K,hK,hsupp⟩ := conjugateBarrierPositivePart_uniform_support hn hQ hh hη hC
    hφ z hbound
  apply H.compact_subsolution_pairing_comparison_of_interior_smooth hla hah hflow
    (fun t x => φ (z t x))
    (hφ.smooth.continuous.comp_continuousOn hzc)
    (hφ.smooth.contMDiff.comp_contMDiffOn hz) hK
    (fun t ht x hx => by by_contra hn; exact hx (hsupp t ht hn))
  intro t ht x
  have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (z t) := by
    apply contMDiffOn_univ.mp
    exact hz.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨ht,mem_univ y⟩)
  exact hφ.heat_residual_nonpos _ z hslice (hheat t ht) x

end RicciFlow.VolumeDichotomy
