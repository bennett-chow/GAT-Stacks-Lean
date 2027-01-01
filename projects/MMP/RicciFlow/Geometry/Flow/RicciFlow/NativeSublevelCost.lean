/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

/-! # Curvature and energy on the original sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Use ambient volume and curvature for an open heat slice.
The signed variation and squared Laplacian are transferred exactly. -/
def nativeSublevelCostContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), RegularLevel (E := E) ρ l →
    let W := nativeStrictSublevel ρ l
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let h := g.restrictOpen W
    let m := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let μ := m.restrict (domain ρ l)
    let ν := riemannianVolumeMeasure 𝓘(ℝ, E) W h
    let C := fun x => metricScalarAt g x ^ 2 / 2 + tensorSq g (ricciBilinear g) x
    ∀ (f : W → ℝ) (K V B : ℝ), nativeSublevelJetAgreement g ρ l f →
      IsFiniteMeasure m → m.real univ ≤ V → Integrable C m →
      (∀ᵐ x ∂μ, -K ≤ metricScalarAt g x) → 0 ≤ B → (∀ x, |f x| ≤ B) →
      let F := nativeSublevelLift W f
      let Y := ∫ x, f x ^ 2 ∂ν
      let U := ∫ x, metricScalarAt h x * f x ^ 2 ∂ν
      (∀ᵐ x ∂μ, |F x| ≤ B) ∧ Y ≤ V * B ^ 2 ∧ -K * Y ≤ U ∧
      |U| ≤ B ^ 2 * (V + ∫ x, C x ∂m) ∧ (∫ x, C x ∂μ) ≤ (∫ x, C x ∂m) ∧
      (∫ x, 2 * ricciTensor g x (gradFun g F x) (gradFun g F x) -
        metricScalarAt g x * normGradSqFun g F x ∂μ) =
        (∫ x, 2 * ricciTensor h x (gradFun h f x) (gradFun h f x) -
          metricScalarAt h x * normGradSqFun h f x ∂ν) ∧
      (∫ x, laplacian (LeviCivita g) g F x ^ 2 ∂μ) =
        ∫ x, laplacian (LeviCivita h) h f x ^ 2 ∂ν

/-- Use the zero extension only as a representative on the closed sublevel. -/
theorem native_sublevel_cost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelCostContract g := by
  intro ρ l hr W _σW h m μ ν C f K V B hj hfin hv hc hR hB hb F Y U
  have he : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  have hmap : Measure.map (Subtype.val : W → M) ν = μ := (native_sublevel_volume g ρ l hr).2
  have hm : AEStronglyMeasurable F μ := by
    rw [← hmap, he.aestronglyMeasurable_map_iff]
    apply Continuous.aestronglyMeasurable
    exact continuous_iff_continuousAt.mpr fun x =>
      (hj.1 x).2.continuousAt.comp continuous_subtype_val.continuousAt
  have hbound : ∀ᵐ x ∂μ, |F x| ≤ B := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ W
    · exact le_trans (congrArg abs (hj.1 ⟨x, hx⟩).1).le (hb ⟨x, hx⟩)
    change |nativeSublevelLift (nativeStrictSublevel ρ l) f x| ≤ B
    rw [hj.2.1 x hx, abs_zero]
    exact hB
  obtain ⟨_, _, hy, hu, hu', hC⟩ :=
    native_killed_cost g (domain ρ l) F K V B hfin hv hc hR hm hbound
  have hy' : (∫ x, F x ^ 2 ∂μ) = Y := (hj.2.2 (fun _ y _ _ _ _ => y ^ 2)).2.2
  have hU : (∫ x, metricScalarAt g x * F x ^ 2 ∂μ) = U :=
    (hj.2.2 (fun _ y _ r _ _ => r * y ^ 2)).2.2
  refine ⟨hbound, ?_, ?_, ?_, hC, (hj.2.2 (fun _ _ e r v _ => 2 * v - r * e)).2.2,
    (hj.2.2 (fun _ _ _ _ _ z => z ^ 2)).2.2⟩
  · rw [← hy']
    exact hy
  · rw [← hy', ← hU]
    exact hu
  rw [← hU]
  exact hu'

end DifferentialGeometry.PDE.RicciFlow
end
