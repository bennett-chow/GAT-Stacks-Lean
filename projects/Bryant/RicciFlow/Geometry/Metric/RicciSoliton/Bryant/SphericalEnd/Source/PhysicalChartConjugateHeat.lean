/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartConjugateSlab
import RicciFlow.Bamler.MetricFlow.LimitMapKernelDensity

/-! # The conjugate heat field of the physical canonical coordinates -/

noncomputable section
open Set Filter Function Manifold DifferentialGeometry Bamler MeasureTheory
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (H : SmoothCylindricalModel g f) {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
  (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
    (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
local notation "G" => canonicalMetricFamily g (-f) 0 H.complete H.steady
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include he in
/-- Every conjugate heat flow on an arbitrary right-open actual interval has
a single density satisfying condition (5) of the canonical regular chart. -/
theorem canonical_density_of_conjugateHeatFlow
    (J : Set ℝ) (hJ : J ⊆ Iio 0) (hconv : J.OrdConnected)
    (hright : ∀ t ∈ J, ∃ T ∈ J, t < T) (μ : (F.restrict hJ).ConjugateHeatFlow) :
    ∃ v : ℝ → M → ℝ, (∀ t ∈ J, ∀ y, 0 ≤ v t y) ∧
      (∀ t (ht : t ∈ J), Measure.comap (fun y : M => e ⟨t, hJ ht⟩ (Φ t y))
        (μ.probability ⟨t, ht⟩).toMeasure = (riemannianVolumeMeasure I₄ M (G t)).withDensity
          (fun y => ENNReal.ofReal (v t y))) ∧
      ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn G c d v := by
  classical
  choose! T hTJ hT using hright
  have hwin := fun a b => H.exists_canonical_conjugate_density_on_window e he hJ μ
    (a := a) (T := b)
  choose! V hV0 hVpde hVid using hwin
  let v := fun s y => V (s-1) (T s) s y
  have hl (s : ℝ) : s - 1 < s := by linarith
  have hlt (s : ℝ) (hs : s ∈ J) : s-1 < T s := (hl s).trans (hT s hs)
  have hv0 s (hs : s ∈ J) := hV0 _ _ (hlt s hs) (hTJ s hs) s ⟨hl s,hT s hs⟩
  have hvid s (hs : s ∈ J) := hVid _ _ (hlt s hs) (hTJ s hs) s hs ⟨hl s,hT s hs⟩
  refine ⟨v,hv0,hvid,?_⟩
  intro c hc d hd hcd
  have had : c-1 < T d := (hl c).trans (hcd.trans_lt (hT d hd))
  apply (hVpde _ _ had (hTJ d hd) c d (hl c) hcd (hT d hd)).congr
  intro s hs
  have hsJ := hconv.out hc hd hs
  have hswin : s ∈ Ioo (c-1) (T d) := ⟨(hl c).trans_le hs.1,hs.2.trans_lt (hT d hd)⟩
  have := riemannianVolumeMeasure_sigmaFinite (G s)
  have := riemannianVolumeMeasure_isOpenPosMeasure (G s)
  apply Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ofReal_eq_of_withDensity_eq
    (μ := riemannianVolumeMeasure I₄ M (G s))
    ((hVpde _ _ had (hTJ d hd) s s hswin.1 le_rfl hswin.2).sliceSmooth s ⟨le_rfl,le_rfl⟩).continuous
    ((hVpde _ _ (hlt s hsJ) (hTJ s hsJ) s s (hl s) le_rfl (hT s hsJ)).sliceSmooth s
      ⟨le_rfl,le_rfl⟩).continuous (hV0 _ _ had (hTJ d hd) s hswin) (hv0 s hsJ)
  exact (hVid _ _ had (hTJ d hd) s hsJ hswin).symm.trans (hvid s hsJ)

end BryantBlueprint.SmoothCylindricalModel
