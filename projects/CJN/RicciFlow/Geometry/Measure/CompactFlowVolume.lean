/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.AutonomousTransport
import RicciFlow.Geometry.Measure.SmoothTestExt
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation

/-! Actual compactly supported flows transport Riemannian volume according
to their divergence. Global divergence zero gives measure preservation;
local harmonic gradients require a separate buffered localization. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open MeasureTheory Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Volume transport by the constructed complete flow of a compactly
supported field has derivative given by its actual divergence. -/
theorem hasDerivAt_integral_comp_compactFlow
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) (t : ℝ) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    HasDerivAt (fun s => ∫ x, f (curveAt (fun y => X y) hc x s)
      ∂riemannianVolumeMeasure I M g)
      (-(∫ x, f (curveAt (fun y => X y) hc x t) * divergenceG g X x
        ∂riemannianVolumeMeasure I M g)) t := by
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let F := fun s x => f (curveAt (fun y => X y) hc x s)
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) :=
    hf.comp (contMDiff_curveAt (fun y => X y) X.contMDiff hc)
  have hFt (s : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F s) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hFd : Continuous (fun p : ℝ × M => deriv (fun s => F s p.2) p.1) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (DifferentialGeometry.timeDeriv_smoothAt (I := I)
      (F := fun q : ℝ × M => F q.1 q.2) (p0 := p)
      (m := (0 : ℕ∞ω)) (n := ∞) hF.contMDiffAt (by simp)).continuousAt
  have hder (s : ℝ) (_hs : s ∈ (univ : Set ℝ)) (x : M) :
      HasDerivAt (fun u => F u x) (deriv (fun u => F u x) s) s :=
    (hasDerivAt_comp_curveAt_tangentSectionAction X hc hf x s).differentiableAt.hasDerivAt
  have hK : IsCompact (tsupport X ∪ tsupport f) := hX.union hfc
  have hzero (s : ℝ) (x : M) (_hs : s ∈ (univ : Set ℝ))
      (hx : x ∉ tsupport X ∪ tsupport f) : F s x = 0 := by
    have hxX : x ∉ tsupport (fun y => X y) := fun h => hx (Or.inl h)
    have hxf : x ∉ tsupport f := fun h => hx (Or.inr h)
    change f (curveAt (fun y => X y) hc x s) = 0
    rw [curveAt_eq_self_of_not_mem_tsupport (fun y => X y) X.contMDiff hc hxX s]
    exact Function.notMem_support.mp (fun h => hxf (subset_tsupport f h))
  have hv := DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    (μ := μ) isOpen_univ hK hzero hF.continuous.continuousOn hFd.continuousOn hder
    (mem_univ t)
  have heq : (∫ x, deriv (fun s => F s x) t ∂μ) =
      -(∫ x, F t x * divergenceG g X x ∂μ) := by
    calc
      _ = ∫ x, tangentSectionAction X (F t) x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          (hasDerivAt_comp_curveAt_tangentSectionAction X hc hf x t).deriv
      _ = _ := integral_tangentSectionAction_eq_neg_integral_smul_divergence g (hFt t) X hX
  rw [heq] at hv
  exact hv

/-- A divergence-free compactly supported field preserves every compact
smooth scalar integral under its constructed complete flow. -/
theorem integral_comp_compactFlow_eq_of_divergence_eq_zero
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (hdiv : ∀ x, divergenceG g X x = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) (t : ℝ) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    (∫ x, f (curveAt (fun y => X y) hc x t) ∂riemannianVolumeMeasure I M g) =
      ∫ x, f x ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let F := fun s => ∫ x, f (curveAt (fun y => X y) hc x s)
    ∂riemannianVolumeMeasure I M g
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    simpa only [hdiv, mul_zero, integral_zero, neg_zero] using
      hasDerivAt_integral_comp_compactFlow g X hX hf hfc s
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [F, curveAt_zero] using he

/-- The constructed complete flow of a divergence-free compactly
supported smooth field preserves the actual Riemannian volume measure. -/
theorem measurePreserving_compactFlow_of_divergence_eq_zero
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (hdiv : ∀ x, divergenceG g X x = 0) (t : ℝ) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    MeasurePreserving (fun x => curveAt (fun y => X y) hc x t)
      (riemannianVolumeMeasure I M g) (riemannianVolumeMeasure I M g) := by
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := curveAtDiffeomorph (fun y => X y) X.contMDiff hc t
  let μ := riemannianVolumeMeasure I M g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.Regular := inferInstance
  let : (Measure.map Φ μ).Regular := Measure.Regular.map Φ.toHomeomorph
  change MeasurePreserving Φ μ μ
  refine ⟨Φ.continuous.measurable, ?_⟩
  apply measure_eq_of_integral_smooth_compact_eq (I := I)
  intro f hf hfc
  rw [integral_map Φ.continuous.aemeasurable hf.continuous.aestronglyMeasurable]
  exact integral_comp_compactFlow_eq_of_divergence_eq_zero g X hX hdiv hf hfc t
end RicciFlow.Geometry
