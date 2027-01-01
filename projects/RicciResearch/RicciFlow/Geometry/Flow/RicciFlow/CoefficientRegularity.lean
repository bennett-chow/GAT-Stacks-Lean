/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.RicciCoefficient
import RicciFlow.Geometry.Manifold.TensorFamily
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.MetricGauge

/-!
# Ricci coefficient regularity on closed time slabs

The Ricci-flow equation identifies the Ricci endomorphism with the compatible
metric gauge velocity. This gives its joint regularity, including one-sided
time endpoints, directly from the smooth metric family. The induced covector
coefficient therefore has the regularity required by Sobolev multiplication.
-/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Hodge RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

omit [I.Boundaryless] in
/-- The actual Ricci endomorphism is jointly smooth on every time set with
unique derivatives on which the smooth metric satisfies Ricci flow. -/
theorem ricciSharp_jointContMDiffOn_of_flow
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : M × ℝ => (⟨q.1, ricciSharp (g q.2) q.1⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (univ ×ˢ S) := by
  have hgt : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (S ×ˢ univ) :=
    hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun q hq => ⟨hq.2, hq.1⟩)
  have hv := metricGaugeVelocityWithin_contMDiffOn hgt hS
  have hR : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × M => (⟨q.2, ricciSharp (g q.1) q.2⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (S ×ˢ univ) := by
    apply hv.congr
    intro q hq
    congr 1
    exact (metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt g
      (hS q.1 hq.1) q.2 ((hgt q hq).of_le (by simp)) (hflow q.1 hq.1 q.2)).symm
  exact hR.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun q hq => ⟨hq.2, hq.1⟩)

/-- The constructed Ricci covector coefficient retains the joint smoothness
of the Ricci flow, including the one-sided time endpoints. -/
theorem ricciCovectorFib_jointContMDiffOn_of_flow
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 1 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel 1 1 ℝ E)
        (E := fun x : M => TensorRSSpace 1 1 I x) q.1
        (ricciCovectorFib (g q.2) q.1)) (univ ×ˢ S) := by
  have hR := ricciSharp_jointContMDiffOn_of_flow g hS hg hflow
  apply contMDiffOn_clm_section_of_apply
  intro A
  apply tensorFamily_contMDiffOn_of_chartComponents
  intro α σ
  have hv : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' E (E := TangentSpace I) q.1
        (ricciSharp (g q.2) q.1 (chartBasisVecFiber (I := I) α (σ 0) q.1)))
      ((chartAt H α).source ×ˢ S) :=
    (hR.mono (prod_mono (subset_univ _) Subset.rfl)).clm_bundle_apply
      ((chartBasisVec_contMDiffOn (I := I) α (σ 0)).comp contMDiffOn_fst
        (fun q hq => hq.1))
  intro q hq
  have hh := TensorMultilinear.contMDiffWithinAt_section_apply_base 1 Prod.fst
    (contMDiffWithinAt_fst (J := 𝓘(ℝ, ℝ))) (fun z : M × ℝ => A z.1)
    ((A.contMDiff.comp_contMDiffOn contMDiffOn_fst) q hq)
    (fun _ z => ricciSharp (g z.2) z.1 (chartBasisVecFiber (I := I) α (σ 0) z.1))
    (fun _ => hv q hq)
  have heq (z : M × ℝ) :
      ricciCovectorFib (g z.2) z.1 (A z.1)
          (fun i => chartBasisVecFiber (I := I) α (σ i) z.1) =
        A z.1 (fun _ => ricciSharp (g z.2) z.1
          (chartBasisVecFiber (I := I) α (σ 0) z.1)) := by
    change covariantEndomorphismAction0S (A z.1) (ricciSharp (g z.2) z.1) _ = _
    rw [covariantEndomorphismAction0S_apply]
    simp only [Fin.sum_univ_one]
    congr 1
    funext i
    fin_cases i
    simp
  exact hh.congr (fun z _ => heq z) (heq q)

end RicciFlow.Geometry.Flow
