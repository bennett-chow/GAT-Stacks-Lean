/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.TensorFamily
import RicciFlow.Geometry.Manifold.OneFormRepresentations

/-! Joint regularity is preserved when continuous-linear covectors are
viewed as rank-one covariant tensors. -/

noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Recover joint tensor-bundle smoothness from joint smoothness of the
same covectors as continuous linear functionals. The time set is arbitrary. -/
theorem tensorFamily_contMDiffOn_of_cotangentToCLM
    {S : Set ℝ} (F : ∀ q : M × ℝ, Tensor0SSpace 1 I q.1)
    (hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) q.1 (cotangentToCLM (F q)))
      (univ ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun x : M => Tensor0SSpace 1 I x) q.1 (F q)) (univ ×ˢ S) := by
  apply tensorFamily_contMDiffOn_of_chartComponents
  intro α σ
  have hv := (chartBasisVec_contMDiffOn (I := I) α (σ 0)).comp
    (contMDiffOn_fst (J := 𝓘(ℝ, ℝ)) (s := (chartAt H α).source ×ˢ S))
    (fun _ hq => hq.1)
  have hh := ContMDiffOn.clm_bundle_apply (F₂ := ℝ) (E₂ := fun _ : M => ℝ)
    (hF.mono (prod_mono (subset_univ _) Subset.rfl)) hv
  intro q hq
  have hc := (Bundle.contMDiffWithinAt_totalSpace.mp (hh q hq)).2
  have he (z : M × ℝ) :
      F z (fun i => chartBasisVecFiber (I := I) α (σ i) z.1) =
        cotangentToCLM (F z) (chartBasisVecFiber (I := I) α (σ 0) z.1) := by
    change F z (fun i => chartBasisVecFiber (I := I) α (σ i) z.1) =
      F z (fun _ => chartBasisVecFiber (I := I) α (σ 0) z.1)
    congr 1
    funext i
    fin_cases i
    rfl
  exact hc.congr (fun z _ => he z) (he q)

end RicciFlow.Geometry.Manifold
