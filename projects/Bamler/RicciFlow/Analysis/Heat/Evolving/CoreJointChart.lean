/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreForward

/-! # Actual joint coordinates for both pairs of core kernel variables -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Both actual kernel variable pairs are jointly smooth in their fixed original
core charts on separated closed time slabs. The original initial earlier face
and final later face are retained, with the same core map in both variables. -/
theorem core_kernel_joint_chart_contDiffOn
    {K : KernelFunction N} {a b c d e : ℝ} (hK : KernelSmoothOn (I := J) K a b)
    (hec : e < c) (hdb : d ≤ b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (p q : U) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =>
        K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2.1))).val z.1
          (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm z.2.2.2))).val z.2.2.1)
      (Icc c d ×ˢ (((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) ×ˢ
        (Icc a e ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)))) := by
  let Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let X := ℝ × (Ec × (ℝ × Ec))
  let S : Set X := Icc c d ×ˢ
    (((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) ×ˢ
      (Icc a e ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)))
  have hx : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, E) ∞
      (fun z : X => (toEuclidean (E := E)).symm z.2.1) :=
    ((toEuclidean (E := E)).symm.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff
  have hy : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, E) ∞
      (fun z : X => (toEuclidean (E := E)).symm z.2.2.2) :=
    ((toEuclidean (E := E)).symm.contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contMDiff
  have hxU : ContMDiffOn 𝓘(ℝ, X) I ∞
      (fun z : X => (extChartAt I p).symm ((toEuclidean (E := E)).symm z.2.1)) S :=
    (contMDiffOn_extChartAt_symm p).comp hx.contMDiffOn (fun z hz => hz.2.1)
  have hyU : ContMDiffOn 𝓘(ℝ, X) I ∞
      (fun z : X => (extChartAt I q).symm ((toEuclidean (E := E)).symm z.2.2.2)) S :=
    (contMDiffOn_extChartAt_symm q).comp hy.contMDiffOn (fun z hz => hz.2.2.2)
  have hxN := contMDiff_subtype_val.comp_contMDiffOn (Φ.contMDiff.comp_contMDiffOn hxU)
  have hyN := contMDiff_subtype_val.comp_contMDiffOn (Φ.contMDiff.comp_contMDiffOn hyU)
  have ht : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ (fun z : X => z.1) S :=
    contDiff_fst.contMDiff.contMDiffOn
  have hs : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ (fun z : X => z.2.2.1) S :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contMDiff.contMDiffOn
  have hh := hK.contMDiffOn.comp ((ht.prodMk hxN).prodMk (hs.prodMk hyN))
    (fun z hz => ⟨hz.2.2.1.1, hz.2.2.1.2.trans_lt (hec.trans_le hz.1.1),
      hz.1.2.trans hdb⟩)
  exact hh.contDiffOn
end RicciFlow.Analysis.Heat.Evolving
