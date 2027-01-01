/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreJointChart
import RicciFlow.Analysis.Calculus.ClosedParameterRegularity

/-! # Multilinear-valued earlier jets in actual core kernel coordinates -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Reversing the earlier coordinate preserves joint smoothness on the two
closed time factors. All point maps are the original core maps. -/
theorem core_kernel_reverse_joint_chart_contDiffOn
    {K : KernelFunction N} {a b c d σ τ : ℝ} (hK : KernelSmoothOn (I := J) K a b)
    (haτ : a ≤ -τ) (hσc : -σ < c) (hdb : d ≤ b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (p q : U) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =>
        K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2.1))).val z.1
          (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm z.2.2.2))).val (-z.2.2.1))
      (Icc c d ×ˢ (((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) ×ˢ
        (Icc σ τ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)))) := by
  have hj := core_kernel_joint_chart_contDiffOn (a := a) (e := -σ) hK hσc hdb U V Φ p q
  have hmap : ContDiff ℝ ∞
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =>
          (z.1, (z.2.1, (-z.2.2.1, z.2.2.2)))) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).neg).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  apply hj.comp hmap.contDiffOn
  intro z hz
  exact ⟨hz.1, hz.2.1, ⟨by linarith [hz.2.2.1.2], by linarith [hz.2.2.1.1]⟩, hz.2.2.2⟩

/-- The entire earlier within-jet, before choosing directions, is jointly
smooth through both original time faces. -/
theorem core_reverse_parameter_within_jets_contDiffOn [I.Boundaryless]
    {K : KernelFunction N} {a b c d σ τ : ℝ} (hK : KernelSmoothOn (I := J) K a b)
    (hcd : c < d) (hστ : σ < τ) (haτ : a ≤ -τ) (hσc : -σ < c) (hdb : d ≤ b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (p q : U) (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =>
        iteratedFDerivWithin ℝ n
          (fun w : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2.1))).val z.1
              (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2))).val (-w.1))
          (Icc σ τ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)) z.2.2)
      (Icc c d ×ˢ (((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) ×ˢ
        (Icc σ τ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)))) := by
  have hp := (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  have hq := (isOpen_extChartAt_target (I := I) q).preimage (toEuclidean (E := E)).symm.continuous
  exact contDiffOn_parameter_within_jets
    (u := fun t z => K
      (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.1))).val t
      (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm z.2.2))).val (-z.2.1))
    (uniqueDiffOn_Icc hcd) hp
    ((uniqueDiffOn_Icc hστ).prod hq.uniqueDiffOn)
    (core_kernel_reverse_joint_chart_contDiffOn hK haτ hσc hdb U V Φ p q) n

end RicciFlow.Analysis.Heat.Evolving
