/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectTrace
import RicciFlow.Geometry.Operator.Laplacian.FamilyRegularity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity

/-! # The actual scalar soliton trace and joint regularity -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Backward time times the trace of the actual shrinking-soliton defect. -/
def kernelSolitonTrace (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s T : ℝ) (p x : M) : ℝ :=
  (T - s) * (metricScalarAt (g s) x +
    laplacian (LeviCivita (g s)) (g s) (kernelPotential g K s T p) x) -
      (Module.finrank ℝ E : ℝ) / 2

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The normalized scalar trace square is controlled by the actual tensor
defect. No Ricci-flow equation or entropy bound is needed. -/
theorem kernelSolitonTrace_sq_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p x : M) :
    (kernelSolitonTrace g K s T p x) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * (T - s) ^ 2 * kernelSolitonDefectSq g K s T p x := by
  have hh := ricciHessian_shift_trace_sq_le (g s)
    (kernelPotential_contMDiff hK has hsT hTb p) (1 / (2 * (T - s))) x
  have heq : kernelSolitonTrace g K s T p x =
      (T - s) * (metricScalarAt (g s) x +
        laplacian (LeviCivita (g s)) (g s) (kernelPotential g K s T p) x -
          (1 / (2 * (T - s))) * (Module.finrank ℝ E : ℝ)) := by
    unfold kernelSolitonTrace
    field_simp [(sub_pos.mpr hsT).ne']
  rw [heq, mul_pow]
  simpa only [kernelSolitonDefectSq, mul_assoc, mul_left_comm] using
    mul_le_mul_of_nonneg_left hh (sq_nonneg (T - s))

/-- The actual potential Laplacian is jointly smooth on the open earlier
time interval. -/
theorem kernelPotential_laplacian_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hTb : T ≤ b) (p : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => laplacian (LeviCivita (g q.1)) (g q.1)
        (kernelPotential g K q.1 T p) q.2) (Ioo a T ×ˢ univ) := by
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hL := contMDiffOn_laplacian_metricFamily g isOpen_Ioo hg.contMDiffOn_interior
    isOpen_Ioo id contDiffOn_id
    (show MapsTo id (Ioo a T) (Ioo a b) from fun t ht => ⟨ht.1, ht.2.trans_le hTb⟩)
    (u := fun t => kernelPotential g K t T p) hf
  exact hL

/-- Joint continuity of the actual normalized scalar trace on the open
earlier slab. Only membership in the flow carrier is used. -/
theorem kernelSolitonTrace_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hcarrier : Ioo a T ⊆ J.carrier) (p : M) :
    ContinuousOn (fun q : ℝ × M => kernelSolitonTrace S.base.metric K q.1 T p q.2)
      (Ioo a T ×ˢ univ) := by
  have hR : ContinuousOn (fun q : ℝ × M => metricScalarAt (S.base.metric q.1) q.2)
      (Ioo a T ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar] using
      hS.scalarCont.mono (prod_mono hcarrier Subset.rfl)
  have hl := (kernelPotential_laplacian_contMDiffOn hK hg hTb p).continuousOn
  exact ((continuousOn_const.sub continuous_fst.continuousOn).mul
    (hR.add hl)).sub continuousOn_const

/-- Joint continuity of the actual Perelman differential bracket on the
open earlier slab, with its true varying metric and potential. -/
theorem kernelPotential_bracket_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hcarrier : Ioo a T ⊆ J.carrier) (p : M) :
    ContinuousOn (fun q : ℝ × M => perelmanDifferentialBracket (S.base.metric q.1)
      (T - q.1) (kernelPotential S.base.metric K q.1 T p) q.2)
      (Ioo a T ×ˢ univ) := by
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hm := hg.contMDiffOn_interior.mono (prod_mono
    (show Ioo a T ⊆ Ioo a b from fun _ ht => ⟨ht.1, ht.2.trans_le hTb⟩) Subset.rfl)
  have hq := gradient_norm_sq_continuousOn_family S.base.metric hm
    (fun t => kernelPotential S.base.metric K t T p) hf
  have hR : ContinuousOn (fun q : ℝ × M => metricScalarAt (S.base.metric q.1) q.2)
      (Ioo a T ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar] using
      hS.scalarCont.mono (prod_mono hcarrier Subset.rfl)
  have hl := (kernelPotential_laplacian_contMDiffOn hK hg hTb p).continuousOn
  exact (((continuousOn_const.sub continuous_fst.continuousOn).mul
    (((continuousOn_const.mul hl).sub hq).add hR)).add hf.continuousOn).sub
      continuousOn_const

end RicciFlow.Bamler.Entropy
