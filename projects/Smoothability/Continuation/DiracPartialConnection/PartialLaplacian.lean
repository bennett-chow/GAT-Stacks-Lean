import Continuation.DiracPartialConnection.PartialConnection
import Continuation.DiracPartialConnection.LocalTrace
import Continuation.DiracPartialConnection.BundleOperations
import Smoothability.Topology.TangentFrameConnectionSmooth
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-! Joint local smoothness of the original raw spinor connection Laplacian. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance partialSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance partialSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance partialSpinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance partialSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance partialSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

/-- The actual raw spinor Laplacian preserves joint smoothness on an arbitrary open domain.
All connection and fixed-frame regularity is derived from the original tangent Spin lift. -/
theorem contMDiffOn_originalRawConnectionLaplacian_partial
    {U : Set (P × M)} (hU : IsOpen U) {ψ : P → ∀ y, s.spinorCore.Fiber y}
    (hψ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => TotalSpace.mk' S q.2 (ψ q.1 q.2)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => TotalSpace.mk' S q.2
        (rawBundleConnLap s.metric s.spinConnection (ψ q.1) q.2)) U := by
  classical
  have hD : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E4 →L[ℝ] S)) ∞
      (fun q => (⟨q.2, s.spinConnection (ψ q.1) q.2⟩ :
        TotalSpace (E4 →L[ℝ] S) (fun y => TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)))
          U := by
    intro q hq
    exact (s.spinConnection_contMDiff.contMDiffAt_partial (m := ⊤) (n := ∞)
      (hψ.contMDiffAt (hU.mem_nhds hq)) (by simp)).contMDiffWithinAt
  intro z hz
  let c := s.smoothFrameLiftCover
  let V : Set (P × M) := U ∩ Prod.snd ⁻¹' (c.cover z.2 : Set M)
  have hV : IsOpen V := hU.inter ((c.cover z.2).isOpen.preimage continuous_snd)
  have hzV : z ∈ V := ⟨hz, c.mem_cover z.2⟩
  have he (i : Fin 4) : ContMDiffOn (IP.prod I) I.tangent ∞
      (fun q : P × M => (⟨q.2, c.frameColumn z.2 i q.2⟩ : TangentBundle I M)) V :=
    (c.contMDiffOn_frameColumn z.2 i).comp contMDiffOn_snd (fun _ hq => hq.2)
  have hfirst (i : Fin 4) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => TotalSpace.mk' S q.2
        (s.spinConnection (ψ q.1) q.2 (c.frameColumn z.2 i q.2))) V :=
    (hD.mono inter_subset_left).clm_bundle_apply (he i)
  have hsecond (i : Fin 4) : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => TotalSpace.mk' S q.2
        (s.spinConnection (fun y => s.spinConnection (ψ q.1) y (c.frameColumn z.2 i y))
          q.2 (c.frameColumn z.2 i q.2))) z :=
    (s.spinConnection_contMDiff.contMDiffAt_partial (m := ⊤) (n := ∞)
      (σ := fun p y => s.spinConnection (ψ p) y (c.frameColumn z.2 i y))
      ((hfirst i).contMDiffAt (hV.mem_nhds hzV)) (by simp)).clm_bundle_apply
        ((he i).contMDiffAt (hV.mem_nhds hzV))
  have hbase (i : Fin 4) : ContMDiffOn (IP.prod I) I.tangent ∞
      (fun q : P × M => (⟨q.2,
        s.tangentMetricConnection (c.frameColumn z.2 i) q.2 (c.frameColumn z.2 i q.2)⟩ :
          TangentBundle I M)) V :=
    (c.contMDiffOn_frameColumn_covariant_apply z.2 i i).comp contMDiffOn_snd
      (fun _ hq => hq.2)
  have hsum : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => TotalSpace.mk' S q.2 (∑ i : Fin 4,
        (s.spinConnection (fun y => s.spinConnection (ψ q.1) y (c.frameColumn z.2 i y))
            q.2 (c.frameColumn z.2 i q.2) -
          s.spinConnection (ψ q.1) q.2 (s.tangentMetricConnection (c.frameColumn z.2 i)
            q.2 (c.frameColumn z.2 i q.2))))) z := by
    apply contMDiffAt_snd.sum_bundle Finset.univ
    intro i _
    have hcor := (hD.contMDiffAt (hU.mem_nhds hz)).clm_bundle_apply
      ((hbase i).contMDiffAt (hV.mem_nhds hzV))
    have hneg := (contMDiffAt_const (c := (-1 : ℝ))).smul_totalSpace hcor
    simpa only [neg_one_smul, sub_eq_add_neg] using (hsecond i).add_bundle hneg
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hzV] with q hq
  congr 1
  have hslice := (hD.contMDiffAt (hU.mem_nhds hq.1)).comp q.2
    (contMDiffAt_const.prodMk contMDiffAt_id)
  apply originalRawConnectionLaplacian_eq_sum_of_orthonormal s (ψ q.1) q.2
    (hslice.mdifferentiableAt (by simp)) (c.frameColumn z.2)
  · intro i j
    simpa only [Pi.single_apply, eq_comm] using c.frameColumn_inner z.2 q.2 hq.2 i j
  · intro i
    exact ((c.contMDiffOn_frameColumn z.2 i).contMDiffAt
      ((c.cover z.2).isOpen.mem_nhds hq.2)).mdifferentiableAt (by simp)

end Smoothability.SpinSpinCCompatibility
