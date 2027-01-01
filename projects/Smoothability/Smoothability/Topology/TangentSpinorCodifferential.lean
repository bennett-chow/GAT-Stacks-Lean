/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHomRegularity
public import Smoothability.Topology.TangentSpinorBilinearTrace

/-! # The negative original metric trace of the corrected spinor Hom derivative -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance codifferentialAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance codifferentialSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance codifferentialBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance codifferentialVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance codifferentialSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The negative metric trace uses the original corrected derivative and its
actual pointwise principal frame, without differentiating that stored frame. -/
@[expose] def spinorCovectorCodifferential
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y))) (x : M) : s.spinorCore.Fiber x :=
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame;
  -∑ i : Fin 4, s.spinConnectionHomAt A x ((hA x).mdifferentiableAt (by simp))
    (e (Pi.single i 1)) (e (Pi.single i 1))

/-- Every original quadratic metric frame computes the same codifferential. -/
theorem spinorCovectorCodifferential_in_frame
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y))) (x : M)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.spinorCovectorCodifferential A hA x =
      -∑ i : Fin 4, s.spinConnectionHomAt A x ((hA x).mdifferentiableAt (by simp))
        (e (Pi.single i 1)) (e (Pi.single i 1)) :=
  congrArg Neg.neg (s.spinorBilinearTrace_frame_independent x _ e
    (s.spinConnectionHomAt A x ((hA x).mdifferentiableAt (by simp))))

/-- The genuine local-frame formula retains the Levi-Civita correction. -/
theorem spinorCovectorCodifferential_inChart
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y)))
    (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a) :
    s.spinorCovectorCodifferential A hA x = -∑ i : Fin 4,
      (s.spinConnection (fun y => A y (s.smoothFrameLiftCover.frameColumn a i y)) x
          (s.smoothFrameLiftCover.frameColumn a i x) -
        A x (s.tangentMetricConnection (s.smoothFrameLiftCover.frameColumn a i) x
          (s.smoothFrameLiftCover.frameColumn a i x))) := by
  let c := s.smoothFrameLiftCover
  let e := s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x (c.localSection_proj a ⟨x, hx⟩)
  rw [s.spinorCovectorCodifferential_in_frame A hA x e]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← c.frameColumn_on a i x hx]
  exact s.spinConnectionHomAt_apply A x _ (c.frameColumn a i)
    (((c.contMDiffOn_frameColumn a i).contMDiffAt
      ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) _

/-- Smoothness is derived on genuine original frame domains from the corrected
Hom derivative. No global smoothness of extended local frames is assumed. -/
theorem contMDiff_spinorCovectorCodifferential
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y))) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (s.spinorCovectorCodifferential A hA x)) := by
  intro x
  let c := s.smoothFrameLiftCover
  let U := c.cover x
  have hs := (ContMDiffOn.sum_section (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    s.contMDiffOn_spinConnectionHomAt_frame_pair A hA x i i)).neg_section
  have ht : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.spinorCovectorCodifferential A hA y)) U := by
    apply hs.congr
    intro y hy
    congr 1
    let e := s.projectedFrameAt (c.localSection x ⟨y, hy⟩) y (c.localSection_proj x ⟨y, hy⟩)
    rw [s.spinorCovectorCodifferential_in_frame A hA y e]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [c.frameColumn_on x i y hy]
  exact ht.contMDiffAt (U.isOpen.mem_nhds (c.mem_cover x))

end Smoothability.TangentSpinLift
