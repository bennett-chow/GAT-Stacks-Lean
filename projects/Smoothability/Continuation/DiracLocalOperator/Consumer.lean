import Continuation.DiracLocalOperator.All

/-! Two genuine local heat sources retain the literal original operator and its square. -/

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance consumerSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance consumerSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

omit [T2Space M] in
private theorem consumer_slice_contMDiffAt {W : Set (M × M)} (hW : IsOpen W)
    (A : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hA : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W})
    (q : M × M) (hq : q ∈ W) (v : s.spinorCore.Fiber q.1) :
    ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => (⟨y, A (q.1, y) v⟩ : TotalSpace S s.spinorCore.Fiber)) q.2 := by
  have hU : IsOpen {z : TotalSpace S s.spinorCore.Fiber × M | (z.1.proj, z.2) ∈ W} :=
    hW.preimage
      (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
        continuous_snd)
  have hp : ((⟨q.1, v⟩ : TotalSpace S s.spinorCore.Fiber), q.2) ∈
      {z : TotalSpace S s.spinorCore.Fiber × M | (z.1.proj, z.2) ∈ W} := hq
  exact ((hA.contMDiffAt (hU.mem_nhds hp)).comp q.2
    (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by simp)

private theorem consumer_source_square {W : Set (M × M)} (hW : IsOpen W)
    (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hF : ∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
      F q v = rawBundleConnLap s.metric s.spinConnection (fun y => A (q.1, y) v) q.2 -
        s.spinCurvatureEndomorphism q.2 (A q v))
    (hFs : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W})
    (q : M × M) (hq : q ∈ W) (v : s.spinorCore.Fiber q.1) :
    let L : (∀ y, s.spinorCore.Fiber y) → ∀ y, s.spinorCore.Fiber y :=
      fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
        s.spinCurvatureEndomorphism y (ψ y)
    L (fun y => F (q.1, y) v) q.2 = L (L (fun y => A (q.1, y) v)) q.2 := by
  let L : (∀ y, s.spinorCore.Fiber y) → ∀ y, s.spinorCore.Fiber y :=
    fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
      s.spinCurvatureEndomorphism y (ψ y)
  have hF2 := consumer_slice_contMDiffAt s hW F hFs q hq v
  have hslice : IsOpen {y | (q.1, y) ∈ W} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have hnear : ∀ᶠ y in 𝓝 q.2, F (q.1, y) v = L (fun z => A (q.1, z) v) y := by
    filter_upwards [hslice.mem_nhds hq] with y hy
    change F (q.1, y) v =
      rawBundleConnLap s.metric s.spinConnection (fun z => A (q.1, z) v) y -
        s.spinCurvatureEndomorphism y (A (q.1, y) v)
    simpa only using! hF (q.1, y) hy v
  have hraw := originalRawConnectionLaplacian_congr_of_eventuallyEq s
    (fun y => F (q.1, y) v) (L (fun y => A (q.1, y) v)) q.2 hF2 hnear
  change rawBundleConnLap s.metric s.spinConnection (fun y => F (q.1, y) v) q.2 -
    s.spinCurvatureEndomorphism q.2 (F q v) = L (L (fun y => A (q.1, y) v)) q.2
  rw [hraw, hF q hq v]

example {W : Set (M × M)} (hW : IsOpen W)
    (A : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hA : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W}) :
    let L : (∀ y, s.spinorCore.Fiber y) → ∀ y, s.spinorCore.Fiber y :=
      fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
        s.spinCurvatureEndomorphism y (ψ y)
    ∃ F G : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, F q v = L (fun y => A (q.1, y) v) q.2) ∧
      (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
        G q v = L (L (fun y => A (q.1, y) v)) q.2) ∧
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} ∧
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, G (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} := by
  dsimp only
  obtain ⟨F, hF, -, hFs⟩ := exists_originalLocalHeatSource s hW A hA
  obtain ⟨G, hG, -, hGs⟩ := exists_originalLocalHeatSource s hW F hFs
  refine ⟨F, G, ?_, ?_, hFs, hGs⟩
  · intro q hq v
    simpa only using! hF q hq v
  · intro q hq v
    simpa only using!
      (hG q hq v).trans (consumer_source_square s hW A F hF hFs q hq v)

end Smoothability.SpinSpinCCompatibility
