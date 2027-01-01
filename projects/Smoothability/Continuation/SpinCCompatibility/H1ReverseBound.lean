import Continuation.SpinCCompatibility.ChiralCutoffDiracEnergy
import Continuation.SpinCCompatibility.GraphReverseEnergy
import Smoothability.Topology.TangentSpinorH1LowerEstimate
import Continuation.SpinCCompatibility.GraphEnergyBound
import Continuation.SpinCCompatibility.H1EnergyCompatibility

/-! # Finite partition reconstruction of the actual native Dirac energy -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance h1Reverse_positive_norm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance h1Reverse_positive_inner : InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Reverse_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Reverse_negative_norm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance h1Reverse_negative_inner : InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance h1Reverse_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance H1ReverseBound_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance H1ReverseBound_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance H1ReverseBound_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance H1ReverseBound_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance H1ReverseBound_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance H1ReverseBound_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance H1ReverseBound_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance H1ReverseBound_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance H1ReverseBound_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance H1ReverseBound_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance H1ReverseBound_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance H1ReverseBound_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance H1ReverseBound_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1ReverseBound_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1ReverseBound_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The actual finite partition reconstructs every original smooth section. -/
theorem sum_originalSmoothCutoff (ψ : s.SmoothSpinorH1) :
    ∑ j, originalSmoothCutoff s (ρ j) ψ = ψ := by
  classical
  apply ContMDiffSection.ext
  intro x
  let ev : s.SmoothSpinorH1 →+ S :=
    { toFun := fun φ => s.toH1SpinorSection φ x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : s.toH1SpinorSection (∑ j, originalSmoothCutoff s (ρ j) ψ) x =
      ∑ j, ρ j x • s.toH1SpinorSection ψ x := map_sum ev _ _
  change s.toH1SpinorSection (∑ j, originalSmoothCutoff s (ρ j) ψ) x = _
  rw [he]
  rw [← Finset.sum_smul]
  have hρ : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  rw [hρ, one_smul]
  rfl

private theorem scalar_norm_bound {d n A : ℝ} (hd : 0 ≤ d) (hn : 0 ≤ n) (hA : 0 ≤ A)
    (h : d ^ 2 ≤ A * n ^ 2) : d ≤ (1 + A) * n := by
  apply (sq_le_sq₀ hd (mul_nonneg (by linarith) hn)).mp
  have hscale : A * n ^ 2 ≤ ((1 + A) * n) ^ 2 := by
    nlinarith [mul_nonneg hA (sq_nonneg n), mul_nonneg (sq_nonneg A) (sq_nonneg n)]
  exact h.trans hscale

/-- The donor's actual H1 graph controls the original native Dirac output. -/
theorem exists_positiveDirac_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber,
        ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac (s.nativePositiveSpinorInclusion ψ))‖ ≤
          B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ)‖ := by
  classical
  borelize M
  choose C hC hbound using fun j =>
    exists_positiveCutoff_Dirac_energy_bound s (a j) (b j) (ρ j) (ha j) (hb j)
  let A := 1 + (Module.finrank ℝ V : ℝ) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := ∑ j, (1 + C j * A)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => add_nonneg (by norm_num)
    (mul_nonneg (hC j) hA))
  refine ⟨B, hB, fun ψ => ?_⟩
  let n := ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ)‖
  have hj (j : J) :
      ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac
        (originalSmoothCutoff s (ρ j) (s.nativePositiveSpinorInclusion ψ)))‖ ≤
          (1 + C j * A) * n := by
    have hg := chart_energy_le_graph_norm_sq I s.metric ρ a b ha hb
      (positiveSmoothL2Equiv s ψ) j
    have he := (hbound j ψ).trans (mul_le_mul_of_nonneg_left hg (hC j))
    apply scalar_norm_bound (norm_nonneg _) (norm_nonneg _) (mul_nonneg (hC j) hA)
    exact he.trans_eq (by ring)
  calc
    _ = ‖∑ j, s.spinorL2Embedding (s.smoothSpinorH1Dirac
        (originalSmoothCutoff s (ρ j) (s.nativePositiveSpinorInclusion ψ)))‖ := by
      rw [← map_sum, ← map_sum]
      exact congrArg (fun u : s.SmoothSpinorH1 =>
        ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac u)‖)
        (sum_originalSmoothCutoff s ρ (s.nativePositiveSpinorInclusion ψ)).symm
    _ ≤ ∑ j, ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac
        (originalSmoothCutoff s (ρ j) (s.nativePositiveSpinorInclusion ψ)))‖ := norm_sum_le _ _
    _ ≤ ∑ j, (1 + C j * A) * n := Finset.sum_le_sum (fun j _ => hj j)
    _ = B * n := (Finset.sum_mul ..).symm

/-- The donor's actual H1 graph controls the original native Dirac output. -/
theorem exists_negativeDirac_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber,
        ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac (s.nativeNegativeSpinorInclusion ψ))‖ ≤
          B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ)‖ := by
  classical
  borelize M
  choose C hC hbound using fun j =>
    exists_negativeCutoff_Dirac_energy_bound s (a j) (b j) (ρ j) (ha j) (hb j)
  let A := 1 + (Module.finrank ℝ V : ℝ) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := ∑ j, (1 + C j * A)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => add_nonneg (by norm_num)
    (mul_nonneg (hC j) hA))
  refine ⟨B, hB, fun ψ => ?_⟩
  let n := ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ)‖
  have hj (j : J) :
      ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac
        (originalSmoothCutoff s (ρ j) (s.nativeNegativeSpinorInclusion ψ)))‖ ≤
          (1 + C j * A) * n := by
    have hg := chart_energy_le_graph_norm_sq I s.metric ρ a b ha hb
      (negativeSmoothL2Equiv s ψ) j
    have he := (hbound j ψ).trans (mul_le_mul_of_nonneg_left hg (hC j))
    apply scalar_norm_bound (norm_nonneg _) (norm_nonneg _) (mul_nonneg (hC j) hA)
    exact he.trans_eq (by ring)
  calc
    _ = ‖∑ j, s.spinorL2Embedding (s.smoothSpinorH1Dirac
        (originalSmoothCutoff s (ρ j) (s.nativeNegativeSpinorInclusion ψ)))‖ := by
      rw [← map_sum, ← map_sum]
      exact congrArg (fun u : s.SmoothSpinorH1 =>
        ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac u)‖)
        (sum_originalSmoothCutoff s ρ (s.nativeNegativeSpinorInclusion ψ)).symm
    _ ≤ ∑ j, ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac
        (originalSmoothCutoff s (ρ j) (s.nativeNegativeSpinorInclusion ψ)))‖ := norm_sum_le _ _
    _ ≤ ∑ j, (1 + C j * A) * n := Finset.sum_le_sum (fun j _ => hj j)
    _ = B * n := (Finset.sum_mul ..).symm

end Smoothability.SpinSpinCCompatibility
