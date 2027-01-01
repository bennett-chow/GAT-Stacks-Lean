/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2SupportedBound
public import Smoothability.Topology.TangentSpinorH1GraphCauchy
public import Smoothability.Topology.TangentSpinorCoordinateTestDirac

/-! # Original H1 limits of supported native lifts of actual chart graphs -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

private theorem cauchySeq_of_dist_control {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x : ℕ → X) (y : ℕ → Y) (C : ℝ≥0)
    (h : ∀ n m, dist (x n) (x m) ≤ (C : ℝ) * dist (y n) (y m))
    (hy : CauchySeq y) : CauchySeq x := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hC : 0 < (C : ℝ) + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy (ε / (C + 1)) (div_pos hε hC)
  refine ⟨N, fun n hn m hm => ?_⟩
  calc
    dist (x n) (x m) ≤ (C : ℝ) * dist (y n) (y m) := h n m
    _ ≤ ((C : ℝ) + 1) * dist (y n) (y m) := by nlinarith [dist_nonneg (x := y n) (y := y m)]
    _ < ((C : ℝ) + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN n hn m hm) hC
    _ = ε := by field_simp

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance nativeGraphLimitAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance nativeGraphLimitSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance nativeGraphLimitBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance nativeGraphLimitVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance nativeGraphLimitSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance nativeGraphLimitMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Cauchy convergence of actual P-graphs with one genuine compact support
buffer produces a limit in the ORIGINAL H1 completion. Both lifted native maps
and their Dirac outputs retain actual chart coordinates and actual support. -/
theorem exists_spinorH1_limit_of_supported_original_graph
    (a b : M) (Ω : TopologicalSpace.Opens F)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ (Ω : Set F), (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (L : Set F) (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (φ : ℕ → F → S) (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (hs : ∀ n, tsupport (φ n) ⊆ L) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let ν := (Module.finBasis ℝ F).addHaar
    ∀ (hu : ∀ n, MemLp (φ n) 2 ν)
      (hf : ∀ n, MemLp (s.spinorDiracChartOperator a b (φ n)) 2 ν),
      CauchySeq (fun n => (hu n).toLp (φ n)) →
      CauchySeq (fun n => (hf n).toLp (s.spinorDiracChartOperator a b (φ n))) →
      ∃ ψ : ℕ → s.SmoothSpinorH1, ∃ z : s.SpinorH1,
        (∀ n,
          (∀ x ∈ (extChartAt I a).source,
            (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.toH1SpinorSection (ψ n) x) =
              φ n (extChartAt I a x)) ∧
          (∀ x, x ∉ (extChartAt I a).symm '' L →
            s.toH1SpinorSection (ψ n) x = 0 ∧
              s.spinorDirac (s.toH1SpinorSection (ψ n)) x = 0) ∧
          ∀ y ∈ (Ω : Set F),
            (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
              (s.spinorDirac (s.toH1SpinorSection (ψ n)) ((extChartAt I a).symm y)) =
                s.spinorDiracChartOperator a b (φ n) y) ∧
        Tendsto (fun n => s.spinorH1Embedding (ψ n)) atTop (𝓝 z) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let ν := (Module.finBasis ℝ F).addHaar
  dsimp only
  intro hu hf huc hfc
  let χ := extChartAt I a
  let K := χ.symm '' L
  have hLt : L ⊆ χ.target := hLΩ.trans (hΩ.trans interior_subset)
  have hK : IsCompact K :=
    hL.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) a).mono hLt)
  have hKs : K ⊆ χ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact χ.map_target (hLt hy)
  have hKa : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using hKs
  have hKb : K ⊆ s.smoothFrameLiftCover.cover b := by
    rintro _ ⟨y, hy, rfl⟩
    exact hb y (hLΩ hy)
  have hKΩ (x : M) (hx : x ∈ K) : χ x ∈ Ω := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [χ.right_inv (hLt hy)]
    exact hLΩ hy
  obtain ⟨C, hbound⟩ := s.exists_compact_chart_spinorL2_supported_bound a b K hK hKa hKb
  have hlift (n : ℕ) := s.exists_spinorSection_of_compact_coordinates_with_dirac
    a b Ω hΩ hb (φ n) (hφ n)
    (hL.of_isClosed_subset (isClosed_tsupport _) (hs n)) ((hs n).trans hLΩ)
  choose ψ hcoord hzero hdirac using hlift
  have hz (n : ℕ) (x : M) (hx : x ∉ K) : ψ n x = 0 ∧ s.spinorDirac (ψ n) x = 0 :=
    hzero n x (fun h => hx (image_mono (hs n) h))
  have hdcoord (n : ℕ) (x : M) (hx : x ∈ K) :
      (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.spinorDirac (ψ n) x) =
        s.spinorDiracChartOperator a b (φ n) (χ x) := by
    have h := hdirac n (χ x) (hKΩ x hx)
    rw [χ.left_inv (hKs hx)] at h
    exact h
  let Ψ : ℕ → s.SmoothSpinorL2 := fun n => ψ n
  have hvalue (n m : ℕ) :
      dist (s.spinorL2Embedding (ψ n)) (s.spinorL2Embedding (ψ m)) ≤
        (C : ℝ) * dist ((hu n).toLp (φ n)) ((hu m).toLp (φ m)) := by
    have h := hbound (Ψ n - Ψ m) (φ n - φ m) ((hu n).sub (hu m))
      (fun x hx => by change ψ n x - ψ m x = 0; rw [(hz n x hx).1, (hz m x hx).1, sub_self])
      (fun x hx => by
        change (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ n x - ψ m x) = _
        rw [map_sub, hcoord n x (hKs hx), hcoord m x (hKs hx)]
        rfl)
    change ‖s.spinorL2Embedding (Ψ n - Ψ m)‖ ≤
      (C : ℝ) * ‖((hu n).sub (hu m)).toLp (φ n - φ m)‖ at h
    rw [map_sub, MemLp.toLp_sub] at h
    simpa only [dist_eq_norm] using h
  have himage (n m : ℕ) :
      dist (s.spinorL2Embedding (s.smoothSpinorH1Dirac (ψ n)))
        (s.spinorL2Embedding (s.smoothSpinorH1Dirac (ψ m))) ≤
        (C : ℝ) * dist ((hf n).toLp (s.spinorDiracChartOperator a b (φ n)))
          ((hf m).toLp (s.spinorDiracChartOperator a b (φ m))) := by
    have h := hbound (s.smoothSpinorH1Dirac (ψ n) - s.smoothSpinorH1Dirac (ψ m))
      (s.spinorDiracChartOperator a b (φ n) - s.spinorDiracChartOperator a b (φ m))
      ((hf n).sub (hf m))
      (fun x hx => by
        change s.spinorDirac (ψ n) x - s.spinorDirac (ψ m) x = 0
        rw [(hz n x hx).2, (hz m x hx).2, sub_self])
      (fun x hx => by
        change (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.spinorDirac (ψ n) x - s.spinorDirac (ψ m) x) = _
        rw [map_sub, hdcoord n x hx, hdcoord m x hx]
        rfl)
    change ‖s.spinorL2Embedding
      (s.smoothSpinorH1Dirac (ψ n) - s.smoothSpinorH1Dirac (ψ m))‖ ≤
      (C : ℝ) * ‖((hf n).sub (hf m)).toLp
        (s.spinorDiracChartOperator a b (φ n) - s.spinorDiracChartOperator a b (φ m))‖ at h
    rw [map_sub, MemLp.toLp_sub] at h
    simpa only [dist_eq_norm] using h
  have hjc := cauchySeq_of_dist_control _ _ C hvalue huc
  have hdc := cauchySeq_of_dist_control _ _ C himage hfc
  have hzc : CauchySeq (fun n => s.spinorH1Embedding (ψ n)) := by
    apply s.cauchySeq_spinorH1_of_images
    · have he : (fun n => s.spinorH1Dirac (s.spinorH1Embedding (ψ n))) =
          (fun n => s.spinorL2Embedding (s.smoothSpinorH1Dirac (ψ n))) :=
        funext (fun n => s.spinorH1Dirac_embedding (ψ n))
      rw [he]
      exact hdc
    · have he : (fun n => s.spinorH1ToL2 (s.spinorH1Embedding (ψ n))) =
          (fun n => s.spinorL2Embedding (ψ n)) :=
        funext (fun n => s.spinorH1ToL2_embedding (ψ n))
      rw [he]
      exact hjc
  obtain ⟨z, hzt⟩ := cauchySeq_tendsto_of_complete hzc
  exact ⟨ψ, z, fun n => ⟨hcoord n, hz n, hdirac n⟩, hzt⟩

end Smoothability.TangentSpinLift
