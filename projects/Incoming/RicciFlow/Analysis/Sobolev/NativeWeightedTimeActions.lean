/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1WeightTimeCalculus
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeOperatorH1

/-! # Native weighted time-H1 test and mass-dual actions -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma time_action {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} (hT : 0 < T)
    (W V : Icc (0 : ℝ) T → X →L[ℝ] X)
    (hW : ContDiffOn ℝ 1 (fun r => W (projIcc 0 T hT.le r)) (Icc (0 : ℝ) T))
    (hd : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => W (projIcc 0 T hT.le r)) (V ⟨t, ht⟩) (Icc 0 T) t) :
    ∃ TW : timeH1 X T →L[ℝ] timeH1 X T,
    ∀ u, (TW u).initial = W ⟨0, le_rfl, hT.le⟩ u.initial ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T), (TW u).toFun t = W ⟨t, ht⟩ (u.toFun t)) ∧
      (TW u).deriv =ᵐ[timeMeasure T]
        (fun t => V (projIcc 0 T hT.le t) (u.toFun t) +
          W (projIcc 0 T hT.le t) (u.deriv t)) := by
  let A := fun r => W (projIcc 0 T hT.le r)
  have hda : deriv A =ᵐ[timeMeasure T] (fun t => V (projIcc 0 T hT.le t)) := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have hi : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    simpa only [projIcc_of_mem hT.le hi] using
      ((hd t hi).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  refine ⟨timeOpH1 A hW, ?_⟩
  intro u
  refine ⟨?_, ?_, ?_⟩
  · simpa only [A, projIcc_of_mem hT.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)] using
      timeOpH1_initial A hW u
  · intro t ht
    simpa only [A, projIcc_of_mem hT.le ht] using timeOpH1_toFun A hW u ht
  · filter_upwards [timeOpH1_deriv_ae A hW u, hda] with t ht hdt
    rw [ht, hdt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual smooth compact weights transport native time-H1 tests and mass duals. -/
theorem exists_native_weighted_time_actions (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    {T : ℝ} (hT : 0 < T) (hab : Icc (0 : ℝ) T ⊆ J) :
    let θ := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
    ∃ A B C D : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B, ∃ hC : 0 ≤ C, ∃ hD : 0 ≤ D,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ A,
    ∃ hb : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y)) x)
        (gradFun g (fun y => φ (t, y)) x)) ≤ B,
    ∃ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |θ (t, x)| ≤ C,
    ∃ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => θ (t, y)) x)
        (gradFun g (fun y => θ (t, y)) x)) ≤ D,
    let W := fun t : Icc (0 : ℝ) T => vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB
      (ha t) (hb t)
    let V := fun t : Icc (0 : ℝ) T => vectorH1Mul g (fun x => θ (t, x)) (hd t) C D hC hD
      (hc t) (hdg t)
    let pt := projIcc 0 T hT.le
    ∃ TW : timeH1 (TensorH1Compl g 1 0) T →L[ℝ] timeH1 (TensorH1Compl g 1 0) T,
    ∃ TD : timeH1 (TensorH1Compl g 1 0 →L[ℝ] ℝ) T →L[ℝ]
      timeH1 (TensorH1Compl g 1 0 →L[ℝ] ℝ) T,
    (∀ u, (TW u).initial = W ⟨0, le_rfl, hT.le⟩ u.initial ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T), (TW u).toFun t = W ⟨t, ht⟩ (u.toFun t)) ∧
      (TW u).deriv =ᵐ[timeMeasure T]
        (fun t => V (pt t) (u.toFun t) + W (pt t) (u.deriv t))) ∧
    ∀ p, (TD p).initial = p.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T),
        (TD p).toFun t = (p.toFun t).comp (W ⟨t, ht⟩)) ∧
      (TD p).deriv =ᵐ[timeMeasure T]
        (fun t => (p.toFun t).comp (V (pt t)) + (p.deriv t).comp (W (pt t))) := by
  intro θ
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hs, hd, ha, hb, hc, hdg,
    _, _, _, _, _, hder, hC1⟩ := exists_vectorH1Weight_time_calculus g hJ hφ hK hsupp hT hab
  let W := fun t : Icc (0 : ℝ) T => vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB
    (ha t) (hb t)
  let V := fun t : Icc (0 : ℝ) T => vectorH1Mul g (fun x => θ (t, x)) (hd t) C D hC hD
    (hc t) (hdg t)
  obtain ⟨TW, hTW⟩ := time_action hT W V hC1 hder
  let DMap := (ContinuousLinearMap.compL ℝ (TensorH1Compl g 1 0)
    (TensorH1Compl g 1 0) ℝ).flip
  have hDC1 : ContDiffOn ℝ 1 (fun r => DMap (W (projIcc 0 T hT.le r)))
      (Icc (0 : ℝ) T) := DMap.contDiff.comp_contDiffOn hC1
  have hDder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun r => DMap (W (projIcc 0 T hT.le r))) (DMap (V ⟨t, ht⟩))
        (Icc 0 T) t := DMap.hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)
  obtain ⟨TD, hTD⟩ := time_action hT (fun t => DMap (W t)) (fun t => DMap (V t)) hDC1 hDder
  exact ⟨A, B, C, D, hA, hB, hC, hD, hs, hd, ha, hb, hc, hdg, TW, TD, hTW, hTD⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
