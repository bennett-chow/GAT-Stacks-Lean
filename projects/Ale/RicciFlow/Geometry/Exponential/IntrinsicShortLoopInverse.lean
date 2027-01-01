/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopLaws
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

/-! # Actual inverses of sufficiently short loops

The inverse endpoint is produced by lifting the reversed actual radial
geodesic from zero. Uniqueness of lifts proves both inverse identities.
Only twice the original loop length must fit in the controlled ball.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A loop shorter than half the local-diffeomorphism radius has an actual
two-sided inverse endpoint of no greater length. The equations are the
underlying-vector forms of both partial products being the constant loop. -/
theorem exists_intrinsicShortLoop_inverse
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (a : IntrinsicShortLoop g hEnorm p R) (ha : 2 * ‖(a : E)‖ < R) :
    ∃ b : IntrinsicShortLoop g hEnorm p R, ‖(b : E)‖ ≤ ‖(a : E)‖ ∧
      intrinsicShortLoopDeck g hEnorm p hloc a b = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc b a = 0 := by
  let F := intrinsicFramedExp g hEnorm p
  let D := intrinsicShortLoopDeck g hEnorm p hloc
  let γ : ℝ → M := fun t => intrinsicGeodesic g hEnorm p (normalFrame g p a) (1 - t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (intrinsicGeodesic_contMDiff g hEnorm p (normalFrame g p a)).comp
      ((show ContDiff ℝ ∞ (fun t : ℝ => 1 - t) by fun_prop).contMDiff)
  have hlen : Manifold.pathELength I γ 0 1 = ENNReal.ofReal ‖(a : E)‖ :=
    pathELength_intrinsicRadial_reverse g hEnorm p a
  have hstart : F 0 = γ 0 := by
    calc
      F 0 = p := intrinsicFrame_zero g hEnorm p
      _ = F a := a.property.2.symm
      _ = γ 0 := by simpa only [γ, sub_zero, one_smul] using
        intrinsicFramedExp_smul g hEnorm p (a : E) 1
  obtain ⟨η, hη, _, hbound⟩ := exists_isLiftOn_intrinsicFramedExp g hEnorm p zero_le_one
    (hγ.of_le (by simp)).contMDiffOn hstart
    (show Manifold.pathELength I γ 0 1 < ENNReal.ofReal (R - ‖(0 : E)‖) by
      rw [hlen, norm_zero, sub_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr a.property.1) hloc
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖η t‖ ≤ ‖(a : E)‖ := by
    have hm : Manifold.pathELength I γ 0 t ≤ ENNReal.ofReal ‖(a : E)‖ := by
      rw [← hlen]
      exact Manifold.pathELength_mono le_rfl ht.2
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    have hz := hbound t ht
    simpa only [norm_zero, zero_add] using hz.trans (by simpa only [norm_zero, zero_add] using hh)
  have hp : F (η 1) = p := by
    have hh := (hη.2.2 1 (right_mem_Icc.mpr zero_le_one)).2
    simpa only [γ, sub_self, intrinsicGeodesic_zero] using hh
  let b : IntrinsicShortLoop g hEnorm p R :=
    ⟨η 1, (hb 1 (right_mem_Icc.mpr zero_le_one)).trans_lt a.property.1, hp⟩
  have hba : ‖(b : E)‖ ≤ ‖(a : E)‖ := hb 1 (right_mem_Icc.mpr zero_le_one)
  have hηa (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(a : E)‖ + ‖η t‖ < R := by
    linarith [hb t ht]
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • (a : E)‖ ≤ ‖(a : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have ht' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hDa : isLiftOn F γ (Metric.ball (0 : E) R) (a : E) 0 1 (D a ∘ η) := by
    refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · have hd := intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a
      apply hd.contMDiffOn.continuousOn.comp hη.continuousOn
      intro t ht
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [hηa t ht]
    · change D a (η 0) = a
      rw [hη.2.1]
      exact intrinsicShortLoopDeck_zero g hEnorm p hloc a
    · simp only [Function.comp_apply, Metric.mem_ball, dist_zero_right]
      exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a (hηa t ht)).trans_lt (hηa t ht)
    · exact (intrinsicShortLoopDeck_proj g hEnorm p hloc a (hηa t ht)).trans (hη.2.2 t ht).2
  have hrev : isLiftOn F γ (Metric.ball (0 : E) R) (a : E) 0 1
      (fun t : ℝ => (1 - t) • (a : E)) := by
    refine ⟨by fun_prop, by simp, fun t ht => ⟨?_, ?_⟩⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      exact (hr (1 - t) (ht' t ht)).trans_lt a.property.1
    · exact intrinsicFramedExp_smul g hEnorm p a (1 - t)
  have hab0 : D a b = 0 := by
    have hh := hDa.eqOn zero_le_one Metric.isOpen_ball hloc hrev
      (right_mem_Icc.mpr zero_le_one)
    simpa only [Function.comp_apply, sub_self, zero_smul] using hh
  let δ : ℝ → M := intrinsicGeodesic g hEnorm p (normalFrame g p a)
  have hbta (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(b : E)‖ + ‖t • (a : E)‖ < R := by
    linarith [hr t ht]
  have hDb : isLiftOn F δ (Metric.ball (0 : E) R) (b : E) 0 1
      (fun t : ℝ => D b (t • (a : E))) := by
    refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · have hd := intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc b
      apply hd.contMDiffOn.continuousOn.comp (by fun_prop)
      intro t ht
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [hbta t ht]
    · simp only [zero_smul]
      exact intrinsicShortLoopDeck_zero g hEnorm p hloc b
    · simp only [Metric.mem_ball, dist_zero_right]
      exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc b (hbta t ht)).trans_lt (hbta t ht)
    · exact (intrinsicShortLoopDeck_proj g hEnorm p hloc b (hbta t ht)).trans
        (intrinsicFramedExp_smul g hEnorm p a t)
  have hηrev : isLiftOn F δ (Metric.ball (0 : E) R) (b : E) 0 1
      (fun t : ℝ => η (1 - t)) := by
    refine ⟨hη.continuousOn.comp (by fun_prop) (fun t ht => ht' t ht), by simp [b],
      fun t ht => ⟨hη.mapsTo (ht' t ht), ?_⟩⟩
    have hh := (hη.2.2 (1 - t) (ht' t ht)).2
    simpa only [γ, sub_sub_cancel] using hh
  refine ⟨b, hba, hab0, ?_⟩
  have hh := hDb.eqOn zero_le_one Metric.isOpen_ball hloc hηrev
    (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul, sub_self, hη.2.1] using hh

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
