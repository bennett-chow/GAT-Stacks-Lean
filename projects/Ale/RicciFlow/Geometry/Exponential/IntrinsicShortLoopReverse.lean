/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopLaws
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import RicciFlow.Geometry.Exponential.IntrinsicRadialLength

/-! # Exact reversal of intrinsic short loops

Reversal is constructed from the actual endpoint velocity of the complete
geodesic. Uniqueness of the geodesic initial-value problem gives an equality
for all real times, and preservation of speed gives equal launch norms.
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

/-- Every intrinsic radial loop has a reversed radial loop of exactly the same
length. The equality concerns the actual geodesics at every real time. -/
theorem exists_intrinsicShortLoop_reverse
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (a : IntrinsicShortLoop g hEnorm p R) :
    ∃ b : IntrinsicShortLoop g hEnorm p R, ‖(b : E)‖ = ‖(a : E)‖ ∧
      ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (b : E)) =
        intrinsicFramedExp g hEnorm p ((1 - t) • (a : E)) := by
  let δ : ℝ → M := fun t => intrinsicGeodesic g hEnorm p (normalFrame g p a) (1 - t)
  have hδ : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ :=
    (intrinsicGeodesic_contMDiff g hEnorm p (normalFrame g p a)).comp
      ((show ContDiff ℝ ∞ (fun t : ℝ => 1 - t) by fun_prop).contMDiff)
  have hδ0 : δ 0 = p := by
    calc
      δ 0 = intrinsicFramedExp g hEnorm p (a : E) := by
        simpa only [δ, sub_zero, one_smul] using
          (intrinsicFramedExp_smul g hEnorm p (a : E) 1).symm
      _ = p := a.property.2
  have hδgeo : Geodesic.IsGeodesic (I := I) g δ := by
    have hh := Geodesic.isGeodesicOn_comp_affine (c := (-1 : ℝ)) (d := 1)
      ((intrinsicGeodesic_isGeodesic g hEnorm p (normalFrame g p a)).isGeodesicOn univ)
    intro t
    simpa only [δ, neg_one_mul, sub_eq_add_neg, add_comm] using hh t (mem_univ _)
  let v : TangentSpace I p := (mfderiv 𝓘(ℝ, ℝ) I δ 0 1 : E)
  let b₀ : E := (normalFrame g p).symm v
  have hgeoeq : intrinsicGeodesic g hEnorm p (normalFrame g p b₀) = δ := by
    apply isGeodesic_eq_of_initial g
      (intrinsicGeodesic_isGeodesic g hEnorm p (normalFrame g p b₀)) hδgeo
      (intrinsicGeodesic_contMDiff g hEnorm p (normalFrame g p b₀)).continuous hδ.continuous
    · rw [intrinsicGeodesic_zero, hδ0]
    · rw [intrinsicGeodesic_mfderiv_zero]
      exact (normalFrame g p).apply_symm_apply v
  have hnorm : ‖b₀‖ = ‖(a : E)‖ := by
    have hs := intrinsicRadial_reverse_speedSq g hEnorm p (a : E) 0
    change g.inner (δ 0) v v = ‖(a : E)‖ ^ 2 at hs
    rw [hδ0] at hs
    have hb : (normalFrame g p) b₀ = v := (normalFrame g p).apply_symm_apply v
    rw [← hb, normalFrame_normSq] at hs
    nlinarith [norm_nonneg b₀, norm_nonneg (a : E)]
  have hrev (t : ℝ) : intrinsicFramedExp g hEnorm p (t • b₀) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (a : E)) := by
    rw [intrinsicFramedExp_smul, intrinsicFramedExp_smul, hgeoeq]
  have hbp : intrinsicFramedExp g hEnorm p b₀ = p := by
    have hh := hrev 1
    simp only [one_smul, sub_self, zero_smul] at hh
    exact hh.trans (intrinsicFrame_zero g hEnorm p)
  exact ⟨⟨b₀, hnorm.trans_lt a.property.1, hbp⟩, hnorm, hrev⟩

/-- The deck map of a loop takes the radial path of its exact reverse to the
reversed original radial path, throughout the closed parameter interval. -/
theorem intrinsicShortLoopDeck_reverse_path
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hrev : ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (b : E)) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (a : E)))
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      intrinsicShortLoopDeck g hEnorm p hloc a (t • (b : E)) = (1 - t) • (a : E) := by
  let F := intrinsicFramedExp g hEnorm p
  let D := intrinsicShortLoopDeck g hEnorm p hloc a
  let γ : ℝ → M := fun t => F (t • (b : E))
  have hscale (v : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hbudget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(a : E)‖ + ‖t • (b : E)‖ < R := by linarith [hscale (b : E) t ht]
  have hD : isLiftOn F γ (Metric.ball (0 : E) R) (a : E) 0 1
      (fun t : ℝ => D (t • (b : E))) := by
    refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · have hd := (intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a).contMDiffOn
      apply hd.continuousOn.comp (by fun_prop)
      intro t ht
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [hbudget t ht]
    · simp only [zero_smul]
      exact intrinsicShortLoopDeck_zero g hEnorm p hloc a
    · simp only [Metric.mem_ball, dist_zero_right]
      exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a
        (hbudget t ht)).trans_lt (hbudget t ht)
    · exact intrinsicShortLoopDeck_proj g hEnorm p hloc a (hbudget t ht)
  have hr : isLiftOn F γ (Metric.ball (0 : E) R) (a : E) 0 1
      (fun t : ℝ => (1 - t) • (a : E)) := by
    refine ⟨by fun_prop, by simp, fun t ht => ⟨?_, (hrev t).symm⟩⟩
    simp only [Metric.mem_ball, dist_zero_right]
    exact (hscale (a : E) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_lt
      a.property.1
  exact hD.eqOn zero_le_one Metric.isOpen_ball hloc hr

/-- A loop shorter than half the controlled radius has an actual two-sided
inverse of equal length, whose radial geodesic is exactly the reversed loop. -/
theorem exists_intrinsicShortLoop_inverse_eq_norm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (a : IntrinsicShortLoop g hEnorm p R) (ha : 2 * ‖(a : E)‖ < R) :
    ∃ b : IntrinsicShortLoop g hEnorm p R, ‖(b : E)‖ = ‖(a : E)‖ ∧
      (∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (b : E)) =
        intrinsicFramedExp g hEnorm p ((1 - t) • (a : E))) ∧
      intrinsicShortLoopDeck g hEnorm p hloc a b = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc b a = 0 := by
  obtain ⟨b, hb, hrev⟩ := exists_intrinsicShortLoop_reverse g hEnorm p a
  have hab : ‖(a : E)‖ + ‖(b : E)‖ < R := by rw [hb]; linarith
  have hrev' (t : ℝ) : intrinsicFramedExp g hEnorm p (t • (a : E)) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (b : E)) := by
    simpa only [sub_sub_cancel] using (hrev (1 - t)).symm
  refine ⟨b, hb, hrev, ?_, ?_⟩
  · simpa only [one_smul, sub_self, zero_smul] using
      intrinsicShortLoopDeck_reverse_path g hEnorm p hloc a b hrev hab 1
        (right_mem_Icc.mpr zero_le_one)
  · simpa only [one_smul, sub_self, zero_smul] using
      intrinsicShortLoopDeck_reverse_path g hEnorm p hloc b a hrev'
        (by linarith) 1 (right_mem_Icc.mpr zero_le_one)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
