/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.GaussLemma
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift

/-! # Short path lifting for the intrinsic framed exponential

Gauss' lemma bounds radial escape of a lift starting at any vector. The pinned
compact-fence lifting theorem then produces the complete lift within the
local-diffeomorphism ball. Global injectivity and a covering map are not needed.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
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

/-- Radial increase is bounded by the actual length of the projected path. -/
theorem intrinsicLift_norm_sub_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {η : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    ENNReal.ofReal (‖η b‖ - ‖η a‖) ≤
      Manifold.pathELength I (intrinsicFramedExp g hEnorm p ∘ η) a b := by
  exact Manifold.norm_sub_le_pathELength_comp_of_radial_bound
    g.toContinuousRiemannianMetric hEnorm (intrinsicFramedExp g hEnorm p) hab hη
    (fun _ _ => ((intrinsicFrame_smooth g hEnorm p).of_le (by simp)).contMDiffAt)
    (fun t _ v => (le_abs_self _).trans (by
      simpa only [intrinsicFrameMetric_apply] using!
        intrinsicFrame_radial_le g hEnorm p (η t) v))

/-- Every sufficiently short path has a full intrinsic exponential lift from
the prescribed initial vector. The same lift satisfies the sharp radial fence. -/
theorem exists_isLiftOn_intrinsicFramedExp
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {γ : ℝ → M} {a b R : ℝ} {z₀ : E} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hstart : intrinsicFramedExp g hEnorm p z₀ = γ a)
    (hlen : Manifold.pathELength I γ a b < ENNReal.ofReal (R - ‖z₀‖))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    ∃ η : ℝ → E,
      isLiftOn (intrinsicFramedExp g hEnorm p) γ (Metric.ball (0 : E) R) z₀ a b η ∧
      ContDiffOn ℝ 1 η (Icc a b) ∧
      ∀ t ∈ Icc a b, ‖η t‖ ≤ ‖z₀‖ + (Manifold.pathELength I γ a t).toReal := by
  let ell := ‖z₀‖ + (Manifold.pathELength I γ a b).toReal
  have hfin : Manifold.pathELength I γ a b ≠ ⊤ := hlen.ne_top
  have hellR : ell < R := by
    have := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hlen
    dsimp only [ell]
    linarith
  have hz : z₀ ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_lt hellR
  have hrad {t : ℝ} (ht : t ∈ Icc a b) {η : ℝ → E}
      (hη : isLiftOn (intrinsicFramedExp g hEnorm p) γ
        (Metric.ball (0 : E) R) z₀ a t η) :
      ‖η t‖ ≤ ‖z₀‖ + (Manifold.pathELength I γ a t).toReal := by
    have hmono : Manifold.pathELength I γ a t ≤ Manifold.pathELength I γ a b :=
      Manifold.pathELength_mono le_rfl ht.2
    have hfin' : Manifold.pathELength I γ a t ≠ ⊤ := ne_top_of_le_ne_top hfin hmono
    have h := intrinsicLift_norm_sub_le g hEnorm p ht.1
      (hη.contDiffOn hloc (hγ.mono (Icc_subset_Icc le_rfl ht.2)))
    have heq : Manifold.pathELength I (intrinsicFramedExp g hEnorm p ∘ η) a t =
        Manifold.pathELength I γ a t :=
      Manifold.pathELength_congr (fun s hs => (hη.2.2 s hs).2)
    rw [heq, hη.2.1] at h
    have hr := (ENNReal.ofReal_le_iff_le_toReal hfin').mp h
    linarith
  obtain ⟨η, hη⟩ := isLiftOn.exists_of_compact hab Metric.isOpen_ball hloc
    hγ.continuousOn hz hstart (isCompact_closedBall (0 : E) ell)
    (show Metric.closedBall (0 : E) ell ⊆ Metric.ball (0 : E) R from fun z hz => by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (show ‖z‖ ≤ ell by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hz).trans_lt hellR)
    (fun {t} ht {η} hη => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (hrad ht hη).trans (add_le_add le_rfl
        (ENNReal.toReal_mono hfin (Manifold.pathELength_mono le_rfl ht.2))))
  refine ⟨η, hη, hη.contDiffOn hloc hγ, ?_⟩
  intro t ht
  exact hrad ht ⟨hη.continuousOn.mono (Icc_subset_Icc le_rfl ht.2), hη.2.1,
    fun s hs => hη.2.2 s ⟨hs.1, hs.2.trans ht.2⟩⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
