/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ExponentialInverseBound
import RicciFlow.Geometry.LieGroup.TrivializedDifferentialComp
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Quantitative continuation through the Lie-group exponential

The actual inverse differential estimate controls displacement of every partial
lift. A compact fence then produces a full lift from any prescribed initial
logarithm. No injectivity or covering property of the exponential is assumed.
The speed is measured by its actual left logarithmic differential in the given
model norm.
-/

noncomputable section
open DifferentialGeometry Filter Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Every actual exponential lift in the small ball has displacement at most
twice the integral of a bound for the actual left logarithmic speed. Only
interior derivatives are used, so the input path need be C¹ only on the closed
interval. -/
theorem exp_lift_displacement_le_integral
    {γ : ℝ → G} {η : ℝ → E} {v : ℝ → ℝ} {a b r : ℝ} {x₀ : E}
    (hab : a ≤ b) (hr : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 4)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hv : IntervalIntegrable v volume a b)
    (hspeed : ∀ t ∈ Ioo a b,
      ‖leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) γ t 1‖ ≤ v t)
    (hη : isLiftOn (fun y : E => exp (I := I) (G := G) y) γ
      (Metric.ball (0 : E) r) x₀ a b η) :
    ‖η b - x₀‖ ≤ 2 * ∫ t in a..b, v t := by
  have hηc := hη.contDiffOn (isLocalDiffeomorphOn_exp_ball hr) hγ
  have hηd (t : ℝ) (ht : t ∈ Ioo a b) : DifferentiableAt ℝ η t :=
    ((hηc t ⟨ht.1.le, ht.2.le⟩).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by norm_num)
  have hbound (t : ℝ) (ht : t ∈ Ioo a b) : ‖deriv η t‖ ≤ 2 * v t := by
    have heq : (fun y : ℝ => exp (I := I) (G := G) (η y)) =ᶠ[𝓝 t] γ := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact (hη.2.2 s hs).2
    have hdiff : leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ))
        (fun y : ℝ => exp (I := I) (G := G) (η y)) t =
        leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) γ t := by
      exact congrArg₂ (fun (A : E →L[ℝ] E) (B : ℝ →L[ℝ] E) => A.comp B)
        (congrArg (fun z : G => (show E →L[ℝ] E from
          (leftTranslateTangentEquiv (I := I) z).symm.toContinuousLinearMap))
          heq.eq_of_nhds) heq.mfderiv_eq
    have hchain := leftTrivializedDifferential_comp (I := I) (J := 𝓘(ℝ, ℝ))
      (J' := 𝓘(ℝ, E))
      ((contMDiff_exp (I := I) (G := G)).mdifferentiableAt (x := η t) (by simp))
      (hηd t ht).mdifferentiableAt
    have heval := congrArg (fun T => T (1 : ℝ)) (hchain.symm.trans hdiff)
    simp only [mfderiv_eq_fderiv] at heval
    let T : E →L[ℝ] E := leftTrivializedDifferential (I := I)
      (J := 𝓘(ℝ, E)) (fun y : E => exp (I := I) (G := G) y) (η t)
    change T (deriv η t) =
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) γ t 1 at heval
    have hx : ‖tangentBracket (I := I) (G := G)‖ * ‖η t‖ ≤ 1 / 4 := by
      apply le_trans _ hr
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right]
          using (hη.2.2 t ⟨ht.1.le, ht.2.le⟩).1)) (norm_nonneg _)
    obtain ⟨hinv, hnorm⟩ := exp_leftTrivializedDifferential_inverse_bound
      (I := I) (G := G) (η t) hx
    obtain ⟨e, he⟩ := hinv
    have hleft : T.inverse (T (deriv η t)) = deriv η t := by
      dsimp only [T]
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply _
    calc
      ‖deriv η t‖ = ‖T.inverse (T (deriv η t))‖ := congrArg norm hleft.symm
      _ ≤ ‖T.inverse‖ * ‖T (deriv η t)‖ := T.inverse.le_opNorm _
      _ ≤ 2 * v t := mul_le_mul hnorm (by rw [heval]; exact hspeed t ht)
        (norm_nonneg _) (by norm_num)
  have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hab hη.continuousOn
    (fun t ht => (hηd t ht).differentiableWithinAt)
    (Filter.Eventually.of_forall hbound) (hv.const_mul 2)
  simpa only [hη.2.1, intervalIntegral.integral_const_mul] using hh

/-- A path shorter than the available exponential radius has an actual full
lift from the specified initial logarithm. The returned lift has a bound at
every intermediate time, measured from that same initial point. -/
theorem exists_exp_lift_of_integral_lt
    {γ : ℝ → G} {v : ℝ → ℝ} {a b r : ℝ} {x₀ : E}
    (hab : a ≤ b) (hr : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 4)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hv : IntervalIntegrable v volume a b)
    (hv0 : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hspeed : ∀ t ∈ Ioo a b,
      ‖leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) γ t 1‖ ≤ v t)
    (hstart : exp (I := I) (G := G) x₀ = γ a)
    (hlen : ‖x₀‖ + 2 * (∫ t in a..b, v t) < r) :
    ∃ η : ℝ → E,
      isLiftOn (fun y : E => exp (I := I) (G := G) y) γ
        (Metric.ball (0 : E) r) x₀ a b η ∧
      ContDiffOn ℝ 1 η (Icc a b) ∧
      ∀ t ∈ Icc a b, ‖η t - x₀‖ ≤ 2 * ∫ s in a..t, v s := by
  let ell := ‖x₀‖ + 2 * (∫ t in a..b, v t)
  have hloc := isLocalDiffeomorphOn_exp_ball (I := I) (G := G) hr
  have hvnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] v :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hv0 t ⟨ht.1.le, ht.2⟩)
  have hint : 0 ≤ ∫ t in a..b, v t :=
    intervalIntegral.integral_nonneg_of_ae_restrict hab
      ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => hv0 t ht))
  have hx : x₀ ∈ Metric.ball (0 : E) r := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hprefix {t : ℝ} (ht : t ∈ Icc a b) {η : ℝ → E}
      (hη : isLiftOn (fun y : E => exp (I := I) (G := G) y) γ
        (Metric.ball (0 : E) r) x₀ a t η) :
      ‖η t - x₀‖ ≤ 2 * ∫ s in a..t, v s := by
    apply exp_lift_displacement_le_integral ht.1 hr
      (hγ.mono (Icc_subset_Icc le_rfl ht.2))
      (hv.mono_set (by simpa only [uIcc_of_le hab, uIcc_of_le ht.1]
        using (Icc_subset_Icc le_rfl ht.2 : Icc a t ⊆ Icc a b))) _ hη
    exact fun s hs => hspeed s ⟨hs.1, hs.2.trans_le ht.2⟩
  obtain ⟨η, hη⟩ := isLiftOn.exists_of_compact hab Metric.isOpen_ball hloc
    hγ.continuousOn hx hstart (isCompact_closedBall (0 : E) ell)
    (show Metric.closedBall (0 : E) ell ⊆ Metric.ball (0 : E) r from fun z hz => by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (show ‖z‖ ≤ ell by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hz).trans_lt hlen)
    (fun {t} ht {η} hη => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hp := hprefix ht hη
      have hm := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hvnonneg hv
      have hn := norm_le_norm_sub_add (η t) x₀
      dsimp only [ell]
      linarith)
  refine ⟨η, hη, hη.contDiffOn hloc hγ, ?_⟩
  intro t ht
  exact hprefix ht ⟨hη.continuousOn.mono (Icc_subset_Icc le_rfl ht.2), hη.2.1,
    fun s hs => hη.2.2 s ⟨hs.1, hs.2.trans ht.2⟩⟩

end LieGroup
