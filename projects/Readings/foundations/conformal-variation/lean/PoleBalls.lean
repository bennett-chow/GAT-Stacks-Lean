/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallImage
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.ClosedBallImage
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Identifying metric balls of the same radius

Use a fixed chart on the model cap. The framed exponential may differ from the
chosen identification by an orthogonal map. The comparison is local on a fixed
ball of velocities. Completeness of the extension supplies minimizing segments.
See Morgan and Tian, arXiv:math/0607607v2, Definition 2.16 and the last
assertion of Theorem 13.2. The passage from the fitted formula to the
derivative estimates by differentiating the geodesic ODE, and the pullback
of the metric estimates, are written arguments. The ODE error estimate
and first exit argument here work in any real normed space.
-/

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace RicciFlow.Poincare.PoleBalls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- BEGIN READER scale
theorem scale {c L r : ℝ} (hc : 0 < c) (h : c < 1) (hL : 0 < L) :
    (Real.sqrt c * r < L ↔ r < L / Real.sqrt c) ∧ L < L / Real.sqrt c := by
  have hu : Real.sqrt c < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hc), lt_div_iff₀ (Real.sqrt_pos.mpr hc), mul_comm r]
  exact ⟨Iff.rfl, mul_lt_of_lt_one_right hL hu⟩
-- END READER scale

-- BEGIN READER exit
theorem exit {D L a b c₀ : ℝ} (hD : L < c₀ * D) (hc : 0 ≤ c₀)
    (hd : D ≤ a) (h : c₀ * a ≤ b) : L < b := by
  exact hD.trans_le ((mul_le_mul_of_nonneg_left hd hc).trans h)
-- END READER exit

-- BEGIN READER evolution
theorem evolution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z Z' : ℝ → V} {a b K T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (hT : T ≤ 1) (hc : ContinuousOn Z (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (h0 : ‖Z 0‖ ≤ a) (he : ∀ t ∈ Ico 0 T, ‖Z' t‖ ≤ K * ‖Z t‖ + b)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖Z t‖ ≤ (a + b) * Real.exp K := by
  have hK' : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc hd h0 he t ht
  rw [sub_zero] at hg
  refine hg.trans ((gronwallBound_mono ha hb hK'.le (ht.2.trans hT)).trans ?_)
  simp only [gronwallBound_of_K_ne_0 hK'.ne', mul_one, add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
    (div_nonneg hb hK'.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_self hb hK) (Real.exp_pos _).le))
-- END READER evolution

-- BEGIN READER tube
theorem tube {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z Z' : ℝ → V} {a b K ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (hsmall : (a + b) * Real.exp K < ρ) (hc : ContinuousOn Z (Icc 0 1))
    (hd : ∀ t ∈ Ico 0 1, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (h0 : ‖Z 0‖ ≤ a) (he : ∀ t ∈ Ico 0 1, ‖Z t‖ < ρ → ‖Z' t‖ ≤ K * ‖Z t‖ + b)
    {t : ℝ} (ht : t ∈ Icc 0 1) : ‖Z t‖ ≤ (a + b) * Real.exp K := by
  have aux (T : ℝ) (hT : T ∈ Icc (0 : ℝ) 1) (h : ∀ s ∈ Ico (0 : ℝ) T, ‖Z s‖ < ρ) :
      ‖Z T‖ ≤ (a + b) * Real.exp K :=
    evolution ha hb hK hT.2 (hc.mono (Icc_subset_Icc_right hT.2))
      (fun s h' => hd s ⟨h'.1, h'.2.trans_le hT.2⟩) h0
      (fun s h' => he s ⟨h'.1, h'.2.trans_le hT.2⟩ (h s h')) ⟨hT.1, le_rfl⟩
  apply aux t ht
  by_contra! h
  obtain ⟨s, hs', hρ⟩ := h
  have compact : IsCompact {s ∈ Icc (0 : ℝ) 1 | ρ ≤ ‖Z s‖} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hc.norm)
      (fun _ hh => hh.1)
  obtain ⟨T, ⟨hT, hlarge⟩, hmin⟩ := compact.exists_isLeast
    ⟨s, ⟨hs'.1, hs'.2.le.trans ht.2⟩, hρ⟩
  apply hlarge.not_gt
  refine (aux T hT ?_).trans_lt hsmall
  intro r hr
  exact lt_of_not_ge fun hbad =>
    hr.2.not_ge (hmin ⟨⟨hr.1, hr.2.le.trans hT.2⟩, hbad⟩)
-- END READER tube

-- BEGIN READER orders
theorem orders {X : Type*} (U : Set X) (hU : U.Nonempty) (u : X → ℕ → ℝ)
    {k : ℕ} {e ε : ℝ} (hb : (k + 1 : ℝ) * e ^ 2 < ε ^ 2)
    (h : ∀ x ∈ U, ∀ i ≤ k, |u x i| ≤ e) :
    (⨆ x : U, ∑ i ∈ Finset.range (k + 1), u x i ^ 2) < ε ^ 2 := by
  have : Nonempty U := hU.to_subtype
  refine lt_of_le_of_lt (ciSup_le (fun x => ?_)) hb
  calc
    _ ≤ ∑ _i ∈ Finset.range (k + 1), e ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h x x.property i (Nat.le_of_lt_succ
        (Finset.mem_range.mp hi))) 2
    _ = _ := by simp
-- END READER orders


-- BEGIN READER segment
theorem segment (F : E → E) (Q : E ≃ₗᵢ[ℝ] E) {R ε : ℝ}
    (hd : ∀ v ∈ Metric.ball (0 : E) R, DifferentiableAt ℝ F v)
    (he : ∀ v ∈ Metric.ball (0 : E) R,
      ‖fderiv ℝ F v - Q.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ε)
    {x y : E} (hx : x ∈ Metric.ball (0 : E) R) (hy : y ∈ Metric.ball (0 : E) R) :
    (1 - ε) * ‖y - x‖ ≤ ‖F y - F x‖ := by
  have h := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le' hd he hx hy
  have h₁ := norm_sub_norm_le (Q (y - x)) (F y - F x)
  rw [Q.norm_map, norm_sub_rev (Q (y - x))] at h₁
  change ‖F y - F x - Q (y - x)‖ ≤ ε * ‖y - x‖ at h
  linarith
-- END READER segment

-- BEGIN READER no_overlap
theorem no_overlap (F : E → E) (Q : E ≃ₗᵢ[ℝ] E) {R ε : ℝ} (hε : ε < 1)
    (hd : ∀ v ∈ Metric.ball (0 : E) R, DifferentiableAt ℝ F v)
    (he : ∀ v ∈ Metric.ball (0 : E) R,
      ‖fderiv ℝ F v - Q.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ε) :
    InjOn F (Metric.ball (0 : E) R) := by
  intro x hx y hy heq
  have h := segment F Q hd he hx hy
  rw [heq, sub_self, norm_zero] at h
  by_contra hn
  exact (mul_pos (sub_pos.mpr hε) (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn)))).not_ge h
-- END READER no_overlap

-- BEGIN READER linear
theorem linear (L : E →L[ℝ] E) (Q : E ≃ₗᵢ[ℝ] E) {ε : ℝ} (hε : ε < 1)
    (he : ‖L - Q.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ε) :
    Function.Injective L := by
  have low (x : E) : (1 - ε) * ‖x‖ ≤ ‖L x‖ := by
    have h := ((L - Q.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg x))
    change ‖L x - Q x‖ ≤ ε * ‖x‖ at h
    have h₁ := norm_sub_norm_le (Q x) (L x)
    rw [Q.norm_map, norm_sub_rev] at h₁
    linarith
  intro x y heq
  have h := low (x - y)
  rw [map_sub, heq, sub_self, norm_zero] at h
  by_contra hn
  exact (mul_pos (sub_pos.mpr hε) (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge h
-- END READER linear

-- BEGIN READER invertible
theorem invertible [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (h : Function.Injective L) :
    L.IsInvertible := by
  have hs : Function.Surjective L := LinearMap.surjective_of_injective h
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr hs), rfl⟩
-- END READER invertible

-- BEGIN READER rotate
theorem rotate (Q : E ≃ₗᵢ[ℝ] E) (r : ℝ) :
    Q.symm '' Metric.ball (0 : E) r = Metric.ball 0 r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [Metric.mem_ball, dist_zero_right, Q.symm.norm_map] using hy
  · intro hx
    exact ⟨Q x, by simpa only [Metric.mem_ball, dist_zero_right, Q.norm_map] using hx,
      Q.symm_apply_apply _⟩
-- END READER rotate

variable {H K M N : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]

-- BEGIN READER align
theorem align (Ψ : PartialDiffeomorph 𝓘(ℝ, E) J E N ∞) (Q : E ≃ₗᵢ[ℝ] E)
    {R : ℝ} (hs : Ψ.source = Metric.ball (0 : E) R) :
    ∃ A : PartialDiffeomorph 𝓘(ℝ, E) J E N ∞,
      A.source = Metric.ball (0 : E) R ∧ A.target = Ψ.target ∧
      (∀ v, A v = Ψ (Q.symm v)) ∧
      ∀ r : ℝ, A '' Metric.ball (0 : E) r = Ψ '' Metric.ball (0 : E) r := by
  let D := Q.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph
  refine ⟨D.trans Ψ, ?_, ?_, fun _ => rfl, fun r => ?_⟩
  · ext v
    change (v ∈ (univ : Set E) ∧ Q.symm v ∈ Ψ.source) ↔ _
    simp [hs]
  · ext y
    change (y ∈ Ψ.target ∧ Ψ.symm y ∈ (univ : Set E)) ↔ _
    simp only [mem_univ, and_true]
  · change (Ψ ∘ Q.symm) '' _ = _
    rw [image_comp, rotate]
-- END READER align

-- BEGIN READER identify
theorem identify (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (A : PartialDiffeomorph 𝓘(ℝ, E) J E N ∞) (hs : Φ.source = A.source) :
    ∃ P : PartialDiffeomorph I J M N ∞,
      P.source = Φ.target ∧ P.target = A.target ∧
      (∀ v ∈ Φ.source, P (Φ v) = A v) ∧
      ∀ S ⊆ Φ.source, P '' (Φ '' S) = A '' S := by
  have h (v : E) (hv : v ∈ Φ.source) : (Φ.symm.trans A) (Φ v) = A v :=
    congrArg A (Φ.toPartialEquiv.left_inv hv)
  refine ⟨Φ.symm.trans A, ?_, ?_, h, fun S hS => ?_⟩
  · ext x
    change (x ∈ Φ.target ∧ Φ.symm x ∈ A.source) ↔ _
    exact ⟨And.left, fun hx => ⟨hx, hs ▸ Φ.toPartialEquiv.map_target hx⟩⟩
  · ext x
    change (x ∈ A.target ∧ A.symm x ∈ Φ.source) ↔ _
    exact ⟨And.left, fun hx => ⟨hx, hs.symm ▸ A.toPartialEquiv.map_target hx⟩⟩
  · rw [image_image]
    exact image_congr (fun v hv => h v (hS hv))
-- END READER identify

section
variable [PseudoEMetricSpace M] [PseudoEMetricSpace N]

-- BEGIN READER nested
theorem nested (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) J E N ∞) (Q : E ≃ₗᵢ[ℝ] E)
    {p : M} {q : N} {R : ℝ} (hs : Φ.source = Metric.ball (0 : E) R)
    (ht : Ψ.source = Metric.ball (0 : E) R)
    (hm : ∀ r ≤ R, Φ '' Metric.ball (0 : E) r = Metric.eball p (ENNReal.ofReal r))
    (hn : ∀ r ≤ R, Ψ '' Metric.ball (0 : E) r = Metric.eball q (ENNReal.ofReal r)) :
    ∃ P : PartialDiffeomorph I J M N ∞,
      P.source = Metric.eball p (ENNReal.ofReal R) ∧
      P.target = Metric.eball q (ENNReal.ofReal R) ∧
      (∀ v ∈ Metric.ball (0 : E) R, P (Φ v) = Ψ (Q.symm v)) ∧
      ∀ r ≤ R, P '' Metric.eball p (ENNReal.ofReal r) = Metric.eball q (ENNReal.ofReal r) := by
  obtain ⟨A, ha, ht', hv, him⟩ := align Ψ Q ht
  obtain ⟨P, hp, hp', hval, hall⟩ := identify Φ A (hs.trans ha.symm)
  refine ⟨P, ?_, ?_, fun v h => (hval v (hs.symm ▸ h)).trans (hv v), fun r hr => ?_⟩
  · rw [hp, ← hm R le_rfl, ← hs]
    exact Φ.toPartialEquiv.image_source_eq_target.symm
  · rw [hp', ht', ← hn R le_rfl, ← ht]
    exact Ψ.toPartialEquiv.image_source_eq_target.symm
  · rw [← hm r hr, hall _ (hs.symm ▸ Metric.ball_subset_ball hr), him, hn r hr]
-- END READER nested

end

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

-- BEGIN READER local_chart
theorem local_chart (f : E → M) (coords : M → E) (Q : E ≃ₗᵢ[ℝ] E)
    {R ε : ℝ} (hε : ε < 1) (hf : ContMDiff 𝓘(ℝ, E) I ∞ f)
    (hc : ∀ x ∈ Metric.ball (0 : E) R, MDifferentiableAt I 𝓘(ℝ, E) coords (f x))
    (he : ∀ x ∈ Metric.ball (0 : E) R, ‖fderiv ℝ (coords ∘ f) x -
        Q.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ε) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ f (Metric.ball (0 : E) R) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply hf.contMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv Metric.isOpen_ball
    (by norm_num)
  intro x hx
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I f x
  suffices Function.Injective D from invertible D this
  have hi := linear _ Q hε (he x hx)
  have hn := mfderiv_comp x (hc x hx) (hf.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hn
  intro v w eq
  apply hi
  refine (DFunLike.congr_fun hn v).trans (Eq.trans ?_ (DFunLike.congr_fun hn w).symm)
  exact congrArg (mfderiv I 𝓘(ℝ, E) coords (f x)) eq
-- END READER local_chart

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

-- BEGIN READER exact_ball
theorem exact_ball (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (p : M) (coords : M → E) (Q : E ≃ₗᵢ[ℝ] E) {R ε : ℝ} (hε : ε < 1)
    (hc : ∀ v ∈ Metric.ball (0 : E) R, MDifferentiableAt I 𝓘(ℝ, E) coords
      (intrinsicFramedExp g hg p v))
    (he : ∀ v ∈ Metric.ball (0 : E) R,
      ‖fderiv ℝ (coords ∘ intrinsicFramedExp g hg p) v -
        Q.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ε) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) R ∧
      Φ.target = Metric.eball p (ENNReal.ofReal R) ∧
      EqOn Φ (intrinsicFramedExp g hg p) (Metric.ball (0 : E) R) ∧
      ∀ r ≤ R, Φ '' Metric.ball (0 : E) r = Metric.eball p (ENNReal.ofReal r) := by
  have hs := intrinsicFrame_smooth g hg p
  have hloc := local_chart _ coords Q hε hs hc he
  have hd (v : E) (hv : v ∈ Metric.ball (0 : E) R) :
      DifferentiableAt ℝ (coords ∘ intrinsicFramedExp g hg p) v :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((hc v hv).comp v (hs.contMDiffAt.mdifferentiableAt (by simp)))
  have hi := no_overlap _ Q hε hd he
  obtain ⟨c⟩ := exists_intrinsic_ball_chart g hg p hloc
    (fun _ hx _ hy heq => hi hx hy (congrArg coords heq))
  exact ⟨c.hom, c.source_eq, c.target_eq.trans (intrinsicFramedExp_image_ball g hg p),
    c.hom_eq, fun _ hr => c.image_ball g hg p hr⟩
-- END READER exact_ball

-- BEGIN READER radial
theorem radial (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (p : M) {R : ℝ} (hi : InjOn (intrinsicFramedExp g hg p) (Metric.ball (0 : E) R))
    {v : E} (hv : v ∈ Metric.ball (0 : E) R) :
    edist p (intrinsicFramedExp g hg p v) = ENNReal.ofReal ‖v‖ := by
  apply le_antisymm
  · rw [IsRiemannianManifold.out (I := I)]
    have h : intrinsicFramedExp g hg p v ∈
        intrinsicFramedExp g hg p '' Metric.closedBall (0 : E) ‖v‖ :=
      ⟨v, by simp, rfl⟩
    rw [intrinsicFramedExp_image_closedBall g hg p (norm_nonneg v)] at h
    exact h
  · by_contra! h
    rw [edist_comm] at h
    have hm : intrinsicFramedExp g hg p v ∈ Metric.eball p (ENNReal.ofReal ‖v‖) := h
    rw [← intrinsicFramedExp_image_ball g hg p] at hm
    obtain ⟨w, hw, heq⟩ := hm
    have hn : ‖v‖ < R := by simpa using hv
    have hwv := hi (Metric.ball_subset_ball hn.le hw) hv heq
    simp [hwv] at hw
-- END READER radial

end RicciFlow.Poincare.PoleBalls
