/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopDensity
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopDifference

/-! # Length-controlled subdivision of actual short loops

Radial subdivisions and actual loop density give nearby loop endpoints.
Actual right factors join successive endpoints. The resulting finite chain
has generators of length at most ten times the base radius, with every prefix
no longer than the original loop. No unrestricted word
product or fundamental-group identification is asserted.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature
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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem exists_segment_grid (a : E) {D : ℝ} (hD : 0 < D) :
    ∃ N : ℕ, 0 < N ∧ ∃ v : Fin (N + 1) → E,
      v 0 = 0 ∧ v (Fin.last N) = a ∧
      (∀ i, ‖v i‖ ≤ ‖a‖) ∧ (∀ i, ‖a - v i‖ = ‖a‖ - ‖v i‖) ∧
      ∀ i : Fin N, ‖v i.succ - v i.castSucc‖ ≤ D := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖a‖ / D)
  have hNreal : (0 : ℝ) < N := (div_nonneg (norm_nonneg a) hD.le).trans_lt hN
  have hNpos : 0 < N := by exact_mod_cast hNreal
  let v : Fin (N + 1) → E := fun i => ((i : ℕ) / (N : ℝ)) • a
  refine ⟨N, hNpos, v, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [v, Fin.val_zero, Nat.cast_zero, zero_div, zero_smul]
  · simp only [v, Fin.val_last, div_self (ne_of_gt hNreal), one_smul]
  · intro i
    have hi : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNreal.le
    have h1 : ((i : ℕ) : ℝ) / N ≤ 1 := (div_le_one hNreal).mpr hi
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg a) h1
  · intro i
    have hi : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNreal.le
    have h1 : ((i : ℕ) : ℝ) / N ≤ 1 := (div_le_one hNreal).mpr hi
    have heq : a - v i = (1 - ((i : ℕ) : ℝ) / N) • a := by
      dsimp only [v]
      rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    ring
  · intro i
    have heq : v i.succ - v i.castSucc = (1 / (N : ℝ)) • a := by
      dsimp only [v]
      rw [← sub_smul]
      congr 1
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNreal)]
    have hh : ‖a‖ < N * D := (div_lt_iff₀ hD).mp hN
    calc
      1 / (N : ℝ) * ‖a‖ = ‖a‖ / N := by ring
      _ ≤ D := (div_le_iff₀ hNreal).mpr (by nlinarith)

/-- Actual short loops admit a finite chain of actual right factors of
length at most `10 D`. Every prefix and product budget is retained explicitly. -/
theorem exists_intrinsicShortLoop_subdivision
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    {D : ℝ} (hD : 0 < D)
    (hdist : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D)
    (a : IntrinsicShortLoop g hEnorm p R)
    (hbudget : 3 * ‖(a : E)‖ < R) :
    ∃ N : ℕ, 0 < N ∧
      ∃ A : Fin (N + 1) → IntrinsicShortLoop g hEnorm p R,
      ∃ B : Fin N → IntrinsicShortLoop g hEnorm p R,
        (A 0 : E) = 0 ∧ (A (Fin.last N) : E) = (a : E) ∧
        (∀ i, ‖(A i : E)‖ ≤ ‖(a : E)‖) ∧
        ∀ i : Fin N, ‖(B i : E)‖ ≤ 10 * D ∧
          ‖(A i.castSucc : E)‖ + ‖(B i : E)‖ < R ∧
          intrinsicShortLoopDeck g hEnorm p hloc (A i.castSucc) (B i) = (A i.succ : E) := by
  classical
  obtain ⟨N, hN, v, hv0, hvN, hvnorm, hvremaining, hvstep⟩ := exists_segment_grid (a : E) hD
  have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro heq
    have hh := congrArg Fin.val heq
    simp only [Fin.val_zero, Fin.val_last] at hh
    omega
  have hRp : 0 < R := by linarith [norm_nonneg (a : E)]
  have hex (i : Fin (N + 1)) : ∃ b : IntrinsicShortLoop g hEnorm p R,
      ‖(b : E)‖ ≤ ‖(a : E)‖ ∧ ‖(b : E) - v i‖ ≤ 2 * D ∧
      (i = 0 → (b : E) = 0) ∧ (i = Fin.last N → (b : E) = (a : E)) := by
    by_cases hi0 : i = 0
    · subst i
      refine ⟨intrinsicShortLoopUnit g hEnorm p hRp, ?_, ?_, fun _ => rfl, ?_⟩
      · change ‖(0 : E)‖ ≤ _
        rw [norm_zero]
        positivity
      · change ‖(0 : E) - v 0‖ ≤ _
        rw [hv0, sub_self, norm_zero]
        positivity
      · exact fun h => (h0N h).elim
    by_cases hiN : i = Fin.last N
    · subst i
      refine ⟨a, le_rfl, ?_, fun h => (hi0 h).elim, fun _ => rfl⟩
      rw [hvN, sub_self, norm_zero]
      positivity
    by_cases hinner : ‖v i‖ + D ≤ ‖(a : E)‖
    · obtain ⟨b, hbn, hbv⟩ := exists_intrinsicShortLoop_near g hEnorm hK hsec p hR
        hD.le (hdist _) (hinner.trans_lt a.property.1)
      exact ⟨b, hbn.trans hinner, hbv, fun h => (hi0 h).elim, fun h => (hiN h).elim⟩
    · refine ⟨a, le_rfl, ?_, fun h => (hi0 h).elim, fun _ => rfl⟩
      rw [hvremaining i]
      linarith
  choose A hAn hAv hA0 hAN using hex
  have hstep (i : Fin N) : ‖(A i.succ : E) - (A i.castSucc : E)‖ ≤ 5 * D := by
    have hh := norm_add_le ((A i.succ : E) - v i.succ + (v i.succ - v i.castSucc))
      (v i.castSucc - (A i.castSucc : E))
    have hh' := norm_add_le ((A i.succ : E) - v i.succ) (v i.succ - v i.castSucc)
    have heq : (A i.succ : E) - v i.succ + (v i.succ - v i.castSucc) +
        (v i.castSucc - (A i.castSucc : E)) = (A i.succ : E) - (A i.castSucc : E) := by abel
    rw [heq] at hh
    have hlast := (norm_sub_rev (v i.castSucc) (A i.castSucc : E)).le.trans (hAv i.castSucc)
    linarith [hAv i.succ, hvstep i]
  have hfactor (i : Fin N) : ∃ b : IntrinsicShortLoop g hEnorm p R,
      ‖(b : E)‖ ≤ 10 * D ∧ ‖(A i.castSucc : E)‖ + ‖(b : E)‖ < R ∧
      intrinsicShortLoopDeck g hEnorm p hloc (A i.castSucc) b = (A i.succ : E) := by
    obtain ⟨b, _, hsmall, hprod, heq⟩ := exists_intrinsicShortLoop_rightFactor
      g hEnorm p hloc G hmetric hcomp (A i.castSucc) (A i.succ)
      (by linarith [hAn i.castSucc, hAn i.succ])
    exact ⟨b, hsmall.trans (by linarith [hstep i]), hprod, heq⟩
  choose B hB hBbudget hAB using hfactor
  exact ⟨N, hN, A, B, hA0 0 rfl, hAN (Fin.last N) rfl, hAn,
    fun i => ⟨hB i, hBbudget i, hAB i⟩⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
