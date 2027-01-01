/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopWeightedCommutator

/-! # Actual iterated commutators with controlled radius

Iteration follows actual four-leg partial products, with constructed inverse
endpoints at every step. The independent weight can be arbitrarily small;
its only scale condition is `σ * ρ ≤ 1 / 1000`. No nilpotence is assumed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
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

/-- Iterating the actual commutator with a fixed small loop preserves the
launch ball and decreases the weighted size geometrically. Every step records
its two actual inverse endpoints and the literal four-factor realization. -/
theorem exists_intrinsicShortLoop_iterated_commutators
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hcomp : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    {σ : ℝ} (hσ : 0 < σ) (hKσ : K ≤ σ ^ 2)
    {ρ : ℝ} (hρ : 0 < ρ) (hbudget : 20 * ρ < R) (hweight : σ * ρ ≤ 1 / 1000)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (ha : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a < σ * ρ)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b ≤ 1 / 1000)
    (hbshort : ‖(b : E)‖ < ρ) :
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    ∃ u : ℕ → IntrinsicShortLoop g hEnorm p R,
      u 0 = a ∧
      (∀ n, ‖(u n : E)‖ < ρ ∧ m (u n) ≤ (1 / 4 : ℝ) ^ n * m a) ∧
      ∀ n, ∃ hab : ‖(u n : E)‖ + ‖(b : E)‖ < R,
        ∃ ai bi : IntrinsicShortLoop g hEnorm p R,
          ‖(ai : E)‖ = ‖(u n : E)‖ ∧ ‖(bi : E)‖ = ‖(b : E)‖ ∧
          intrinsicShortLoopDeck g hEnorm p hloc (u n) ai = 0 ∧
          intrinsicShortLoopDeck g hEnorm p hloc ai (u n) = 0 ∧
          intrinsicShortLoopDeck g hEnorm p hloc b bi = 0 ∧
          intrinsicShortLoopDeck g hEnorm p hloc bi b = 0 ∧
          (u (n + 1) : E) = intrinsicShortLoopDeck g hEnorm p hloc
            (intrinsicShortLoopMul g hEnorm p hloc (u n) b hab)
            (intrinsicShortLoopDeck g hEnorm p hloc ai bi) ∧
          m (u (n + 1)) ≤ 220 * m (u n) * m b ∧
          m (u (n + 1)) ≤ (1 / 4 : ℝ) * min (m (u n)) (m b) := by
  classical
  dsimp only
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let S := {x : IntrinsicShortLoop g hEnorm p R // m x < σ * ρ}
  have hm (x : IntrinsicShortLoop g hEnorm p R) : 0 ≤ m x :=
    intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric (σ ^ 2) x
  have hlength_bound (x : IntrinsicShortLoop g hEnorm p R) : σ * ‖(x : E)‖ ≤ m x := by
    dsimp only [m, intrinsicShortLoopSize]
    rw [Real.sqrt_sq hσ.le]
    exact le_max_right _ _
  have hlength (x : S) : ‖(x.val : E)‖ < ρ := by
    have hh := hlength_bound x.val
    have hx := x.property
    nlinarith
  let P (x y : IntrinsicShortLoop g hEnorm p R) : Prop :=
    ∃ hab : ‖(x : E)‖ + ‖(b : E)‖ < R,
      ∃ ai bi : IntrinsicShortLoop g hEnorm p R,
        ‖(ai : E)‖ = ‖(x : E)‖ ∧ ‖(bi : E)‖ = ‖(b : E)‖ ∧
        intrinsicShortLoopDeck g hEnorm p hloc x ai = 0 ∧
        intrinsicShortLoopDeck g hEnorm p hloc ai x = 0 ∧
        intrinsicShortLoopDeck g hEnorm p hloc b bi = 0 ∧
        intrinsicShortLoopDeck g hEnorm p hloc bi b = 0 ∧
        (y : E) = intrinsicShortLoopDeck g hEnorm p hloc
          (intrinsicShortLoopMul g hEnorm p hloc x b hab)
          (intrinsicShortLoopDeck g hEnorm p hloc ai bi) ∧
        m y ≤ 220 * m x * m b ∧ m y ≤ (1 / 4 : ℝ) * min (m x) (m b)
  have hnext (x : S) : ∃ y : S, P x.val y.val := by
    have hx := hlength x
    have hab : ‖(x.val : E)‖ + ‖(b : E)‖ < R := by linarith
    obtain ⟨ai, bi, k, hai, hbi, hl, hr, hbl, hbr, hk, hmk, hcontract⟩ :=
      exists_intrinsicShortLoop_commutator_weighted_control
        g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad
        hσ hKσ x.val b hab (by linarith) (x.property.le.trans hweight) hb
    change m k ≤ (1 / 4 : ℝ) * min (m x.val) (m b) at hcontract
    have hkshort : m k < σ * ρ := by
      have hh : (1 / 4 : ℝ) * min (m x.val) (m b) ≤ (1 / 4 : ℝ) * m x.val :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      have hx0 := hm x.val
      exact (hcontract.trans (hh.trans (by linarith))).trans_lt x.property
    exact ⟨⟨k, hkshort⟩, hab, ai, bi, hai, hbi, hl, hr, hbl, hbr, hk, hmk, hcontract⟩
  choose F hF using hnext
  let v : ℕ → S := Nat.rec ⟨a, ha⟩ (fun _ x => F x)
  have hstep (n : ℕ) : P (v n).val (v (n + 1)).val := hF (v n)
  have hdecay (n : ℕ) : m (v n).val ≤ (1 / 4 : ℝ) ^ n * m a := by
    induction n with
    | zero => exact le_of_eq (by simp [v])
    | succ n ih =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩ := hstep n
      have hh : m (v (n + 1)).val ≤ (1 / 4 : ℝ) * m (v n).val :=
        hc.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      calc
        m (v (n + 1)).val ≤ (1 / 4 : ℝ) * m (v n).val := hh
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * m a) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4 : ℝ) ^ (n + 1) * m a := by ring
  exact ⟨fun n => (v n).val, rfl, fun n => ⟨hlength (v n), hdecay n⟩, hstep⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
