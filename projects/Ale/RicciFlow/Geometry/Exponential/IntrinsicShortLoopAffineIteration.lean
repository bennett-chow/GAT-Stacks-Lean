/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopIteratedCommutator
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopAffineCommutator
import RicciFlow.Analysis.Normed.Operator.ApproximateIteration

/-! # Affine comparison for actual iterated commutators

The actual radius-controlled sequence approximates the corresponding powers
of the fixed inverse-rotation defect. All exact four-leg witnesses are retained.
The quantitative error tends to zero with the initial weighted size and Kρ²
when launch vectors are normalized by ρ.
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

/-- Construct actual iterated commutators together with their finite affine
approximation. The linear operator is identity minus inverse forward holonomy;
no finite-step vanishing or nilpotence is assumed. -/
theorem exists_intrinsicShortLoop_iterated_affine_approximation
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
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let T := ContinuousLinearMap.id ℝ E - (A b).symm.toContinuousLinearMap
    ∃ u : ℕ → IntrinsicShortLoop g hEnorm p R,
      u 0 = a ∧
      (∀ n, ‖(u n : E)‖ < ρ ∧ m (u n) ≤ (1 / 4 : ℝ) ^ n * m a) ∧
      (∀ n, ‖(u n : E) - (T ^ n) (a : E)‖ ≤
        ((2 : ℝ) ^ n - 1) * (5 * ρ * m a + 10800 * K * ρ ^ 3)) ∧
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
  dsimp only
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let T := ContinuousLinearMap.id ℝ E - (A b).symm.toContinuousLinearMap
  let ε := 5 * ρ * m a + 10800 * K * ρ ^ 3
  obtain ⟨u, hu0, hu, hstep⟩ := exists_intrinsicShortLoop_iterated_commutators
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
    hρ hbudget hweight a b ha hb hbshort
  have hT : ‖T‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖v - (A b).symm v‖ ≤ 2 * ‖v‖
    calc
      _ ≤ ‖v‖ + ‖(A b).symm v‖ := norm_sub_le _ _
      _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring
  have hma : 0 ≤ m a :=
    intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric (σ ^ 2) a
  have hrot (n : ℕ) :
      ‖(A (u n)).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ m a := by
    have hh : ‖(A (u n)).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ m (u n) :=
      le_max_left _ _
    apply hh.trans ((hu n).2.trans ?_)
    exact (mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) :
        (1 / 4 : ℝ) ^ n ≤ 1) hma).trans_eq (one_mul _)
  have hres (n : ℕ) : ‖(u (n + 1) : E) - T (u n : E)‖ ≤ ε := by
    obtain ⟨hab, ai, bi, hai, hbi, hl, _, hbl, _, hk, _, _⟩ := hstep n
    have hh := norm_intrinsicShortLoop_commutator_sub_rotation_defect_le
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad
      hρ.le hbudget (u n) b ai bi (u (n + 1)) (hu n).1.le hbshort.le
      hai hbi hl hbl hab hk
    apply hh.trans
    dsimp only [ε]
    exact add_le_add (mul_le_mul_of_nonneg_left (hrot n) (by positivity)) le_rfl
  refine ⟨u, hu0, hu, ?_, hstep⟩
  intro n
  have hh := T.norm_sub_pow_apply_le_geom_sum_of_residual_le (fun j => (u j : E))
    (by norm_num : (0 : ℝ) ≤ 2) hT n (fun j _ => hres j)
  have hsum : ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = (2 : ℝ) ^ n - 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using geom_sum_mul (2 : ℝ) n
  rw [hu0, hsum] at hh
  exact hh.trans_eq (mul_comm _ _)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
