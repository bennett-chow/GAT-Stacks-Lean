/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopAffineIteration
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorRelation
import RicciFlow.Analysis.Normed.Operator.RobustNormWitness

/-! # Rotation defect powers from actual commutator vanishing

Actual dense near-translation launches test the powers of the fixed inverse
rotation defect. Their actual iterated commutators are constructed and compared
to these powers. This is the quantitative conditional input of BK3.3; proving
the commutator-vanishing hypothesis remains the separate BK3.4 induction.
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

/-- Vanishing of actual d-fold commutators on a dense family of small starts
bounds the actual operator defect power. The independent weight and original
curvature scale remain distinct. There is no nilpotence assumption hidden in
the conclusion: the exact vanishing hypothesis is explicitly conditional. -/
theorem norm_intrinsicShortLoop_rotation_defect_pow_le_of_commutator_vanishes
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
    (b : IntrinsicShortLoop g hEnorm p R)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b ≤ 1 / 1000)
    (hbshort : ‖(b : E)‖ < ρ) (d : ℕ)
    (hdense : ∀ v : E, ‖v‖ < ρ / 2 → ∃ a : IntrinsicShortLoop g hEnorm p R,
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a < σ * ρ ∧
        ‖(a : E) - v‖ ≤ ρ / 8)
    (hvanish : ∀ a : IntrinsicShortLoop g hEnorm p R,
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a < σ * ρ →
      ∀ k : IntrinsicShortLoop g hEnorm p R,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k → (k : E) = 0) :
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ‖(ContinuousLinearMap.id ℝ E - (A b).symm.toContinuousLinearMap) ^ d‖ ≤
      4 * ((2 : ℝ) ^ d - 1) * (5 * σ * ρ + 10800 * K * ρ ^ 2) := by
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let T := ContinuousLinearMap.id ℝ E - (A b).symm.toContinuousLinearMap
  let Q := ((2 : ℝ) ^ d - 1) * (5 * σ * ρ + 10800 * K * ρ ^ 2)
  have hpow : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  change ‖T ^ d‖ ≤ _
  by_cases hT : T ^ d = 0
  · rw [hT, norm_zero]
    positivity
  obtain ⟨v, hv, htest⟩ := (T ^ d).exists_robust_norm_witness hT
    (r := ρ / 2) (s := 3 * ρ / 8) (by positivity) (by linarith)
  obtain ⟨a, ha, hav⟩ := hdense v hv
  obtain ⟨u, hu0, hu, herr, hstep⟩ := exists_intrinsicShortLoop_iterated_affine_approximation
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
    hρ hbudget hweight a b ha hb hbshort
  have hrel (j : ℕ) : IsIntrinsicShortLoopCommutator g hEnorm p hloc (u j) b (u (j + 1)) := by
    obtain ⟨hab, ai, bi, hai, hbi, hl, hr, hbl, hbr, hk, _, _⟩ := hstep j
    exact ⟨hab, by linarith [(hu j).1], ai, bi, hai, hbi, hl, hr, hbl, hbr, hk⟩
  have hiter := IsIntrinsicShortLoopIteratedCommutator.of_sequence g hEnorm p hloc u b hrel d
  rw [hu0] at hiter
  have hz := hvanish a ha (u d) hiter
  have hupper : ‖(T ^ d) (a : E)‖ ≤ ρ * Q := by
    have hh := herr d
    change ‖(u d : E) - (T ^ d) (a : E)‖ ≤
      ((2 : ℝ) ^ d - 1) * (5 * ρ * m a + 10800 * K * ρ ^ 3) at hh
    rw [hz, zero_sub, norm_neg] at hh
    apply hh.trans
    calc
      _ ≤ ((2 : ℝ) ^ d - 1) * (5 * ρ * (σ * ρ) + 10800 * K * ρ ^ 3) := by gcongr
      _ = ρ * Q := by dsimp only [Q]; ring
  have hlower : (ρ / 4) * ‖T ^ d‖ < ‖(T ^ d) (a : E)‖ := by
    calc
      _ ≤ (3 * ρ / 8 - ‖(a : E) - v‖) * ‖T ^ d‖ := by gcongr; linarith
      _ < _ := htest a
  have hh : ρ * ‖T ^ d‖ < ρ * (4 * Q) := by linarith [hlower.trans_le hupper]
  have hout : ‖T ^ d‖ < 4 * Q := (mul_lt_mul_iff_right₀ hρ).mp hh
  exact hout.le.trans_eq (by dsimp only [Q]; ring)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
