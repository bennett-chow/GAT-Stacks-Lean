/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopGreedyPacking
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopWeightedCommutator

/-! # Triangular commutators of an actual bounded short basis

Contraction puts each actual four-leg commutator below the selected generator's
weight. Greedy minimality then puts it in the radius-controlled closure of
preceding generators. The returned inverse endpoints and four-factor equation
are actual geometric witnesses. This is not unrestricted group nilpotence.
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

/-- A bounded actual greedy basis has triangular actual commutators with all
small-size loops. The conclusion retains its controlled closure, the original
prefix minimality, both inverse equations, and the literal four-leg realization. -/
theorem exists_intrinsicShortLoop_triangular_greedy_list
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
    {ρ : ℝ} (hρ : 0 < ρ) (hbudget : 20 * ρ < R) (hσρ : σ * ρ = 1 / 1000) :
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    let C := intrinsicShortLoopClosure g hEnorm p hloc (by linarith) ρ
    ∃ l : List (IntrinsicShortLoop g hEnorm p R), l.Nodup ∧
      l.Pairwise (fun a b => m a ≤ m b) ∧ (∀ a ∈ l, m a < 1 / 1000 ∧ (a : E) ≠ 0) ∧
      C {a | m a < 1 / 1000} = C {a | a ∈ l} ∧
      l.length ≤ 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E) ∧
      ∀ pre a post, l = pre ++ a :: post →
        (a ∉ C {b | b ∈ pre} ∧
          ∀ b, m b < 1 / 1000 → b ∉ C {c | c ∈ pre} → m a ≤ m b) ∧
        ∀ b, m b < 1 / 1000 → ∃ hab : ‖(a : E)‖ + ‖(b : E)‖ < R,
          ∃ ai bi k : IntrinsicShortLoop g hEnorm p R,
            ‖(ai : E)‖ = ‖(a : E)‖ ∧ ‖(bi : E)‖ = ‖(b : E)‖ ∧
            intrinsicShortLoopDeck g hEnorm p hloc a ai = 0 ∧
            intrinsicShortLoopDeck g hEnorm p hloc ai a = 0 ∧
            intrinsicShortLoopDeck g hEnorm p hloc b bi = 0 ∧
            intrinsicShortLoopDeck g hEnorm p hloc bi b = 0 ∧
            (k : E) = intrinsicShortLoopDeck g hEnorm p hloc
              (intrinsicShortLoopMul g hEnorm p hloc a b hab)
              (intrinsicShortLoopDeck g hEnorm p hloc ai bi) ∧
            k ∈ C {c | c ∈ pre} ∧
            m k ≤ 220 * m a * m b ∧ m k ≤ (1 / 4 : ℝ) * min (m a) (m b) := by
  dsimp only
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  have hRpos : 0 < R := by linarith
  let C := intrinsicShortLoopClosure g hEnorm p hloc hRpos ρ
  obtain ⟨l, hn, hp, hm, hs, hc, hg⟩ := exists_intrinsicShortLoop_bounded_greedy_list
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
    hρ (by linarith) hσρ
  have hlength (a : IntrinsicShortLoop g hEnorm p R) : σ * ‖(a : E)‖ ≤ m a := by
    dsimp only [m, intrinsicShortLoopSize]
    rw [Real.sqrt_sq hσ.le]
    exact le_max_right _ _
  have hshort (a : IntrinsicShortLoop g hEnorm p R) (ha : m a < 1 / 1000) :
      ‖(a : E)‖ < ρ := by nlinarith [hlength a]
  refine ⟨l, hn, hp, hm, hs, hc, ?_⟩
  intro pre a post heq
  refine ⟨hg pre a post heq, ?_⟩
  intro b hb
  have hamem : a ∈ l := by rw [heq]; simp
  have ha : m a < 1 / 1000 := (hm a hamem).1
  have hapos : 0 < m a :=
    (mul_pos hσ (norm_pos_iff.mpr (hm a hamem).2)).trans_le (hlength a)
  have hab : ‖(a : E)‖ + ‖(b : E)‖ < R := by
    linarith [hshort a ha, hshort b hb]
  obtain ⟨ai, bi, k, hai, hbi, haai, haia, hbbi, hbib, hk, hmk, hcontract⟩ :=
    exists_intrinsicShortLoop_commutator_weighted_control
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
      a b hab (by linarith [hshort a ha, hshort b hb]) ha.le hb.le
  have hka : m k < m a := by
    have hh : m k ≤ (1 / 4 : ℝ) * m a := hcontract.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    linarith
  have hkP : k ∈ C {c | c ∈ pre} := by
    by_contra hnot
    exact (not_le.mpr hka) ((hg pre a post heq).2 k (hka.trans ha) hnot)
  exact ⟨hab, ai, bi, k, hai, hbi, haai, haia, hbbi, hbib, hk, hkP, hmk, hcontract⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
