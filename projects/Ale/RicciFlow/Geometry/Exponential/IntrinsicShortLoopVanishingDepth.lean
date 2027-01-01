/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopFiniteDepth
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopTriangular

/-! # Actual finite-depth vanishing from a bounded greedy basis

The geometric greedy producer supplies the triangular seeds; actual swapped
commutators put them in the orientation required by controlled generation.
The finite-prefix induction then proves vanishing on the whole small carrier.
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

/-- Actual small loops have a common finite commutator-vanishing depth at
most the dimension-only packing bound, provided the conditional rotation gap
holds through that bound. Both vanishing and the improved rotation are proved
from the geometric greedy basis; no global group structure is assumed. -/
theorem exists_intrinsicShortLoop_commutator_vanishing_depth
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
    {ρ : ℝ} (hρ : 0 < ρ) (hbudget : 20 * ρ < R) (hweight : σ * ρ = 1 / 1000)
    {θ : ℝ} (hθ : 0 < θ) (hrotation : 2 * θ + 108 * K * ρ ^ 2 < σ * ρ)
    :
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let δ := fun a => ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
    let D := 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E)
    (∀ d, 1 ≤ d → d ≤ D → ∀ b, m b < 1 / 1000 →
      (∀ a, m a < 1 / 1000 → ∀ k,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k → (k : E) = 0) →
      δ b < θ) →
    ∃ d : ℕ, d ≤ D ∧ ∀ a, m a < 1 / 1000 → δ a < θ ∧
      ∀ b, m b < 1 / 1000 → ∀ k,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k → (k : E) = 0 := by
  dsimp only
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun a => ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  let D := 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E)
  have hRpos : 0 < R := by linarith
  let C := intrinsicShortLoopClosure g hEnorm p hloc hRpos ρ
  intro hgap
  change ∀ d, 1 ≤ d → d ≤ D → ∀ b, m b < 1 / 1000 →
    (∀ a, m a < 1 / 1000 → ∀ k,
      IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k → (k : E) = 0) →
    δ b < θ at hgap
  obtain ⟨l, _, _, hm, hspan, hcard, htri⟩ := exists_intrinsicShortLoop_triangular_greedy_list
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
    hρ hbudget hweight
  change C {a | m a < 1 / 1000} = C {a | a ∈ l} at hspan
  have hlength (a : IntrinsicShortLoop g hEnorm p R) (ha : m a < 1 / 1000) :
      ‖(a : E)‖ < ρ := by
    have hh : σ * ‖(a : E)‖ ≤ m a := by
      dsimp only [m, intrinsicShortLoopSize]
      rw [Real.sqrt_sq hσ.le]
      exact le_max_right _ _
    rw [← hweight] at ha
    exact (mul_lt_mul_iff_right₀ hσ).mp (hh.trans_lt ha)
  have htri' : ∀ pre a post, l = pre ++ a :: post → ∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ pre} := by
    intro pre a post heq b hb k hk
    have hb' : m b < 1 / 1000 := by rwa [hweight] at hb
    have ha : m a < 1 / 1000 := (hm a (by rw [heq]; simp)).1
    obtain ⟨hab, ai, bi, j, hai, hbi, hl, hr, hbl, hbr, hj, hjT, _, _⟩ :=
      (htri pre a post heq).2 b hb'
    have hjrel : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b j :=
      ⟨hab, by linarith [hlength a ha, hlength b hb'], ai, bi, hai, hbi,
        hl, hr, hbl, hbr, hj⟩
    have ham : m a ≤ σ * ρ := by rw [hweight]; exact ha.le
    have hbm : m b ≤ σ * ρ := by rw [hweight]; exact hb'.le
    have hjn := (hjrel.small_bounds g hEnorm hK hsec p hR hloc G e he ho hframe
      hmetric he0 hcomp hrad hσ hKσ hρ.le hbudget hweight.le ham hbm).2.2
    have hkn := (hk.small_bounds g hEnorm hK hsec p hR hloc G e he ho hframe
      hmetric he0 hcomp hrad hσ hKσ hρ.le hbudget hweight.le hbm ham).2.2
    obtain ⟨hn, hjk, hkj⟩ := hjrel.swap_inverse g hEnorm p hloc hk (by
      linarith [hlength a ha, hlength b hb'])
    exact intrinsicShortLoop_inverse_mem_closure g hEnorm p hloc hRpos ρ hjT hn
      (by linarith) hjk hkj
  have hresult := intrinsicShortLoopClosure_finite_depth g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric he0 hcomp hrad hσ hKσ hρ hbudget hweight.le
    hθ hrotation D l hcard
    (by simpa only [hweight] using hgap)
    (fun a ha => by simpa only [hweight] using (hm a ha).1) htri'
  refine ⟨l.length, hcard, ?_⟩
  intro a ha
  have hamem : a ∈ C {a | a ∈ l} := hspan ▸ C.le_closure _ ha
  have hh := hresult a hamem
  refine ⟨hh.2.1, ?_⟩
  intro b hb k hk
  exact hh.2.2.2 b (by simpa only [hweight] using hb) k hk

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
