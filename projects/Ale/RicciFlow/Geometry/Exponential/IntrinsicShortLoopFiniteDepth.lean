/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClosureBootstrap
import Mathlib.Data.List.Induction

/-! # Finite triangular generation of actual short loops

The controlled generation bootstrap is iterated over a finite ordered list.
Actual commutators descend one prefix and therefore vanish after at most the
number of generators. Rotation improvement remains a separately quantified
conditional gap, to be supplied by dense launches and compact orthogonal groups.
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

/-- A finite triangular list generates an actual controlled closure of depth
at most its length. The rotation-gap implication is required only for positive
depths up to D; no global group or algebraic word-length bound is assumed. -/
theorem intrinsicShortLoopClosure_finite_depth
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
    {θ : ℝ} (hθ : 0 < θ) (hrotation : 2 * θ + 108 * K * ρ ^ 2 < σ * ρ)
    (D : ℕ) (l : List (IntrinsicShortLoop g hEnorm p R)) (hl : l.length ≤ D) :
    let hRpos : 0 < R := by linarith
    let C := intrinsicShortLoopClosure g hEnorm p hloc hRpos ρ
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let δ := fun a => ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
    (∀ d, 1 ≤ d → d ≤ D → ∀ b, m b < σ * ρ →
      (∀ a, m a < σ * ρ → ∀ k,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k → (k : E) = 0) →
      δ b < θ) →
    (∀ a ∈ l, m a < σ * ρ) →
    (∀ pre a post, l = pre ++ a :: post → ∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ pre}) →
    ∀ a ∈ C {x | x ∈ l}, m a < σ * ρ ∧ δ a < θ ∧
      (∀ b, m b < σ * ρ → ∀ k,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ l}) ∧
      (∀ b, m b < σ * ρ → ∀ k,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b l.length k →
          (k : E) = 0) := by
  dsimp only
  have hRpos : 0 < R := by linarith
  let C := intrinsicShortLoopClosure g hEnorm p hloc hRpos ρ
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun a => ‖(A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  intro hgap hseed htri
  change ∀ d, 1 ≤ d → d ≤ D → ∀ b, m b < σ * ρ →
    (∀ a, m a < σ * ρ → ∀ k,
      IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k → (k : E) = 0) →
    δ b < θ at hgap
  change ∀ a ∈ l, m a < σ * ρ at hseed
  change ∀ pre a post, l = pre ++ a :: post → ∀ b, m b < σ * ρ → ∀ k,
    IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ pre} at htri
  change ∀ a ∈ C {x | x ∈ l}, m a < σ * ρ ∧ δ a < θ ∧
    (∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ l}) ∧
    (∀ b, m b < σ * ρ → ∀ k,
      IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b l.length k → (k : E) = 0)
  have hlength (x : IntrinsicShortLoop g hEnorm p R) (hx : m x < σ * ρ) :
      ‖(x : E)‖ < ρ := by
    have hh : σ * ‖(x : E)‖ ≤ m x := by
      dsimp only [m, intrinsicShortLoopSize]
      rw [Real.sqrt_sq hσ.le]
      exact le_max_right _ _
    exact (mul_lt_mul_iff_right₀ hσ).mp (hh.trans_lt hx)
  revert hl hseed htri
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _ _ a ha
    have ha0 : a = intrinsicShortLoopUnit g hEnorm p hRpos :=
      (mem_intrinsicShortLoopClosure_empty_iff g hEnorm p hloc hRpos ρ a).mp (by
        simpa only [List.not_mem_nil, Set.ofPred_false] using ha)
    subst a
    let z := intrinsicShortLoopUnit g hEnorm p hRpos
    have hAz : (A z).toContinuousLinearMap = ContinuousLinearMap.id ℝ E := by
      ext v
      change intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
        (intrinsicShortLoopUnit g hEnorm p hRpos) v = v
      rw [intrinsicShortLoopRotation_unit g hEnorm p hloc G e ho hmetric hRpos]
      rfl
    have hmz : m z = 0 := by
      change max ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
        (Real.sqrt (σ ^ 2) * ‖(z : E)‖) = 0
      simp only [hAz, sub_self, norm_zero, show (z : E) = 0 from rfl, mul_zero, max_self]
    have hδz : δ z = 0 := by simp only [δ, hAz, sub_self, norm_zero]
    change m z < σ * ρ ∧ δ z < θ ∧ _
    refine ⟨by rw [hmz]; positivity, by rwa [hδz], ?_, ?_⟩
    · intro b _ k hk
      have hk0 := hk.eq_zero_of_unit_right g hEnorm p hloc hRpos
      have heq : k = z := Subtype.ext hk0
      rw [heq]
      exact intrinsicShortLoopUnit_mem_closure g hEnorm p hloc hRpos ρ _
    · intro b _ k hk
      change k = z at hk
      exact congrArg Subtype.val hk
  | append_singleton l x ih =>
    intro hl hseed htri
    have hllen : l.length + 1 ≤ D := by simpa only [List.length_append,
      List.length_singleton] using hl
    have hseedl : ∀ a ∈ l, m a < σ * ρ := fun a ha =>
      hseed a (List.mem_append_left [x] ha)
    have htril : ∀ pre a post, l = pre ++ a :: post → ∀ b, m b < σ * ρ → ∀ k,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ pre} := by
      intro pre a post heq
      apply htri pre a (post ++ [x])
      rw [heq, List.append_assoc, List.cons_append]
    have hprevious := ih (by omega) hseedl htril
    have hnormal : ∀ a ∈ C {x | x ∈ l}, ∀ b, m b < σ * ρ → ∀ k,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ l} :=
      fun a ha => (hprevious a ha).2.2.1
    have hnil : ∀ a ∈ C {x | x ∈ l}, ∀ b, m b < σ * ρ → ∀ k,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b l.length k →
          (k : E) = 0 := fun a ha => (hprevious a ha).2.2.2
    have hseeds : ∀ a ∈ {x' | x' ∈ l ++ [x]}, m a < σ * ρ ∧
        ∀ b, m b < σ * ρ → ∀ k,
          IsIntrinsicShortLoopCommutator g hEnorm p hloc b a k → k ∈ C {x | x ∈ l} := by
      intro a ha
      refine ⟨hseed a ha, ?_⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact hnormal a (C.le_closure _ ha)
      · have hax : a = x := List.mem_singleton.mp ha
        subst a
        exact htri l x [] rfl
    have hnew := intrinsicShortLoopClosure_rotation_bootstrap
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
      hρ hbudget hweight hθ hrotation l.length {x | x ∈ l} {x' | x' ∈ l ++ [x]}
      hnormal hnil (hgap (l.length + 1) (by omega) hllen) hseeds
    have hmono : C {x | x ∈ l} ⊆ C {x' | x' ∈ l ++ [x]} :=
      C.monotone (fun a ha => List.mem_append_left [x] ha)
    intro a ha
    obtain ⟨ham, haδ, hac⟩ := hnew a ha
    refine ⟨ham, haδ, fun b hb k hk => hmono (hac b hb k hk), ?_⟩
    intro b hb k hk
    have hdepth : (l ++ [x]).length = l.length + 1 := by simp only [List.length_append,
      List.length_singleton]
    rw [hdepth] at hk
    obtain ⟨c, hc, htail⟩ :=
      (isIntrinsicShortLoopIteratedCommutator_succ_iff g hEnorm p hloc a b k l.length).mp hk
    obtain ⟨d, hd, _, _, hdn⟩ := exists_intrinsicShortLoop_commutator_small
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
      hρ.le hbudget hweight b a hb.le ham.le
    have hdT := hac b hb d hd
    have hcn := (hc.small_bounds g hEnorm hK hsec p hR hloc G e he ho hframe
      hmetric he0 hcomp hrad hσ hKσ hρ.le hbudget hweight ham.le hb.le).2.2
    obtain ⟨hn, hdc, hcd⟩ := hd.swap_inverse g hEnorm p hloc hc (by
      linarith [hlength a ham, hlength b hb])
    have hcT : c ∈ C {x | x ∈ l} := intrinsicShortLoop_inverse_mem_closure
      g hEnorm p hloc hRpos ρ hdT hn (by linarith) hdc hcd
    exact hnil c hcT b hb k htail

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
