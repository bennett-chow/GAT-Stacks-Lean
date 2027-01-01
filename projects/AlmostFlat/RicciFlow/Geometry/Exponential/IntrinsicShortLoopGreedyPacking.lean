/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopPacking
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopGreedy
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRatioSymmetry
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.TakeDrop

/-! # An actual dimensionally bounded greedy short basis

The small-size carrier is proved finite using its actual exponential fiber.
Greedy selection and actual restricted cancellation give the max-size
inverse-product minimality used by packing, in both orders. This constructs
a bounded generating list for the radius-controlled closure, not a global
nilpotent group or a fundamental-group presentation.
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

/-- A dimensionally bounded greedy list is constructed for all actual loops
of small weighted size. It generates their actual radius-controlled closure and
retains prefix minimality; restricted nilpotence is a separate theorem. -/
theorem exists_intrinsicShortLoop_bounded_greedy_list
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
    {ρ : ℝ} (hρ : 0 < ρ) (hbudget : 6 * ρ < R) (hσρ : σ * ρ = 1 / 1000) :
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    let C := intrinsicShortLoopClosure g hEnorm p hloc (by linarith) ρ
    ∃ l : List (IntrinsicShortLoop g hEnorm p R), l.Nodup ∧
      l.Pairwise (fun a b => m a ≤ m b) ∧ (∀ a ∈ l, m a < 1 / 1000 ∧ (a : E) ≠ 0) ∧
      C {a | m a < 1 / 1000} = C {a | a ∈ l} ∧
      l.length ≤ 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E) ∧
      ∀ pre a post, l = pre ++ a :: post →
        a ∉ C {b | b ∈ pre} ∧
        ∀ b, m b < 1 / 1000 → b ∉ C {c | c ∈ pre} → m a ≤ m b := by
  classical
  dsimp only
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  have hRpos : 0 < R := by linarith
  let C := intrinsicShortLoopClosure g hEnorm p hloc hRpos ρ
  let S : Set (IntrinsicShortLoop g hEnorm p R) := {a | m a < 1 / 1000}
  have hS (a : IntrinsicShortLoop g hEnorm p R) (ha : a ∈ S) : ‖(a : E)‖ < ρ := by
    have hh : σ * ‖(a : E)‖ ≤ m a := by
      dsimp only [m, intrinsicShortLoopSize]
      rw [Real.sqrt_sq hσ.le]
      exact le_max_right _ _
    change m a < 1 / 1000 at ha
    nlinarith
  obtain ⟨l, hn, hp, hm, hspan, hg⟩ := exists_intrinsicShortLoop_greedy_list
    g hEnorm p hloc hRpos ρ hρ (by linarith) S hS m
  have hmem (i : Fin l.length) : l.get i ∈ S := (hm _ (List.get_mem l i)).1
  have hlen (i : Fin l.length) : ‖(l.get i : E)‖ < ρ := hS _ (hmem i)
  have hsplit (i : Fin l.length) : l = l.take i.val ++ l.get i :: l.drop (i.val + 1) := by
    rw [List.cons_get_drop_succ, List.take_append_drop]
  have hforward (i j : Fin l.length) (hij : i < j)
      (ai : IntrinsicShortLoop g hEnorm p R) (hai : ‖(ai : E)‖ = ‖(l.get i : E)‖)
      (haai : intrinsicShortLoopDeck g hEnorm p hloc (l.get i) ai = 0)
      (hab : ‖(ai : E)‖ + ‖(l.get j : E)‖ < R) :
      m (l.get j) ≤ m (intrinsicShortLoopMul g hEnorm p hloc ai (l.get j) hab) := by
    let a := l.get i
    let b := l.get j
    let r := intrinsicShortLoopMul g hEnorm p hloc ai b hab
    let P : Set (IntrinsicShortLoop g hEnorm p R) := {x | x ∈ l.take j.val}
    have haP : a ∈ P := by
      apply List.mem_take_iff_getElem.mpr
      exact ⟨i.val, lt_min hij i.isLt, rfl⟩
    have hmin := hg (l.take j.val) b (l.drop (j.val + 1)) (hsplit j)
    change b ∉ C P ∧ (∀ y ∈ S, y ∉ C P → m b ≤ m y) at hmin
    by_contra hnot
    have hmr : m r < m b := lt_of_not_ge hnot
    have hrS : r ∈ S := hmr.trans (hmem j)
    have hrshort : ‖(r : E)‖ < ρ := hS r hrS
    have hrP : r ∈ C P := by
      by_contra hr
      exact (not_le.mpr hmr) (hmin.2 r hrS hr)
    have har : ‖(a : E)‖ + ‖(r : E)‖ < R := by linarith [hlen i]
    have hcancel : intrinsicShortLoopMul g hEnorm p hloc a r har = b := by
      apply Subtype.ext
      exact intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc ai a haai (by
        rw [hai]
        linarith [hlen i, hlen j])
    have hbP := intrinsicShortLoopMul_mem_closure g hEnorm p hloc hRpos ρ
      (C.le_closure P haP) hrP har (by rw [hcancel]; exact hlen j)
    exact hmin.1 (hcancel ▸ hbP)
  have hpair : ∀ a ∈ l.toFinset, ∀ b ∈ l.toFinset, a ≠ b →
      ∀ ai : IntrinsicShortLoop g hEnorm p R,
      (∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (ai : E)) =
        intrinsicFramedExp g hEnorm p ((1 - t) • (a : E))) →
      ∀ hab : ‖(ai : E)‖ + ‖(b : E)‖ < R,
        max (m a) (m b) ≤ m (intrinsicShortLoopMul g hEnorm p hloc ai b hab) := by
    intro a ha b hb hne ai hrai hab
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hb)
    have hij : i ≠ j := fun hh => hne (congrArg l.get hh)
    obtain ⟨ai', hai', hrai', haai', _⟩ := exists_intrinsicShortLoop_inverse_eq_norm
      g hEnorm p hloc (l.get i) (by linarith [hlen i])
    have haieq : ai = ai' := by
      apply Subtype.ext
      exact (intrinsicShortLoop_reverse_eq_neg_rotation_apply
        g hEnorm p hloc G e he ho hmetric he0 hrad (l.get i) ai hrai).trans
        (intrinsicShortLoop_reverse_eq_neg_rotation_apply
          g hEnorm p hloc G e he ho hmetric he0 hrad (l.get i) ai' hrai').symm
    subst ai'
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact max_le ((hp.rel_get_of_lt hlt).trans (hforward i j hlt ai hai' haai' hab))
        (hforward i j hlt ai hai' haai' hab)
    · obtain ⟨bi, hbi, _, hbbi, hbib⟩ := exists_intrinsicShortLoop_inverse_eq_norm
        g hEnorm p hloc (l.get j) (by linarith [hlen j])
      have hba : ‖(bi : E)‖ + ‖(l.get i : E)‖ < R := by
        rw [hbi]
        linarith [hlen i, hlen j]
      have hsym := intrinsicShortLoopSize_inverse_mul_symm
        g hEnorm p hloc G e he ho hmetric he0 hrad (l.get i) (l.get j) ai bi
        hai' hbi haai' hbib hab hba (by linarith [hlen i, hlen j]) (σ ^ 2)
      change m (intrinsicShortLoopMul g hEnorm p hloc ai (l.get j) hab) =
        m (intrinsicShortLoopMul g hEnorm p hloc bi (l.get i) hba) at hsym
      rw [hsym]
      exact max_le (hforward j i hgt bi hbi hbbi hba)
        ((hp.rel_get_of_lt hgt).trans (hforward j i hgt bi hbi hbbi hba))
  have hcard := card_intrinsicShortLoop_le_of_inverse_mul_minimality
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
    l.toFinset (fun a ha => (hm a (List.mem_toFinset.mp ha)).2)
    (fun a ha => (hm a (List.mem_toFinset.mp ha)).1.le)
    (fun a ha => by
      have hh := hS a (hm a (List.mem_toFinset.mp ha)).1
      linarith) hpair
  rw [List.toFinset_card_of_nodup hn] at hcard
  exact ⟨l, hn, hp, hm, hspan, hcard, hg⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
