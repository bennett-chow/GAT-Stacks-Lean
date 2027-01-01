/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicDeckMap
import RicciFlow.Topology.Manifold.LocalDiffeomorph.LiftUniqueness

/-! # Actual short loops and their partial product

A short loop is its actual exponential launch vector over the base point.
Radial local deck maps define multiplication whenever the sum of lengths fits
inside the local-diffeomorphism radius. These are geometric short loops, with
no identification with a subset of the fundamental group.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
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
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M) (R : ℝ)

/-- Actual launch vectors of geodesic loops shorter than the specified radius. -/
abbrev IntrinsicShortLoop :=
  {a : E // ‖a‖ < R ∧ intrinsicFramedExp g hEnorm p a = p}

variable {R}
variable (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
  (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))

/-- A radial local deck map constructed from the actual loop endpoint. -/
def intrinsicShortLoopDeck (a : IntrinsicShortLoop g hEnorm p R) : E → E :=
  Classical.choose (exists_intrinsic_radial_deck_map g hEnorm p hloc a.property.1 a.property.2)

private theorem deck_spec (a : IntrinsicShortLoop g hEnorm p R) :
    intrinsicShortLoopDeck g hEnorm p hloc a 0 = a ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (intrinsicShortLoopDeck g hEnorm p hloc a)
        (Metric.ball 0 (R - ‖(a : E)‖)) ∧
      ∀ x ∈ Metric.ball (0 : E) (R - ‖(a : E)‖),
        intrinsicFramedExp g hEnorm p (intrinsicShortLoopDeck g hEnorm p hloc a x) =
          intrinsicFramedExp g hEnorm p x ∧
        ‖intrinsicShortLoopDeck g hEnorm p hloc a x‖ ≤ ‖(a : E)‖ + ‖x‖ :=
  Classical.choose_spec
    (exists_intrinsic_radial_deck_map g hEnorm p hloc a.property.1 a.property.2)

/-- The deck map sends the origin to its actual loop endpoint. -/
theorem intrinsicShortLoopDeck_zero (a : IntrinsicShortLoop g hEnorm p R) :
    intrinsicShortLoopDeck g hEnorm p hloc a 0 = a := (deck_spec g hEnorm p hloc a).1

/-- The constructed deck map is smooth and locally invertible throughout its
entire allowed ball. -/
theorem intrinsicShortLoopDeck_isLocalDiffeomorphOn (a : IntrinsicShortLoop g hEnorm p R) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (intrinsicShortLoopDeck g hEnorm p hloc a)
      (Metric.ball 0 (R - ‖(a : E)‖)) := (deck_spec g hEnorm p hloc a).2.1

/-- The actual exponential projection is preserved on the allowed domain. -/
theorem intrinsicShortLoopDeck_proj (a : IntrinsicShortLoop g hEnorm p R) {x : E}
    (hx : ‖(a : E)‖ + ‖x‖ < R) :
    intrinsicFramedExp g hEnorm p (intrinsicShortLoopDeck g hEnorm p hloc a x) =
      intrinsicFramedExp g hEnorm p x :=
  ((deck_spec g hEnorm p hloc a).2.2 x (by
    simp only [Metric.mem_ball, dist_zero_right]; linarith)).1

/-- The actual deck-map radius bound has no multiplicative loss. -/
theorem intrinsicShortLoopDeck_norm_le (a : IntrinsicShortLoop g hEnorm p R) {x : E}
    (hx : ‖(a : E)‖ + ‖x‖ < R) :
    ‖intrinsicShortLoopDeck g hEnorm p hloc a x‖ ≤ ‖(a : E)‖ + ‖x‖ :=
  ((deck_spec g hEnorm p hloc a).2.2 x (by
    simp only [Metric.mem_ball, dist_zero_right]; linarith)).2

/-- The actual short-loop product, defined precisely when the sum of the two
lengths is smaller than the local-diffeomorphism radius. -/
def intrinsicShortLoopMul (a b : IntrinsicShortLoop g hEnorm p R)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) : IntrinsicShortLoop g hEnorm p R :=
  ⟨intrinsicShortLoopDeck g hEnorm p hloc a b,
    (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hab).trans_lt hab,
    (intrinsicShortLoopDeck_proj g hEnorm p hloc a hab).trans b.property.2⟩

/-- Product length is at most the sum of factor lengths. -/
theorem intrinsicShortLoopMul_norm_le (a b : IntrinsicShortLoop g hEnorm p R)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) :
    ‖(intrinsicShortLoopMul g hEnorm p hloc a b hab : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
  intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hab

/-- Composition of actual deck maps is the deck map of the actual product
on the common radial budget ball. This is the geometric associativity engine. -/
theorem intrinsicShortLoopDeck_mul (a b : IntrinsicShortLoop g hEnorm p R)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) :
    EqOn (intrinsicShortLoopDeck g hEnorm p hloc a ∘ intrinsicShortLoopDeck g hEnorm p hloc b)
      (intrinsicShortLoopDeck g hEnorm p hloc (intrinsicShortLoopMul g hEnorm p hloc a b hab))
      (Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(b : E)‖))) := by
  let D := intrinsicShortLoopDeck g hEnorm p hloc
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let S := Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(b : E)‖))
  have hc := intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  have hxb (x : E) (hx : x ∈ S) : ‖(b : E)‖ + ‖x‖ < R := by
    have hh : ‖x‖ < R - (‖(a : E)‖ + ‖(b : E)‖) := by
      simpa only [S, Metric.mem_ball, dist_zero_right] using hx
    linarith [norm_nonneg (a : E)]
  have hxa (x : E) (hx : x ∈ S) : ‖(a : E)‖ + ‖D b x‖ < R := by
    have hh : ‖x‖ < R - (‖(a : E)‖ + ‖(b : E)‖) := by
      simpa only [S, Metric.mem_ball, dist_zero_right] using hx
    have hb := intrinsicShortLoopDeck_norm_le g hEnorm p hloc b (hxb x hx)
    change ‖D b x‖ ≤ ‖(b : E)‖ + ‖x‖ at hb
    linarith
  have hxc (x : E) (hx : x ∈ S) : ‖(c : E)‖ + ‖x‖ < R := by
    have hh : ‖x‖ < R - (‖(a : E)‖ + ‖(b : E)‖) := by
      simpa only [S, Metric.mem_ball, dist_zero_right] using hx
    change ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ at hc
    linarith
  have hcont (d : IntrinsicShortLoop g hEnorm p R) :=
    (intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc d).contMDiffOn.continuousOn
  have hmapb : MapsTo (D b) S (Metric.ball (0 : E) (R - ‖(a : E)‖)) := by
    intro x hx
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hxa x hx]
  have hbs : S ⊆ Metric.ball (0 : E) (R - ‖(b : E)‖) := by
    intro x hx
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hxb x hx]
  have hcs : S ⊆ Metric.ball (0 : E) (R - ‖(c : E)‖) := by
    intro x hx
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hxc x hx]
  apply hloc.eqOn_lifts_of_isPreconnected Metric.isOpen_ball (convex_ball _ _).isPreconnected
    ((hcont a).comp ((hcont b).mono hbs) hmapb) ((hcont c).mono hcs)
  · intro x hx
    simp only [Function.comp_apply, Metric.mem_ball, dist_zero_right]
    exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a (hxa x hx)).trans_lt (hxa x hx)
  · intro x hx
    simp only [Metric.mem_ball, dist_zero_right]
    exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc c (hxc x hx)).trans_lt (hxc x hx)
  · intro x hx
    exact ((intrinsicShortLoopDeck_proj g hEnorm p hloc a (hxa x hx)).trans
      (intrinsicShortLoopDeck_proj g hEnorm p hloc b (hxb x hx))).trans
      (intrinsicShortLoopDeck_proj g hEnorm p hloc c (hxc x hx)).symm
  · exact Metric.mem_ball_self (sub_pos.mpr hab)
  · change D a (D b 0) = D c 0
    dsimp only [D]
    rw [intrinsicShortLoopDeck_zero, intrinsicShortLoopDeck_zero]
    rfl

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
