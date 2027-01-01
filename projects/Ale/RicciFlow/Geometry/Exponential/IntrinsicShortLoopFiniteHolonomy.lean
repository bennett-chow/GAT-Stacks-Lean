/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopUniformGap
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopFaithfulRotation
import Mathlib.GroupTheory.Finiteness

/-! # Finite corrected holonomy from actual short loops

Dimension and target accuracy determine all smallness constants before the
geometry. The actual rotation gap, finite quotient group and faithful
correction construct a finite subgroup of the original orthogonal group.
The correction is surjective onto that subgroup, preserves actual local
products in their reversed holonomy order, and has exactly the proved
rotation classes as fibers.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
universe u v w
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Dimension and target accuracy alone determine a scale and curvature
threshold producing an actual finite corrected holonomy group. The correction
has exactly the actual rotation classes as fibers and preserves every local
product inside the explicit summed-length cutoff. -/
theorem exists_uniform_intrinsicShortLoop_finite_holonomy (n : ℕ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ η > 0, ∃ κ > 0, κ ≤ η ^ 2 ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (_ : Module.finrank ℝ E = n)
      (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
      {K : ℝ} (_ : 0 < K)
      (_ : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K) (p : M)
      {R : ℝ} (_ : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
      (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
        (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
      (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
      (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (_ : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
        (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
      (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
      (_ : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
        let Z := (LeviCivita G) (fun y => e y w) x
            ((NormedSpace.fromTangentSpace x).symm X)
        Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
      (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
        G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
      (_ : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
      (_ : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
      (_ : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
        (fun s => e (s • x) w) univ t = 0)
      {D : ℝ} (_ : 0 < D)
      (_ : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D),
      let W := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
      let N := LinearIsometryEquiv.nestedApproximationCount n (η / 2)
      let L := 2 * (64 : ℝ) ^ N * ((W : ℝ) * D)
      20 * L < R → K * L ^ 2 ≤ κ →
      ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρR : 20 * ρ < R),
        128 * (W : ℝ) * D ≤ ρ ∧ ρ ≤ L ∧ K * ρ ^ 2 ≤ κ ∧
        ∃ J : Subgroup (E ≃ₗᵢ[ℝ] E), Finite J ∧ Nat.card J < W ∧
          ∃ B : {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2} → J,
            Function.Surjective B ∧
            (∀ a, ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val
              ).toContinuousLinearMap - (B a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap‖ < τ) ∧
            B ⟨intrinsicShortLoopUnit g hEnorm p (by linarith), by
              change ‖(0 : E)‖ < ρ / 2
              rw [norm_zero]
              positivity⟩ = 1 ∧
            (∀ a b, B a = B b ↔
              ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val
                ).toContinuousLinearMap -
                (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b.val
                ).toContinuousLinearMap‖ < 3 / 4000) ∧
            (∀ a b, ∀ hab : ‖(a.val : E)‖ + ‖(b.val : E)‖ < ρ / 2,
              B ⟨intrinsicShortLoopMul g hEnorm p hloc a.val b.val (by linarith),
                (intrinsicShortLoopMul_norm_le g hEnorm p hloc a.val b.val
                  (by linarith)).trans_lt hab⟩ = B b * B a) ∧
            ∀ a b : J, a ≠ b → (3 / 4000 : ℝ) - 2 * τ ≤
              ‖(a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap -
                (b : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap‖ := by
  obtain ⟨ε, hε, hfaith⟩ := exists_uniform_intrinsicShortLoop_faithful_rotation.{u, v, w}
    n (show 0 < τ / 4 by positivity)
  let θ : ℝ := min (1 / 4000) (min (τ / 4) (ε / 4))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθsmall : θ ≤ 1 / 4000 := min_le_left _ _
  have hθτ : θ ≤ τ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hθε : θ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη, hηsmall, hgapSpec⟩ := exists_uniform_intrinsicShortLoop_rotation_gap.{u, v, w}
    n hθ hθsmall
  let κ : ℝ := min (η ^ 2) (min (ε / 116) (τ / 108))
  have hκ : 0 < κ := lt_min (sq_pos_of_pos hη) (lt_min (by positivity) (by positivity))
  have hκη : κ ≤ η ^ 2 := min_le_left _ _
  have hκε : κ ≤ ε / 116 := (min_le_right _ _).trans (min_le_left _ _)
  have hκτ : κ ≤ τ / 108 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, κ, hκ, hκη, ?_⟩
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ _ _ _ hn
    g hEnorm K hK hsec p R hR hloc G e he ho hframe hmetric he0 hcomp hrad D hD hdist
  subst n
  let W := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000)
  let N := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (η / 2)
  let L := 2 * (64 : ℝ) ^ N * ((W : ℝ) * D)
  change 20 * L < R → K * L ^ 2 ≤ κ → _
  intro hLR hKL
  have hW : 1 ≤ (W : ℝ) := by
    exact_mod_cast LinearIsometryEquiv.nestedApproximationCount_pos
      (Module.finrank ℝ E) (3 / 4000)
  have hWD : 0 < (W : ℝ) * D := by nlinarith
  have hDle : D ≤ (W : ℝ) * D := by nlinarith
  have hdist' (q : M) : Manifold.riemannianEDist I p q ≤ ENNReal.ofReal ((W : ℝ) * D) :=
    (hdist q).trans (ENNReal.ofReal_le_ofReal hDle)
  have hg := hgapSpec E H I M rfl g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric he0 hcomp hrad hWD hdist'
  change 20 * L < R → K * L ^ 2 ≤ η ^ 2 → _ at hg
  obtain ⟨ρ, hρ, hρlow, hρL, hρR, _, d, _, hgapFull⟩ := hg hLR (hKL.trans hκη)
  have hρK : K * ρ ^ 2 ≤ κ := by
    apply le_trans _ hKL
    gcongr
  have hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have hh : η ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by gcongr
    exact hρK.trans (hκη.trans hh)
  have hbudget : 3 * ρ < R := by linarith
  have hgap (a : IntrinsicShortLoop g hEnorm p R) (ha : ‖(a : E)‖ < ρ)
      (hrot : ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
        ).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < 1 / 1000) :
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < θ := (hgapFull a ha hrot).1
  have hsize : 128 * (W : ℝ) * D ≤ ρ := by nlinarith
  have hdef : θ + 29 * K * ρ ^ 2 < ε := by nlinarith
  obtain ⟨group, hone, hmul, j, hinj, hj⟩ := hfaith E H I M rfl
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hcomp hrad
    hρ hbudget hKρ hgap hθsmall hD hdist hsize hdef
  let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
  let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
  let Q := Quotient S
  let q : T → Q := Quotient.mk S
  let : Group Q := group
  obtain ⟨hfinite, hcard⟩ := intrinsicShortLoopRotationClasses_finite_card
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad
    hρ hbudget hKρ hgap hθsmall
  let : Finite Q := hfinite
  let : Finite Qᵐᵒᵖ := Finite.of_equiv Q MulOpposite.opEquiv
  let J := j.range
  let B : T → J := fun a => j.rangeRestrict (MulOpposite.op (q a))
  have hfiniteJ : Finite J := Finite.of_surjective j.rangeRestrict j.rangeRestrict_surjective
  have hcardJ : Nat.card J < W := by
    have hh := Nat.card_le_card_of_surjective j.rangeRestrict j.rangeRestrict_surjective
    rw [← Nat.card_congr (MulOpposite.opEquiv : Q ≃ Qᵐᵒᵖ)] at hh
    exact hh.trans_lt hcard
  have hBsurj : Function.Surjective B := by
    intro b
    obtain ⟨x, hx⟩ := j.rangeRestrict_surjective b
    refine ⟨x.unop.out, ?_⟩
    change j.rangeRestrict (MulOpposite.op (Quotient.mk S x.unop.out)) = b
    rw [Quotient.out_eq, MulOpposite.op_unop]
    exact hx
  have hBnear (a : T) :
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val
        ).toContinuousLinearMap - (B a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap‖ < τ := by
    have hh := hj a
    change ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val
      ).toContinuousLinearMap - (j (MulOpposite.op (q a))).toContinuousLinearMap‖ < _
    nlinarith
  have hBfiber (a b : T) : B a = B b ↔
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a.val
        ).toContinuousLinearMap -
        (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b.val
        ).toContinuousLinearMap‖ < 3 / 4000 := by
    constructor
    · intro hab
      have hh := hinj (congrArg Subtype.val hab)
      have hq : q a = q b := MulOpposite.op_injective hh
      exact Quotient.exact hq
    · intro hab
      have hh : q a = q b := Quotient.sound hab
      exact congrArg (fun x : Q => j.rangeRestrict (MulOpposite.op x)) hh
  refine ⟨ρ, hρ, hρR, hsize, hρL, hρK, J, hfiniteJ, hcardJ,
    B, hBsurj, hBnear, ?_, hBfiber, ?_, ?_⟩
  · apply Subtype.ext
    change j (MulOpposite.op _) = 1
    have hh := congrArg (fun x : Q => j (MulOpposite.op x)) hone
    exact hh.symm.trans j.map_one
  · intro a b hab
    apply Subtype.ext
    have hh := hmul a b hab
    change (q a) * (q b) = _ at hh
    change j (MulOpposite.op _) = j (MulOpposite.op (q b)) * j (MulOpposite.op (q a))
    have hh' := congrArg (fun x : Q => j (MulOpposite.op x)) hh
    exact hh'.symm.trans (j.map_mul _ _)
  · intro u v huv
    obtain ⟨a, rfl⟩ := hBsurj u
    obtain ⟨b, rfl⟩ := hBsurj v
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    have hsep : (3 / 4000 : ℝ) ≤
        ‖(A a.val).toContinuousLinearMap - (A b.val).toContinuousLinearMap‖ := by
      by_contra hnot
      exact huv ((hBfiber a b).mpr (lt_of_not_ge hnot))
    have ha := hBnear a
    have hb := hBnear b
    have ht := norm_sub_le_norm_sub_add_norm_sub (A a.val).toContinuousLinearMap
      (B a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap (A b.val).toContinuousLinearMap
    have ht' := norm_sub_le_norm_sub_add_norm_sub (B a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap
      (B b : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap (A b.val).toContinuousLinearMap
    rw [norm_sub_rev (B b : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap] at ht'
    change (3 / 4000 : ℝ) - 2 * τ ≤
      ‖(B a : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap -
        (B b : E ≃ₗᵢ[ℝ] E).toContinuousLinearMap‖
    linarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
