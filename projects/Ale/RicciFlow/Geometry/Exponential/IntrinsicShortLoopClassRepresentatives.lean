/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClassCount
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClassProducts
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopSubdivision
import RicciFlow.Data.List.NodupChain

/-! # Uniformly short representatives of actual rotation classes

Actual subdivisions show that every rotation class is reachable by short
right factors. Removing repeated classes bounds the number of factors. The
proved product comparison transfers each edge to a successively constructed
short representative, retaining every partial-product radius bound.
-/

noncomputable section
open Bundle Set MeasureTheory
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

/-- Every half-radius actual loop is rotation-equivalent to an actual loop
whose length is less than `10 W D`, where `W` is selected solely by dimension.
The original radius is retained; `128 W D ≤ ρ` supplies all product margins. -/
theorem exists_intrinsicShortLoop_short_rotation_representative
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hbudget : 3 * ρ < R) (hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2)
    (hgap : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < θ)
    (hθsmall : θ ≤ 1 / 4000) {D : ℝ} (hD : 0 < D)
    (hdist : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D)
    (hsize : 128 *
      (LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000) : ℝ) * D ≤ ρ)
    (a : IntrinsicShortLoop g hEnorm p R) (ha : ‖(a : E)‖ < ρ / 2) :
    ∃ b : IntrinsicShortLoop g hEnorm p R,
      ‖(b : E)‖ < 10 *
        (LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000) : ℝ) * D ∧
      ‖(b : E)‖ < ρ / 2 ∧
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap‖ <
        3 / 4000 := by
  classical
  let W := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (3 / 4000)
  have hW : 1 ≤ (W : ℝ) := by
    exact_mod_cast LinearIsometryEquiv.nestedApproximationCount_pos
      (Module.finrank ℝ E) (3 / 4000)
  change 128 * (W : ℝ) * D ≤ ρ at hsize
  have hDsmall : 10 * D < ρ / 2 := by nlinarith
  have hRp : 0 < R := by linarith
  let S := intrinsicShortLoopRotationSetoid g hEnorm hK hsec p hR hloc
    G e he ho hframe hmetric hrad hbudget hKρ hgap hθsmall
  let T := {a : IntrinsicShortLoop g hEnorm p R // ‖(a : E)‖ < ρ / 2}
  let Q := Quotient S
  let q : T → Q := Quotient.mk S
  obtain ⟨hfinite, hcard⟩ := intrinsicShortLoopRotationClasses_finite_card
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad
    hρ hbudget hKρ hgap hθsmall
  let : Finite Q := hfinite
  let : Fintype Q := Fintype.ofFinite Q
  have hcard' : Fintype.card Q < W := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  let edge : Q → Q → Prop := fun x y =>
    ∃ u v : T, ∃ b : IntrinsicShortLoop g hEnorm p R,
      q u = x ∧ q v = y ∧ ‖(b : E)‖ ≤ 10 * D ∧
      ∃ hab : ‖(u.val : E)‖ + ‖(b : E)‖ < R,
        intrinsicShortLoopMul g hEnorm p hloc u.val b hab = v.val
  let z : T := ⟨intrinsicShortLoopUnit g hEnorm p hRp, by
    change ‖(0 : E)‖ < ρ / 2
    rw [norm_zero]
    positivity⟩
  have hreach : Relation.ReflTransGen edge (q z) (q ⟨a, ha⟩) := by
    obtain ⟨N, _, A, B, hA0, hAN, hAn, hAB⟩ := exists_intrinsicShortLoop_subdivision
      g hEnorm hK hsec p hR hloc G hmetric hcomp hD hdist a (by linarith)
    let A' : Fin (N + 1) → T := fun i => ⟨A i, (hAn i).trans_lt ha⟩
    have hpath : ∀ i : Fin (N + 1), Relation.ReflTransGen edge (q (A' 0)) (q (A' i)) := by
      intro i
      induction i using Fin.induction with
      | zero => exact .refl
      | succ i ih =>
        apply ih.tail
        refine ⟨A' i.castSucc, A' i.succ, B i, rfl, rfl, (hAB i).1, (hAB i).2.1, ?_⟩
        exact Subtype.ext (hAB i).2.2
    have hzero : A' 0 = z := by
      apply Subtype.ext
      exact Subtype.ext hA0
    have hlast : A' (Fin.last N) = ⟨a, ha⟩ := by
      apply Subtype.ext
      exact Subtype.ext hAN
    simpa only [hzero, hlast] using hpath (Fin.last N)
  obtain ⟨l, _, hl, hlast, hlen⟩ := hreach.exists_nodup_chain_length_lt_card
  have hrealize : ∀ (l : List Q) (x : Q) (k : ℕ) (u : T),
      List.IsChain edge (x :: l) → q u = x → ‖(u.val : E)‖ ≤ 10 * D * k →
      k + l.length < W →
      ∃ v : T, q v = (x :: l).getLast (List.cons_ne_nil _ _) ∧
        ‖(v.val : E)‖ ≤ 10 * D * (k + l.length : ℕ) := by
    intro l
    induction l with
    | nil =>
      intro x k u _ hu hun _
      exact ⟨u, hu, by simpa only [List.length_nil, Nat.add_zero] using hun⟩
    | cons y l ih =>
      intro x k u hchain hu hun hlen
      obtain ⟨u₀, v₀, b, hu₀, hv₀, hbn, hab₀, heq⟩ := hchain.rel
      have hbhalf : ‖(b : E)‖ < ρ / 2 := hbn.trans_lt hDsmall
      have hab : ‖(u.val : E)‖ + ‖(b : E)‖ < R := by linarith [u.property]
      let c := intrinsicShortLoopMul g hEnorm p hloc u.val b hab
      have hcn : ‖(c : E)‖ ≤ 10 * D * (k + 1 : ℕ) := by
        have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc u.val b hab
        change ‖(c : E)‖ ≤ _ at hh
        push_cast
        nlinarith
      have hk : k + 1 < W := by simp only [List.length_cons] at hlen; omega
      have hkR : (k + 1 : ℝ) < W := by exact_mod_cast hk
      have hcsmall : ‖(c : E)‖ < ρ / 2 := by
        have hcn' : ‖(c : E)‖ ≤ 10 * D * (k + 1) := by exact_mod_cast hcn
        nlinarith
      let c' : T := ⟨c, hcsmall⟩
      have hrel : S.r u₀ u := Quotient.exact (hu₀.trans hu.symm)
      have hprod := norm_intrinsicShortLoopRotation_products_sub_lt_of_related
        g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad
        hbudget hKρ hgap hθsmall u₀.val b u.val b u₀.property hbhalf u.property hbhalf
        hab₀ hab hrel (by simp)
      have hclass : q c' = y := by
        apply Eq.trans _ hv₀
        apply Quotient.sound
        change ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric c
          ).toContinuousLinearMap -
          (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric v₀.val
          ).toContinuousLinearMap‖ < _
        rw [norm_sub_rev]
        simpa only [heq] using hprod
      obtain ⟨v, hv, hvn⟩ := ih y (k + 1) c' hchain.tail hclass hcn (by
        simp only [List.length_cons] at hlen
        omega)
      refine ⟨v, ?_, ?_⟩
      · simpa only [List.getLast_cons_cons] using hv
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hvn
  obtain ⟨b, hb, hbn⟩ := hrealize l (q z) 0 z hl rfl (by
    change ‖(0 : E)‖ ≤ _
    simp) (by omega)
  have hrel : S.r ⟨a, ha⟩ b := Quotient.exact (hlast.symm.trans hb.symm)
  refine ⟨b.val, ?_, b.property, hrel⟩
  have hlenR : (l.length : ℝ) < W := by exact_mod_cast hlen.trans hcard'
  simp only [Nat.zero_add] at hbn
  nlinarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
