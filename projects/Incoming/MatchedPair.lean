/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the common completion.
-/
import LabelEstimates
import OutgoingOpen
import RowDistance

/-! # The same terminal homeomorphism and the same regular labels

The signed family takes the incoming and outgoing metrics on different
source manifolds. Both markings take values in the given terminal completion.
The remaining estimates involve only the intrinsic outgoing distances on
the regular lifts and the fixed distance on terminal point labels.
-/

noncomputable section
open Filter Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Z V : Type} [TopologicalSpace Z] [TopologicalSpace V]
    [ChartedSpace F Z] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, F) ∞ Z] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space Z] [T2Space V] [ConnectedSpace Z] [ConnectedSpace V]
    {X Y N S P : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace N] [TopologicalSpace S] [MetricSpace P]

/-- The output of the incoming marking and the outgoing slices determines
one pair of families before any uniform estimates on the restart. -/
theorem matched_pair {T L : ℝ} (hL : 0 < L)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Z) (p : Z → X) (π : X → N)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V) (q : V → Y) (r : Y → N)
    (i : S → P) (l : S → N) (cl : Continuous l) (D : N → N → ℝ)
    (left : MarkedTarget T g p π i l D)
    (right : ∀ (e : P ≃ₜ N),
      ∃ k : S → V, Continuous k ∧ DenseRange k ∧ (∀ x, r (q (k x)) = l x) ∧
      ∃ (B : ℝ → Slice.{0} P) (a : ∀ t, S → (B t).space),
        ∀ t ∈ Ioo 0 L, Represents (h t) q r e (B t) ∧
          OutgoingLift (h t) q r e k (B t) (a t) ∧
          Continuous (a t) ∧ DenseRange (a t) ∧
          (∀ x, (B t).map (a t x) = e.symm (l x)) ∧
          (∀ x y, dist (a t x) (a t y) = (riemannianEDistOf (h t) (k x) (k y)).toReal)) :
    ∃ _ : CompactSpace P, ∃ _ : Nonempty P, ∃ e : P ≃ₜ N,
      (∀ x, e (i x) = l x) ∧ (∀ u : P → N, Continuous u → (∀ x, u (i x) = l x) → u = e) ∧
      (∀ y z, dist (e.symm y) (e.symm z) = D y z) ∧
      ∃ k : S → V, Continuous k ∧ DenseRange k ∧ (∀ x, r (q (k x)) = l x) ∧
      ∃ (A B : ℝ → Slice.{0} P) (a : ∀ t, S → (B t).space),
        (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) p π e (A t)) ∧
        markedAt (fun t => (A t).map) (𝓝[<] 0) ∧
        let d := fun t x y => (riemannianEDistOf (h t) (k x) (k y)).toReal
        let D₀ := fun x y => D (l x) (l y)
        (∀ x y, dist (i x) (i y) = D₀ x y) ∧
        (∀ t ∈ Ioo 0 L, Represents (h t) q r e (B t) ∧
          OutgoingLift (h t) q r e k (B t) (a t) ∧
          Continuous (a t) ∧ DenseRange (a t) ∧
          (∀ x, (B t).map (a t x) = i x) ∧
          (∀ x y, dist (a t x) (a t y) = d t x y)) ∧
        (RegularCenters d D₀ → PairUpper d D₀ → PairLower d D₀ → SignedBounds A B) := by
  obtain ⟨cp, np, e, he, hu, hD, A, hA, ha, _⟩ := left
  obtain ⟨k, ck, dk, hk, B, a, hb⟩ := right e
  refine ⟨cp, np, e, he, hu, hD, k, ck, dk, hk, A, B, a, hA, ha, ?_⟩
  intro d D₀
  have hi (x : S) : e.symm (l x) = i x := by rw [← he, e.symm_apply_apply]
  have ci : Continuous i := funext hi ▸ (e.symm.continuous.comp cl : Continuous (e.symm ∘ l))
  have hid (x y : S) : dist (i x) (i y) = D₀ x y := by
    rw [← hi, ← hi y]
    exact hD _ _
  refine ⟨hid, ?_, signed_of_labels A B ha a i ci d D₀ hid ?_⟩
  · intro t ht
    obtain ⟨hr, hl, ca, da, hm, hd⟩ := hb t ht
    exact ⟨hr, hl, ca, da, fun x => (hm x).trans (hi x), hd⟩
  filter_upwards [Ioo_mem_nhdsGT hL] with t ht
  obtain ⟨_, _, _, da, hm, hd⟩ := hb t ht
  exact ⟨da, fun x => (hm x).trans (hi x), hd⟩

end MMPCheck
end
