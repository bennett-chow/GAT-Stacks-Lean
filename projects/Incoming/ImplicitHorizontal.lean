/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import NodePole
import ImplicitRicciStep
import GridMetricLimit

/-! # The uniform horizontal estimate at one prescribed proper clock -/

noncomputable section

open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "J" => 𝓘(ℝ, F)
local notation "n" => Module.finrank ℝ E

omit [SigmaCompactSpace G] [T2Space G] [FiniteDimensional ℂ F] in
private theorem trace_bounds (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (hn : 0 < n) (inj : ∀ x, Function.Injective (mfderiv I J f x))
    (c : ℝ) (hc : 0 < c)
    (cmp : ∀ x v, c * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ g.inner x v v) :
    (∀ x, 0 < markedTrace g h f x) ∧ BddAbove (range (markedTrace g h f)) := by
  have one (x : G) (i : Fin n) : g.inner x (frame g x i) (frame g x i) = 1 :=
    (frame_orthonormal g x i i).trans (ite_eq_left rfl)
  constructor
  · intro x
    rw [← marked_diagonal]
    refine Finset.sum_pos (fun i _ => h.pos (f x) _ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    intro bad
    have z := inj x (bad.trans (map_zero (mfderiv I J f x)).symm)
    have eq := one x i
    simp [z] at eq
  · refine ⟨(n : ℝ) / c, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← marked_diagonal, le_div_iff₀ hc, mul_comm, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun i _ => cmp x (frame g x i))) ?_
    simp [one]

/-- The comparison is uniform even though each node starts with a
potentially different and arbitrarily small positive lower constant. -/
theorem implicit_horizontal [T2Space B] (Q : SmoothRiemannianMetric I G)
    (h : SmoothRiemannianMetric J B) (f : G → B) : ImplicitHorizontal Q h f := by
  intro herm kh hf inj q hq W pw hw A χ curvature a κ t T b hn ha hκ ht stop small poles
    p hp final P m u₀ s u grid last mesh realized conv
  let v := fun N : ℕ => u (N - 1) ((N - 1) + 1)
  have shift : Tendsto (fun i : ℕ => i - 1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+1)] with i hi using by omega
  have limit (K) (hc : IsCompact K) : TendstoUniformlyOn v p atTop K :=
    fun _ hu => shift.eventually (conv K hc _ hu)
  refine grid_metric_limit Q h f herm kh hf a κ t hn ha hκ ht.1 small
    (A + t • χ) p hp final v limit ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  cases N with
  | zero => exact (lt_irrefl _ hN).elim
  | succ N =>
    obtain ⟨g, initial, rep, steps⟩ := realized N
    obtain ⟨_, hu, eq⟩ := rep (N+1) le_rfl
    rw [last] at eq
    refine ⟨g, hu, ⟨initial, ?_⟩, eq⟩
    intro k hk
    obtain ⟨kg, bd, law, c, hc, cmp⟩ := steps k hk
    obtain ⟨old, ho, eo⟩ := rep k (Nat.le_of_lt hk)
    obtain ⟨_, hs, es⟩ := rep (k+1) hk
    obtain ⟨pos, upper⟩ := trace_bounds _ h f hn inj c hc cmp
    have time := (grid N).time hk
    obtain ⟨ψ, sm, neg, pole, cost⟩ := node_pole _ kg b _
      ⟨time.1, time.2.trans_lt stop⟩ A χ poles _ hs bd es
    refine ⟨kg, pos, upper, ?_, ψ, n, sm, neg, pole, cost⟩
    have step : s N (k+1) - s N k = t / ((N + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using mesh N k hk
    rw [← step]
    refine implicit_ricci_step (g k) (g (k+1)) old kg q hq W pw hw χ curvature _
      (sub_pos.mpr ((grid N).inc k hk)) _ _ _ ho hs eo ?_ (law.symm.trans ((grid N).solve k hk).2)
    rw [es, sub_smul]
    abel

end MMPCheck.Projective
end
