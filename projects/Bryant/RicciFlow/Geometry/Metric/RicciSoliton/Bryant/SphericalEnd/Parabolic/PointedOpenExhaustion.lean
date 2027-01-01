/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedCylinderWindows
import DifferentialGeometry.Topology.Exhaustion

/-! # Nested open domains for the pointed cylindrical convergence maps -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {p : ℕ → M} {r : ℕ → ℝ} {α : RoundLink}

/-- After a finite prefix the actual charts may be used on nested whole-link
open neighborhoods of their common marked point. Every compact subset of the
limit cylinder lies in all sufficiently late neighborhoods. -/
theorem PointedCylinderWindowLimit.exists_pointed_open_exhaustion
    (D : PointedCylinderWindowLimit g p r α) : ∃ (B : ℕ) (a : ℕ → ℕ),
    Monotone a ∧ Tendsto a atTop atTop ∧
    ExhaustsByOpen (fun n => (cylinderWindow ((a n : ℝ)+1) : Set RoundCylinder)) ∧
    ∀ n, (α,0) ∈ cylinderWindow ((a n : ℝ)+1) ∧
      (cylinderWindow ((a n : ℝ)+1) : Set RoundCylinder) ⊆ (D.chart (n+B)).source ∧
      D.chart (n+B) (α,0) = p (n+B) := by
  classical
  choose N hN using D.windows
  let B := N 0
  let a (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n+B) n
  have hna (n : ℕ) : N (a n) ≤ n+B :=
    Nat.findGreatest_spec (P := fun k => N k ≤ n+B) (Nat.zero_le n) (Nat.le_add_left B n)
  have hmono : Monotone a := by
    intro i j hij
    exact Nat.le_findGreatest ((Nat.findGreatest_le _).trans hij)
      ((hna i).trans (Nat.add_le_add_right hij B))
  have ha : Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest ((le_max_left ..).trans hn)
      (((le_max_right ..).trans hn).trans (Nat.le_add_right n B))
  refine ⟨B,a,hmono,ha,⟨fun n => (cylinderWindow _).isOpen,?_,?_⟩,?_⟩
  · intro n x hx
    have h : ((a n : ℕ) : ℝ) ≤ a (n+1) := Nat.cast_le.mpr (hmono (Nat.le_succ n))
    obtain ⟨hl,hr⟩ := hx.2
    exact ⟨mem_univ _,by constructor <;> dsimp at * <;> linarith⟩
  · intro K hK
    obtain ⟨C,hC⟩ := (hK.image (continuous_abs.comp (continuous_snd (X := RoundLink)))).bddAbove
    obtain ⟨m,hm⟩ := exists_nat_gt C
    obtain ⟨L,hL⟩ := eventually_atTop.mp (ha.eventually_ge_atTop m)
    refine ⟨L,fun n hn x hx => ?_⟩
    have hc := abs_le.mp (hC (mem_image_of_mem _ hx))
    have hmn : (m:ℝ) ≤ a n := Nat.cast_le.mpr (hL _ hn)
    exact ⟨mem_univ _,by constructor <;> linarith⟩
  · intro n
    obtain ⟨hs,_⟩ := hN (a n)
    have he : n+B-N (a n)+N (a n) = n+B := Nat.sub_add_cancel (hna n)
    have hpos : (0:ℝ) < (a n:ℝ)+1 := by positivity
    refine ⟨⟨mem_univ _,neg_lt_zero.mpr hpos,hpos⟩,?_,D.pointed _⟩
    simpa only [he] using hs (n+B-N (a n))

end BryantBlueprint.SphericalEnd
