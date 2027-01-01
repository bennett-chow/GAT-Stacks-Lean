import RicciFlow.CheegerNaber2015.FourManifold.Body.Vitali
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-! Separate child collars across overlapping patches while covering the irregular cores. -/
noncomputable section
open Set Metric
namespace DifferentialGeometry.FourManifold

/-- A finite family from multiple overlapping parent patches can be thinned simultaneously.
The retained quarter-balls are disjoint, while each original whole ball lies inside a retained
double ball. Radius order is controlled together with actual center displacement. -/
theorem exists_separated_quarter_balls {X J : Type*} [PseudoMetricSpace X] [Finite J]
    (p : J → X) (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ S : Finset J, (S : Set J).PairwiseDisjoint (fun j => closedBall (p j) (r j / 4)) ∧
      ∀ i, ∃ j ∈ S, r i ≤ (9 / 8) * r j ∧
        dist (p i) (p j) ≤ (r i + r j) / 4 ∧ ball (p i) (r i) ⊆ ball (p j) (2 * r j) := by
  classical
  let := Fintype.ofFinite J
  let R := ∑ j, r j
  have hbound (j : J) : r j ≤ R :=
    Finset.single_le_sum (fun i _ => (hr i).le) (Finset.mem_univ j)
  let B (j : J) := closedBall (p j) (r j/4)
  obtain ⟨S,_,hdis,h⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B univ r
    (9/8) (by norm_num) (fun j _ => (hr j).le) R (fun j _ => hbound j)
    (fun j _ => ⟨p j,mem_closedBall_self (by linarith [hr j])⟩)
  refine ⟨S.toFinite.toFinset,by simpa using hdis,fun i => ?_⟩
  obtain ⟨j,hj,⟨z,hzi,hzj⟩,hs⟩ := h i (mem_univ i)
  have hnear : dist (p i) (p j) ≤ (r i+r j)/4 := by
    have h₁ : dist z (p i) ≤ r i/4 := hzi
    have h₂ : dist z (p j) ≤ r j/4 := hzj
    have ht := dist_triangle (p i) z (p j)
    rw [dist_comm (p i) z] at ht
    linarith
  refine ⟨j,S.toFinite.mem_toFinset.mpr hj,hs,hnear,fun z hz => ?_⟩
  change dist z (p j) < 2*r j
  have h₁ : dist z (p i) < r i := hz
  linarith [dist_triangle z (p i) (p j),hr j]

/-- Regularity outside a family of candidate balls and on the fixed inner annulus of each
candidate gives the same lower radius bound outside *disjoint* smaller child collars. -/
theorem exists_separated_core_cover_of_regular_annuli {X J : Type*} [PseudoMetricSpace X]
    [Finite J] (p : J → X) (r : J → ℝ) (hr : ∀ j, 0 < r j) (K : Set X) (P : X → Prop)
    {t : ℝ} (houtside : ∀ x ∈ K, (∀ j, x ∉ ball (p j) (r j)) → P x)
    (hann : ∀ j x, t * r j ≤ dist x (p j) → dist x (p j) ≤ 2 * r j → P x) :
    ∃ S : Finset J, (S : Set J).PairwiseDisjoint (fun j => closedBall (p j) (r j / 4)) ∧
      ∀ x ∈ K, (∀ j ∈ S, x ∉ ball (p j) (t * r j)) → P x := by
  obtain ⟨S,hd,hcap⟩ := exists_separated_quarter_balls p r hr
  refine ⟨S,hd,fun x hx hmiss => ?_⟩
  by_cases hh : ∃ i, x ∈ ball (p i) (r i)
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨j,hj,_,_,hsub⟩ := hcap i
    exact hann j x (not_lt.mp (hmiss j hj)) (mem_ball.mp (hsub hi)).le
  · exact houtside x hx (not_exists.mp hh)

end DifferentialGeometry.FourManifold
