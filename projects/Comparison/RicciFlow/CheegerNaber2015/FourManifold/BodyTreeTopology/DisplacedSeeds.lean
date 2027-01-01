import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.Selection

/-! One uniform Vitali choice over every seed of the parent, including across patch overlaps. -/
noncomputable section
open Set Metric
namespace DifferentialGeometry.FourManifold

/-- Disjoint child quarter-balls, chosen on the entire original core. Relocation of each seed is
allowed, and a finite mesh gives a bound for the same family which covers the core. -/
theorem exists_global_disjoint_body_seeds {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (p : K → X) (r : K → ℝ) {a R : ℝ} (ha : 0 < a)
    (hr : ∀ j, a ≤ r j ∧ r j ≤ R) (hmove : ∀ j : K, dist j.val (p j) ≤ r j / 8)
    (T : Finset X) (hmesh : ∀ j, ∃ t ∈ T, dist t (p j) ≤ a / 8) :
    ∃ S : Finset K, S.card ≤ T.card ∧
      (S : Set K).PairwiseDisjoint (fun j => closedBall (p j) (r j / 4)) ∧
      ∀ y ∈ K, ∃ j ∈ S, dist y (p j) < r j := by
  classical
  let B (j : K) := closedBall (p j) (r j/4)
  obtain ⟨S,_,hdis,hcap⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B univ r
    (9/8) (by norm_num) (fun j _ => (ha.trans_le (hr j).1).le) R (fun j _ => (hr j).2)
    (fun j _ => ⟨p j,mem_closedBall_self (by linarith [(hr j).1])⟩)
  choose t ht hnear using fun j : S => hmesh j.val
  let w (j : S) : (T : Set X) := ⟨t j,ht j⟩
  have hinj : Function.Injective w := by
    intro i j hij
    apply Subtype.ext
    by_contra H
    have he : t i = t j := congrArg Subtype.val hij
    have hi : t i ∈ B i.val := mem_closedBall.mpr (by linarith [hnear i,(hr i.val).1])
    have hj : t i ∈ B j.val := mem_closedBall.mpr (by rw [he]; linarith [hnear j,(hr j.val).1])
    exact Set.disjoint_left.mp (hdis i.property j.property H) hi hj
  let : Finite S := Finite.of_injective w hinj
  let := Fintype.ofFinite S
  refine ⟨S.toFinite.toFinset,by simpa using Fintype.card_le_of_injective w hinj,
    by simpa using hdis,
    fun y hy => ?_⟩
  let i : K := ⟨y,hy⟩
  obtain ⟨j,hj,⟨z,hzi,hzj⟩,hle⟩ := hcap i (mem_univ _)
  have h₁ : dist z (p i) ≤ r i/4 := hzi
  have h₂ : dist z (p j) ≤ r j/4 := hzj
  have H := dist_triangle4 y (p i) z (p j)
  have h₃ : dist y (p i) ≤ r i/8 := hmove i
  rw [dist_comm (p i) z] at H
  exact ⟨j,S.toFinite.mem_toFinset.mpr hj,by linarith [(hr j).1]⟩

end DifferentialGeometry.FourManifold
