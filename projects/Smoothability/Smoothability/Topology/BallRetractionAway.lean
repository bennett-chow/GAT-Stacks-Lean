/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ChartBallRetraction
public import Smoothability.Topology.SubspaceChart
public import Smoothability.Topology.ComplementUnion

/-! # Coordinate-ball deletion in the presence of disjoint obstacles -/

public section

noncomputable section

open Set Metric ContinuousMap

namespace Smoothability

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

/-- A coordinate ball can be replaced by its center while any disjoint deleted region
is kept deleted. The obstacle only needs a closed envelope disjoint from the closed ball. -/
theorem exists_chartBall_complement_homotopyEquiv_away
    (φ : OpenPartialHomeomorph X E) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : E) r ⊆ φ.target) {K F : Set X}
    (hKF : K ⊆ F) (hF : IsClosed F)
    (hdisj : Disjoint (φ.symm '' closedBall (0 : E) r) F) :
    ∃ e : ↥((K ∪ φ.symm '' ball (0 : E) r)ᶜ) ≃ₕ ↥((K ∪ {φ.symm 0})ᶜ),
      ∀ x, (e x : X) = x := by
  have havoid (y : E) (hy : y ∈ closedBall (0 : E) r) : φ.symm y ∉ F :=
    fun h => (disjoint_left.mp hdisj) ⟨y, hy, rfl⟩ h
  let φ' := φ.restrOpen Fᶜ hF.isOpen_compl
  have hsource : φ'.source ⊆ Kᶜ := fun x hx h => hx.2 (hKF h)
  let p : ↥(Kᶜ) := ⟨φ.symm 0, fun h => havoid 0 (mem_closedBall_self hr.le) (hKF h)⟩
  let ψ := chartOnSubspace φ' hsource p
  have hψball : closedBall (0 : E) r ⊆ ψ.target := by
    intro y hy
    exact ⟨hball hy, havoid y hy⟩
  have hψ (y : E) (hy : y ∈ closedBall (0 : E) r) : (ψ.symm y : X) = φ.symm y :=
    chartOnSubspace_symm_apply φ' hsource p (hψball hy)
  have hB : (Subtype.val : ↥(Kᶜ) → X) ⁻¹' (φ.symm '' ball (0 : E) r) =
      ψ.symm '' ball (0 : E) r := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, Subtype.ext ?_⟩
      exact (hψ y (ball_subset_closedBall hy)).trans he
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (hψ y (ball_subset_closedBall hy)).symm⟩
  have hP : (Subtype.val : ↥(Kᶜ) → X) ⁻¹' {φ.symm 0} = {ψ.symm 0} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact Subtype.ext (h.trans (hψ 0 (mem_closedBall_self hr.le)).symm)
    · intro h
      exact (congrArg Subtype.val h).trans (hψ 0 (mem_closedBall_self hr.le))
  let eB := (complementUnionHomeomorph K (φ.symm '' ball (0 : E) r)).trans
    (Homeomorph.setCongr (congrArg compl hB))
  let eP := (complementUnionHomeomorph K {φ.symm 0}).trans
    (Homeomorph.setCongr (congrArg compl hP))
  exact ⟨(eB.toHomotopyEquiv.trans (chartBallComplementHomotopyEquiv ψ hr hψball)).trans
    eP.symm.toHomotopyEquiv, fun _ => rfl⟩

end Smoothability
