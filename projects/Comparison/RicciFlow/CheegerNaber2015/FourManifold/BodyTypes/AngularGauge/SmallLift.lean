import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.Derivative
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Deck

/-! Lift an orbitwise close map in its unique small branch, smoothly and deck equivariantly. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- A smooth lift can be changed to the unique small lift throughout a regular annulus.
Deck-equivariance of this lift follows from the deck-invariance of the quotient map. -/
theorem exists_equivariant_small_shell_lift (Q : RoundSphereQuotient V 3) {a b η : ℝ}
    (hs : 4 * η * Nat.card Q.Γ ≤ a)
    {L : V → V} (hL : ContDiffOn ℝ ∞ L (openCartesianAnnulus a b))
    (hn : ∀ x ∈ openCartesianAnnulus a b, L x ≠ 0)
    (hclose : ∀ x ∈ openCartesianAnnulus a b, ∃ γ : Q.ρ.range, dist (γ.val (L x)) x < η)
    (hπ : ∀ (γ : Q.ρ.range) x, x ∈ openCartesianAnnulus a b →
      roundShellCover Q (L (γ.val x)) = roundShellCover Q (L x)) :
    ∃ F : V → V, ContDiffOn ℝ ∞ F (openCartesianAnnulus a b) ∧
      (∀ x ∈ openCartesianAnnulus a b, F x ≠ 0 ∧ roundShellCover Q (F x) =
        roundShellCover Q (L x) ∧ dist (F x) x < η) ∧
      ∀ (γ : Q.ρ.range) x, x ∈ openCartesianAnnulus a b → F (γ.val x) = γ.val (F x) := by
  classical
  let := deckFintype Q
  let U := openCartesianAnnulus a b
  have hγ (γ : Q.ρ.range) {x : V} (hx : x ∈ U) : γ.val x ∈ U := by
    change ‖γ.val x‖ ∈ Ioo a b
    rw [LinearIsometryEquiv.norm_map]
    exact hx
  have proj (γ : Q.ρ.range) {y : V} (hy : y ≠ 0) :
      roundShellCover Q (γ.val y) = roundShellCover Q y := by
    obtain ⟨g,h⟩ := γ.property
    rw [← h]
    exact roundShellCover_deck Q g hy
  have uniq {x y z : V} (hx : x ∈ U) (hy : y ≠ 0) (hz : z ≠ 0)
      (h₁ : dist y x < η) (h₂ : dist z x < η) (he : roundShellCover Q y = roundShellCover Q z) :
      y = z := by
    have hc : Nat.card Q.Γ = Fintype.card Q.ρ.range :=
      (round_action_card_range Q).trans Nat.card_eq_fintype_card
    have hs' : 4 * η * Fintype.card Q.ρ.range ≤ ‖x‖ := by rw [← hc]; exact hs.trans hx.1.le
    apply dist_eq_zero.mp
    rw [← dist_orbitProjection_eq_on_closedBall _ (deckRange_free Q) hs' h₁.le h₂.le,
      (roundShellCover_eq_iff_orbitProjection_eq Q hy hz).mp he,dist_self]
  choose γ hγsmall using hclose
  let F (x : V) := if hx : x ∈ U then (γ x hx).val (L x) else x
  have hF {x} (hx : x ∈ U) : F x = (γ x hx).val (L x) := dite_eq_left hx
  have props (x) (hx : x ∈ U) :
      F x ≠ 0 ∧ roundShellCover Q (F x) = roundShellCover Q (L x) ∧ dist (F x) x < η := by
    rw [hF hx]
    exact ⟨by simpa using hn x hx,proj _ (hn x hx),hγsmall x hx⟩
  refine ⟨F,?_,props,?_⟩
  · intro x hx
    let A := (γ x hx).val
    have hsm := A.toContinuousLinearEquiv.contDiff.comp_contDiffWithinAt (hL x hx)
    have hcont := hsm.continuousWithinAt.continuousAt (U.isOpen.mem_nhds hx)
    have hnbr := (hcont.dist continuousAt_id).eventually_lt continuousAt_const (hγsmall x hx)
    apply ((hsm.contDiffAt (U.isOpen.mem_nhds hx)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [U.isOpen.mem_nhds hx,hnbr] with y hy hnear
    exact uniq hy (props y hy).1 (by simpa using hn y hy) (props y hy).2.2 hnear
      ((props y hy).2.1.trans (proj _ (hn y hy)).symm)
  · intro A x hx
    have hy := hγ A hx
    exact uniq hy (props _ hy).1 (by simpa using (props x hx).1) (props _ hy).2.2
      (by rw [A.val.dist_map]; exact (props x hx).2.2)
      (((props _ hy).2.1.trans (hπ A x hx)).trans (((props x hx).2.1).symm.trans
        (proj A (props x hx).1).symm))

end DifferentialGeometry.FourManifold
