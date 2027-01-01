/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import HeightSlot

/-! # Bounding a weighted mixed power directly by a fixed background -/

noncomputable section

open Set Filter ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)

open private cast_assoc comm_two from RicciFlow.Analysis.Complex.AffineBackgroundMass
open NativeMixedPositivity

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] in
private theorem next_factor {k p N : ℕ} (h : 2 * p + 2 * (k + 1) = N)
    (T : Form E G (2 * p)) (S : Form E G 2) :
    castForm h (wedge T (formWedgePow S (k+1))) =
      castForm (by omega) (wedge S (wedge T (formWedgePow S k))) := by
  rw [formWedgePow, castForm_wedge_right, castForm_castForm, ← cast_assoc (by omega)]
  have he : wedge T S = castForm (by omega) (wedge S T) := by
    rw [comm_two S T, castForm_castForm, castForm_rfl]
  rw [he, castForm_wedge_left, castForm_castForm, cast_assoc]

omit [T2Space G] [CompactSpace G] in
private theorem tail_positive {p k : ℕ} (T : Form E G (2 * p))
    (S : Form E G 2) (hs : IsClosedReal11 S)
    (sp : ∀ x v, v ≠ 0 → 0 < S x ![v, J x v]) (ht : IsStronglyPositive T) :
    IsStronglyPositive (castForm (by omega : 2*p + 2*k = 2*(p+k))
      (wedge T (formWedgePow S k))) := by
  induction k with
  | zero => simpa only [formWedgePow, castForm_rfl, wedge_oneForm, Nat.add_zero] using ht
  | succ k ih =>
    rw [next_factor]
    have res := isStronglyPositive_wedge S hs.2 sp _ ih
    rw [castForm_wedge_right, castForm_castForm] at res
    exact res

/-- Replace the solution factors one by one, with the same two numerical
bounds on the background and on the height Hessian throughout. -/
theorem height_power {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (H S : Form E G 2) : HeightPower b H S := by
  intro hb hh hs hp sp u ψ B K M hB hK hM hu hw ha hd
  have pos : IsSemipositive11 H := by
    refine ⟨hh.2, fun x v => ?_⟩
    by_cases h : v = 0
    · subst v
      exact le_of_eq ((H x).map_coord_zero 0 rfl).symm
    exact (hp x v h).le
  let C := B + 2 * M * K
  have hc : 0 ≤ C := by unfold C; positivity
  have iter (k p : ℕ) (h : 2*p + 2*k = (d+1)*2) (T : Form E G (2*p))
      (ht : exteriorDerivative T = 0) (jt : jPullback jPullbackSmooth T = T)
      (pt : IsStronglyPositive T) :
      topIntegral b (ψ • castForm h (wedge T (formWedgePow S k))) ≤ C ^ k *
        topIntegral b (ψ • castForm h (wedge T (formWedgePow H k))) := by
    induction k generalizing p with
    | zero => simp only [formWedgePow, pow_zero, one_mul]; exact le_rfl
    | succ k ih =>
      have head := height_slot (by omega : 2 + 2*(p+k) = (d+1)*2)
        b H S hb pos u ψ B K M hB hK hM hu hw ha hd
        (castForm (by omega) (wedge T (formWedgePow S k)))
        (by rw [exteriorDerivative_castForm,
          exteriorDerivative_wedge_eq_zero ht (exteriorDerivative_formWedgePow hs.1 _),
          castForm_zero])
        (by rw [jPullback_castForm, jPullback_wedge, jt,
          jPullback_formWedgePow jPullbackSmooth hs.2])
        (tail_positive T S hs sp pt)
      simp only [castForm_wedge_right, castForm_castForm] at head
      have tail := ih (p+1) (by omega) (castForm (by omega) (wedge H T))
        (by rw [exteriorDerivative_castForm, exteriorDerivative_wedge_eq_zero hh.1 ht,
          castForm_zero])
        (by rw [jPullback_castForm, jPullback_wedge,
          jPullback_eq_self_of_isClosedReal11 jPullbackSmooth hh, jt])
        (isStronglyPositive_wedge H hh.2 hp T pt)
      simp only [castForm_wedge_left, castForm_castForm, cast_assoc] at tail
      rw [next_factor, next_factor, pow_succ', mul_assoc]
      exact head.trans (mul_le_mul_of_nonneg_left tail hc)
  have base := iter d 1 (by omega) (formWedgePow H 1)
    (exteriorDerivative_formWedgePow hh.1 _)
    (jPullback_formWedgePow jPullbackSmooth hh.2 _)
    (PositiveCone.isStronglyPositive_formWedgePow_of_isClosedReal11 hh hp _)
  have ident : formWedgePow H 1 = H := by
    simp only [formWedgePow, castForm_rfl, wedge_oneForm]
  rw [ident] at base
  exact base

end MMPCheck.Projective
end
