import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.BorelLift
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic

/-! Finiteness of a free deck action from matching upper and lower polynomial volume growth. -/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Topology

namespace DifferentialGeometry.CheegerNaber2015

/-- If arbitrary large balls have image volume at least vRⁿ, while balls in
the cover have volume at most CRⁿ, only finitely many distinct free deck
isometries can act. A measurable choice in each ball makes the translates
disjoint even when the ball crosses many sheets of the covering. -/
theorem finite_of_deck_isometries_of_volume_growth
    {X Y Γ : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) [μ.OuterRegular] (ν : Measure Y) {π : X → Y} (hπ : IsLocalHomeomorph π)
    (harea : ∀ U : Set X, IsOpen U → ν (π '' U) ≤ μ U)
    (T : Γ → X ≃ᵢ X) (hdeck : ∀ a x, π (T a x) = π x)
    (hfree : ∀ x, Function.Injective (fun a => T a x)) (x : X)
    (n : ℕ) {v C : ℝ} (hv : 0 < v) (hC : 0 ≤ C)
    (hlower : ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ n) ≤ ν (π '' ball x R))
    (hupper : ∀ R : ℝ, 0 < R → μ (ball x R) ≤ ENNReal.ofReal (C * R ^ n)) :
    Finite Γ := by
  classical
  have harea' (S : Set X) : ν (π '' S) ≤ μ S := by
    rw [S.measure_eq_iInf_isOpen μ]
    exact le_iInf fun U => le_iInf fun hSU => le_iInf fun hU =>
      (measure_mono (image_mono hSU)).trans (harea U hU)
  by_contra hfin
  let : Infinite Γ := not_finite_iff_infinite.mp hfin
  obtain ⟨m, hm⟩ := exists_nat_gt (2 ^ n * C / v)
  let a : Fin m ↪ Γ := Fin.valEmbedding.trans (Infinite.natEmbedding Γ)
  let D := fun i : Fin m => dist (T (a i) x) x
  let R := 1 + ∑ i, D i
  have hD i : 0 ≤ D i := dist_nonneg
  have hsum : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
  have hR : 0 < R := by dsimp only [R]; linarith only [hsum]
  obtain ⟨S, hSm, hSB, hSi, hSπ⟩ := hπ.exists_measurable_injective_lift
    (show IsOpen (ball x R) from isOpen_ball)
  let W (i : Fin m) := T (a i) '' S
  have hWm i : MeasurableSet (W i) :=
    (T (a i)).toHomeomorph.measurableEmbedding.measurableSet_image' hSm
  have hWπ i : π '' W i = π '' ball x R := by
    rw [← hSπ]
    change π '' (T (a i) '' S) = π '' S
    rw [image_image]
    exact congrArg (· '' S) (funext fun z => hdeck (a i) z)
  have hvol (i : Fin m) : ENNReal.ofReal (v * R ^ n) ≤ μ (W i) :=
    (hlower R hR).trans ((hWπ i) ▸ harea' (W i))
  have hdis : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨z, hz, hzi⟩ ⟨w, hw, hwj⟩
    have hzπ : π z = π w := (hdeck (a i) z).symm.trans
      ((congrArg π (hzi.trans hwj.symm)).trans (hdeck (a j) w))
    have hzw := hSi hz hw hzπ
    subst w
    exact hij (a.injective (hfree z (hzi.trans hwj.symm)))
  have hWsub (i : Fin m) : W i ⊆ ball x (2 * R) := by
    rintro y ⟨z, hz, rfl⟩
    have hi : D i ≤ ∑ j, D j := Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
    have hd := dist_triangle (T (a i) z) (T (a i) x) x
    rw [(T (a i)).dist_eq] at hd
    have hzR := mem_ball.mp (hSB hz)
    change dist (T (a i) z) x < 2 * R
    change dist (T (a i) z) x ≤ dist z x + D i at hd
    dsimp only [R] at hzR ⊢
    linarith only [hd, hzR, hi]
  have hcard : (m : ℝ≥0∞) * ENNReal.ofReal (v * R ^ n) ≤ ENNReal.ofReal (C * (2 * R) ^ n) := by
    calc
      _ = ∑ _ : Fin m, ENNReal.ofReal (v * R ^ n) := by simp
      _ ≤ ∑ i, μ (W i) := Finset.sum_le_sum fun i _ => hvol i
      _ = μ (⋃ i, W i) := by rw [measure_iUnion hdis hWm, tsum_fintype]
      _ ≤ _ := (measure_mono (iUnion_subset hWsub)).trans (hupper _ (by positivity))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcard
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), mul_pow, ← mul_assoc, ← mul_assoc] at hreal
  have hm' := (div_lt_iff₀ hv).mp hm
  nlinarith only [hm', (mul_le_mul_iff_left₀ (pow_pos hR n)).mp hreal]

end DifferentialGeometry.CheegerNaber2015
