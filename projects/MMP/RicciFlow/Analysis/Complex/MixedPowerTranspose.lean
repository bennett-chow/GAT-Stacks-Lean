/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.ClosedMixedDdcTransfer

/-!
# Native mixed-power difference and compact-test transpose

The geometric sum uses the original smooth forms. Its factor laws and the
power difference are proved before applying native compact-test ddC transfer.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff
namespace ComplexManifold.MixedPowerTranspose
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold

/-- The actual geometric sum S^l wedge W^(k-l), defined without dependent
finite-sum casts by its unit and successor equations. -/
def mixedPowerSum (S W : Form E M 2) : (k : ℕ) → Form E M (2 * k)
  | 0 => castForm (by omega) (oneForm E M)
  | k + 1 => formWedgePow W (k + 1) +
      castForm (by omega) (wedge S (mixedPowerSum S W k))

/-- Closedness and J-invariance are derived for the actual mixed sum. -/
theorem mixedPowerSum_closed_invariant (S W : Form E M 2)
    (hS : IsClosedReal11 S) (hW : IsClosedReal11 W) (k : ℕ) :
    And (exteriorDerivative (mixedPowerSum S W k) = 0)
      (jPullback jPullbackSmooth (mixedPowerSum S W k) = mixedPowerSum S W k) := by
  induction k with
  | zero =>
    constructor
    · simp only [mixedPowerSum, exteriorDerivative_castForm,
        exteriorDerivative_oneForm, castForm_zero]
    · simp only [mixedPowerSum, jPullback_zero_degree]
  | succ k ih =>
    constructor
    · rw [mixedPowerSum, exteriorDerivative_add, exteriorDerivative_formWedgePow hW.1,
        exteriorDerivative_castForm, exteriorDerivative_wedge_eq_zero hS.1 ih.1,
        castForm_zero, add_zero]
    · rw [mixedPowerSum, jPullback_add, jPullback_formWedgePow jPullbackSmooth hW.2,
        jPullback_castForm, jPullback_wedge,
        jPullback_eq_self_of_isClosedReal11 jPullbackSmooth hS, ih.2]

private def twoMul (S : Form E M 2) {k : ℕ} :
    Form E M (2 * k) →ₗ[ℝ] Form E M (2 * (k + 1)) where
  toFun T := castForm (by omega) (wedge S T)
  map_add' A B := by rw [wedge_add, castForm_add]
  map_smul' c A := by
    change castForm _ (wedge S (c • A)) = c • castForm _ (wedge S A)
    rw [wedge_smul, castForm_smul]

private theorem twoMul_sub_left (S W : Form E M 2) {k : ℕ} (T : Form E M (2 * k)) :
    twoMul (S - W) T = twoMul S T - twoMul W T := by
  change castForm _ (wedge (S - W) T) =
    castForm _ (wedge S T) - castForm _ (wedge W T)
  rw [sub_eq_add_neg]
  change castForm _ (wedge (S + (-1 : ℝ) • W) T) = _
  rw [add_wedge, castForm_add, smul_wedge, castForm_smul, neg_one_smul]
  rfl

private theorem cast_assoc {a b c N : ℕ} (h : a + b + c = N)
    (A : Form E M a) (B : Form E M b) (T : Form E M c) :
    castForm h (wedge (wedge A B) T) =
      castForm (by omega) (wedge A (wedge B T)) := by
  have he := wedge_assoc A B T
  change castForm (by omega : a + (b + c) = a + b + c)
    (wedge A (wedge B T)) = wedge (wedge A B) T at he
  rw [← he, castForm_castForm]

private theorem even_comm {p q : ℕ} (A : Form E M (2 * p)) (B : Form E M q) :
    wedge A B = castForm (by omega) (wedge B A) := by
  have he := wedge_comm A B
  have hs : (-1 : ℝ) ^ (2 * p * q) = 1 := by
    rw [Nat.mul_assoc, pow_mul]
    norm_num
  rw [hs, one_smul] at he
  exact he

private theorem twoMul_comm (S W : Form E M 2) {k : ℕ} (T : Form E M (2 * k)) :
    twoMul S (twoMul W T) = twoMul W (twoMul S T) := by
  change castForm _ (wedge S (castForm _ (wedge W T))) =
    castForm _ (wedge W (castForm _ (wedge S T)))
  rw [castForm_wedge_right, castForm_castForm, castForm_wedge_right,
    castForm_castForm, ← cast_assoc (by omega) S W T,
    even_comm (p := 1) S W, castForm_wedge_left, castForm_castForm, cast_assoc]

/-- Exact native geometric-series factorization of the wedge-power difference. -/
theorem formWedgePow_sub (S W : Form E M 2) (k : ℕ) :
    formWedgePow S (k + 1) - formWedgePow W (k + 1) =
      castForm (by omega) (wedge (S - W) (mixedPowerSum S W k)) := by
  induction k with
  | zero =>
    simp only [formWedgePow, mixedPowerSum, wedge_oneForm, castForm_rfl]
  | succ k ih =>
    change twoMul S (formWedgePow S (k + 1)) - twoMul W (formWedgePow W (k + 1)) =
      twoMul (S - W) (formWedgePow W (k + 1) + twoMul S (mixedPowerSum S W k))
    rw [map_add, twoMul_comm (S - W) S]
    change _ = twoMul (S - W) (formWedgePow W (k + 1)) +
      twoMul S (castForm _ (wedge (S - W) (mixedPowerSum S W k)))
    rw [← ih, map_sub, twoMul_sub_left]
    abel

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M]

/-- The original compact-test power-difference formula for a scalar potential
perturbation. No extension across a singular complement is assumed. -/
theorem topIntegral_pow_sub {n m k : ℕ} (hdeg : 2 * (k + 1) + m = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (S W B : Form E M 2) (hS : IsClosedReal11 S) (hW : IsClosedReal11 W)
    (ε : ℝ) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hSW : S - W = ε • B + manifoldDdc J u u.contMDiff)
    (η : Form E M m) (hη : IsTestForm η) :
    topIntegral b (castForm hdeg
      (wedge (formWedgePow S (k + 1) - formWedgePow W (k + 1)) η)) =
    ε * topIntegral b (castForm (by omega)
      (wedge B (wedge η (mixedPowerSum S W k)))) +
    topIntegral b (u • castForm (by omega)
      (wedge (formDdc jPullbackSmooth η) (mixedPowerSum S W k))) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨K, hK, hηK⟩ := hη
  have hP := mixedPowerSum_closed_invariant S W hS hW k
  have ht := vanishesOff_wedge_left hηK (mixedPowerSum S W k)
  rw [formWedgePow_sub, castForm_wedge_left, castForm_castForm, cast_assoc,
    even_comm (mixedPowerSum S W k) η, castForm_wedge_right, castForm_castForm,
    hSW, add_wedge, castForm_add]
  rw [topIntegral_add b _ _ hK hK
    (vanishesOff_castForm _ (PositivityStokes.vanishesOff_wedge_right _ ht))
    (vanishesOff_castForm _ (PositivityStokes.vanishesOff_wedge_right _ ht)),
    smul_wedge, castForm_smul, topIntegral_smul,
    ClosedMixedDdcTransfer.topIntegral_ddc_wedge_test (by omega) b u η
      ⟨K, hK, hηK⟩ _ hP.1 hP.2]

end ComplexManifold.MixedPowerTranspose
