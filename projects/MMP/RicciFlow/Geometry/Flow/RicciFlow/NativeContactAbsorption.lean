/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoerciveTrace

/-! # Quantitative absorption at interior contact -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Weight of the fixed trace, chosen before maximizing. -/
def nativeTraceWeight (K : ℝ) : ℝ := K * (2 * K ^ 3 + 2 * K ^ 2 + 6 * K + 1)

/-- Upper bound for the entire maximum, including the fixed trace. -/
def nativeTraceCeiling (K : ℝ) : ℝ :=
  K ^ 2 * (K ^ 3 + nativeTraceWeight K * K) + nativeTraceWeight K * K

section Contact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- Lower order data only. All vectors used for the three fields
are normalized at the contact point in the actual metric. -/
def nativeContactBounds (b e : Frame) (z : E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (L ρ : E → ℝ) (K : ℝ) : Prop :=
  let F := nativeKahlerForcing L
  |ρ z| ≤ K ∧ |nativeMetricTrace e z ρ| ≤ K ∧
  (∑ i, (fderiv ℝ ρ z (e i)) ^ 2) ≤ K ∧
  (∑ i, G z (b i) (b i)) ≤ K ∧ (∑ i, F (b i) (b i) z) ≤ K ∧
  ∀ a d v : E, G z a a = 1 → G z d d = 1 → G z v v = 1 →
    (∑ i, (b.repr v i) ^ 2) ≤ K ∧
    |F a a z + F d d z + F v v z| ≤ K ∧
    |fderiv ℝ (F a d) z v + fderiv ℝ (F (Complex.I • a) d) z (Complex.I • v)| ≤ K

/-- All interior maxima of the comparison made with the constructed
fields are bounded using the indicated data at the point. -/
def nativeContactControl (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (b : Frame) (L : E → ℝ) : Prop :=
  ∀ z ∈ U, ∀ e : Frame, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
    ∀ (ρ : E → ℝ) (K : ℝ), ContDiffAt ℝ ∞ ρ z → 1 ≤ K →
      nativeContactBounds b e z G L ρ K →
      let P := nativeParallelField G z
      let N := fun (a p : E) => G p (P a p) (P a p)
      let T := fun p => ∑ i, G p (b i) (b i)
      let A := nativeTraceWeight K
      ∀ a d v : E, G z a a = 1 → G z d d = 1 → G z v v = 1 →
        let D := N a * N d * N v
        let S := nativeConnectionComponent G (P a) (P d) (P v)
        ∀ m : ℝ, m = (ρ z * S z) ^ 2 + A * T z →
          IsLocalMax (fun p => (ρ p * S p) ^ 2 + (A * T p - m) * D p) z →
          m ≤ nativeTraceCeiling K

end Contact

/-- Scalar form. P denotes the signed trace of the fixed trace
function. H is the fixed trace of the forcing. -/
def nativeContactAbsorptionContract : Prop :=
  ∀ K r s t V H P B C J N : ℝ, 1 ≤ K →
    |r| ≤ K → t ≤ K → V ≤ K → H ≤ K → |B| ≤ K → |C| ≤ K → J ≤ K → |N| ≤ K →
    0 ≤ H - P → 2 * s ^ 2 ≤ V * (H - P) →
    let A := nativeTraceWeight K
    0 ≤ r ^ 2 * s * B + 2 * r * s ^ 2 * C + 6 * s ^ 2 * J + A * P - (r * s) ^ 2 * N →
    (r * s) ^ 2 + A * t ≤ nativeTraceCeiling K

private theorem contact_remainder (K r s B C J N : ℝ) (hK : 0 ≤ K)
    (hr : |r| ≤ K) (hb : |B| ≤ K) (hc : |C| ≤ K) (hj : J ≤ K) (hn : |N| ≤ K) :
    r ^ 2 * s * B + 2 * r * s ^ 2 * C + 6 * s ^ 2 * J - (r * s) ^ 2 * N ≤
      K ^ 3 + (2 * K ^ 3 + 2 * K ^ 2 + 6 * K) * s ^ 2 := by
  have h₀ : |s| ≤ s ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (s + 1), sq_nonneg (s - 1), sq_nonneg s]
  have h₁ : r ^ 2 * s * B ≤ K ^ 2 * (s ^ 2 + 1) * K := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    gcongr
  have h₂ : 2 * r * s ^ 2 * C ≤ 2 * K * s ^ 2 * K := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s),
      abs_of_pos (by norm_num : 0 < (2:ℝ))]
    gcongr
  have h₃ : 6 * s ^ 2 * J ≤ 6 * s ^ 2 * K := by gcongr
  have h₄ : -((r * s) ^ 2 * N) ≤ K ^ 2 * s ^ 2 * K := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, mul_pow, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg s)]
    gcongr
  linarith only [h₁, h₂, h₃, h₄]

/-- Choose the trace weight to leave a full unit of the component
square after all four error terms have been absorbed. -/
theorem native_contact_absorption : nativeContactAbsorptionContract := by
  intro K r s t V H P B C J N hK hr ht hv hh hb hc hj hn hp hq A hi
  have hk : 0 ≤ K := le_trans zero_le_one hK
  have h₁ : s ^ 2 ≤ K * (K - P) := by
    have hv' := mul_le_mul_of_nonneg_right hv hp
    have hh' := mul_le_mul_of_nonneg_left (sub_le_sub_right hh P) hk
    linarith only [hq, hv', hh', sq_nonneg s]
  let W := 2 * K ^ 3 + 2 * K ^ 2 + 6 * K + 1
  have hw : 0 ≤ W := by unfold W; positivity
  have ha : 0 ≤ A := mul_nonneg hk hw
  have he := contact_remainder K r s B C J N hk hr hb hc hj hn
  have h₂ : s ^ 2 ≤ K ^ 3 + A * K := by
    have hx := mul_le_mul_of_nonneg_left h₁ hw
    change 0 ≤ _ + K * W * P - _ at hi
    change s ^ 2 ≤ K ^ 3 + K * W * K
    unfold W at hx hi ⊢
    linarith only [hi, hx, he]
  have h₃ : r ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    gcongr
  rw [mul_pow]
  exact add_le_add (mul_le_mul h₃ h₂ (sq_nonneg s) (sq_nonneg K))
    (mul_le_mul_of_nonneg_left ht ha)

end DifferentialGeometry.PDE.RicciFlow
end
