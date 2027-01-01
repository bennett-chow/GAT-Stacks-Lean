/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Regularity
import RicciFlow.Analysis.ODE.EulerIntegral.Uniqueness
import RicciFlow.Analysis.ODE.EulerIntegral.Linear

/-! # The coupled row of a triangular Euler system -/

noncomputable section
open Set
open scoped ContDiff

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual integral solution of the coupled row, with the first row
already represented by its Euler average. -/
def coupled (l c : ℝ) (F G : ℝ → E) : ℝ → E :=
  primitive l (fun s => F s + c • average l G s)

/-- The coupled row has canonical value zero at the origin. -/
theorem coupled_zero (l c : ℝ) (F G : ℝ → E) : coupled l c F G 0 = 0 :=
  primitive_zero _ _

/-- Simultaneous scaling of both forcing rows scales the coupled integral. -/
theorem coupled_smul (l c r : ℝ) (F G : ℝ → E) (s : ℝ) :
    coupled l c (r • F) (r • G) s = r • coupled l c F G s := by
  have he : (fun t => (r • F) t + c • average l (r • G) t) =
      r • (fun t => F t + c • average l G t) := by
    funext t
    simp only [Pi.smul_apply, average_smul, smul_add]
    module
  rw [coupled, he, primitive_smul]
  rfl

/-- Additivity of the two forcing rows follows from the actual integral laws
on the controlled interval. -/
theorem coupled_add_Icc {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0) (hb : 0 ≤ b)
    (c : ℝ) {F G H K : ℝ → E} (hF : ContinuousOn F (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (hK : ContinuousOn K (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    coupled l c (F + H) (G + K) s = coupled l c F G s + coupled l c H K s := by
  have he : EqOn (fun t => (F + H) t + c • average l (G + K) t)
      ((fun t => F t + c • average l G t) + (fun t => H t + c • average l K t))
      (Icc a b) := by
    intro t ht
    dsimp only [Pi.add_apply]
    rw [average_add_Icc hl ha hb hG hK ht]
    simp only [smul_add]
    abel
  change primitive l _ s = primitive l _ s + primitive l _ s
  rw [primitive, average_congrOn_Icc ha hb he l hs]
  exact primitive_add_Icc hl ha hb
    (hF.add ((continuousOn_average_Icc hl ha hb hG).const_smul c))
    (hH.add ((continuousOn_average_Icc hl ha hb hK).const_smul c)) hs

/-- Continuity is retained on the original closed interval. -/
theorem continuousOn_coupled_Icc {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) (c : ℝ) {F G : ℝ → E}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b)) :
    ContinuousOn (coupled l c F G) (Icc a b) :=
  continuousOn_primitive_Icc hl ha hb
    (hF.add ((continuousOn_average_Icc hl ha hb hG).const_smul c))

/-- The true derivative of the coupled integral exists throughout the
interior, including zero when zero is interior. -/
theorem hasDerivAt_coupled_Icc [CompleteSpace E] {l a b : ℝ} (hl : 0 ≤ l)
    (ha : a ≤ 0) (hb : 0 ≤ b) (c : ℝ) {F G : ℝ → E}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (coupled l c F G)
      (F s + c • average l G s - l • average l (fun t => F t + c • average l G t) s) s :=
  hasDerivAt_primitive_Icc hl ha hb
    (hF.add ((continuousOn_average_Icc hl ha hb hG).const_smul c)) hs

/-- The nonzero coupling contributes a second weighted moment to the actual
derivative at zero. -/
theorem hasDerivAt_coupled_zero [CompleteSpace E] {l a b : ℝ} (hl : 0 ≤ l)
    (ha : a < 0) (hb : 0 < b) (c : ℝ) {F G : ℝ → E}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b)) :
    HasDerivAt (coupled l c F G)
      ((l + 1)⁻¹ • F 0 + (c * (l + 1)⁻¹ ^ 2) • G 0) 0 := by
  apply (hasDerivAt_coupled_Icc hl ha.le hb.le c hF hG ⟨ha, hb⟩).congr_deriv
  simp only [average_zero hl]
  calc
    _ = (1 - l * (l + 1)⁻¹) • (F 0 + c • ((l + 1)⁻¹ • G 0)) := by module
    _ = (l + 1)⁻¹ • (F 0 + c • ((l + 1)⁻¹ • G 0)) := by
      congr 1
      field_simp
      ring
    _ = _ := by module

/-- The actual coupled derivative solves the triangular equation on both
sides of zero and at zero. -/
theorem coupled_euler_equation_Icc [CompleteSpace E] {l a b : ℝ} (hl : 0 ≤ l)
    (ha : a ≤ 0) (hb : 0 ≤ b) (c : ℝ) {F G : ℝ → E}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    s • deriv (coupled l c F G) s + l • coupled l c F G s =
      s • F s + c • primitive l G s := by
  rw [(hasDerivAt_coupled_Icc hl ha hb c hF hG hs).deriv]
  simp only [coupled, primitive, smul_sub, smul_add]
  module

/-- Finite regularity improves by one on the same open interval. The nested
average requires no extra derivative of the second forcing. -/
theorem contDiffOn_coupled_succ_Ioo [CompleteSpace E] (n : ℕ) {l a b : ℝ}
    (hl : 0 ≤ l) (ha : a < 0) (hb : 0 < b) (c : ℝ) {F G : ℝ → E}
    (hF : ContDiffOn ℝ n F (Ioo a b)) (hG : ContDiffOn ℝ n G (Ioo a b)) :
    ContDiffOn ℝ (n + 1) (coupled l c F G) (Ioo a b) :=
  contDiffOn_primitive_succ_Ioo n hl ha hb
    (hF.add ((contDiffOn_average_Ioo n hl ha hb hG).const_smul c))

/-- Smooth forcing gives a smooth coupled solution on the unchanged interval. -/
theorem contDiffOn_coupled_Ioo {l a b : ℝ}
    (hl : 0 ≤ l) (ha : a < 0) (hb : 0 < b) (c : ℝ) {F G : ℝ → E}
    (hF : ContDiffOn ℝ ∞ F (Ioo a b)) (hG : ContDiffOn ℝ ∞ G (Ioo a b)) :
    ContDiffOn ℝ ∞ (coupled l c F G) (Ioo a b) :=
  contDiffOn_primitive_Ioo hl ha hb
    (hF.add ((contDiffOn_average_Ioo ⊤ hl ha hb hG).const_smul c))

/-- Exact row bound for an arbitrary coupling constant. In particular this
does not claim a unit row constant for every Jordan block. -/
theorem norm_coupled_le_Icc {l a b M N : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) (c : ℝ) {F G : ℝ → E}
    (hF : ∀ t ∈ Icc a b, ‖F t‖ ≤ M) (hG : ∀ t ∈ Icc a b, ‖G t‖ ≤ N)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖coupled l c F G s‖ ≤ |s| * ((M + |c| * (N / (l + 1))) / (l + 1)) := by
  apply norm_primitive_le_Icc hl ha hb _ hs
  intro t ht
  calc
    ‖F t + c • average l G t‖ ≤ ‖F t‖ + ‖c • average l G t‖ := norm_add_le _ _
    _ ≤ M + |c| * (N / (l + 1)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (hF t ht)
        (mul_le_mul_of_nonneg_left (norm_average_le_Icc hl ha hb hG ht) (abs_nonneg c))

/-- Identify the first row before extending its divided value in the coupled
forcing. The conclusion excludes the uncontrolled right endpoint. -/
theorem eqOn_primitive_coupled [CompleteSpace E] {l d : ℝ} (hl : 0 ≤ l)
    (hd : 0 < d) (c : ℝ) {P Q F G : ℝ → E}
    (hF : ContinuousOn F (Icc 0 d)) (hG : ContinuousOn G (Icc 0 d))
    (hP : ContinuousWithinAt P (Ico 0 d) 0) (hQ : ContinuousWithinAt Q (Ico 0 d) 0)
    (hP0 : P 0 = 0) (hQ0 : Q 0 = 0)
    (hPd : ∀ s ∈ Ioo 0 d,
      HasDerivAt P ((-l / s) • P s + (F s + (c / s) • Q s)) s)
    (hQd : ∀ s ∈ Ioo 0 d, HasDerivAt Q ((-l / s) • Q s + G s) s) :
    EqOn Q (primitive l G) (Ico 0 d) ∧ EqOn P (coupled l c F G) (Ico 0 d) := by
  have hq := eq_primitive_of_hasDerivAt hl hd hG hQ hQ0 hQd
  refine ⟨hq, eq_primitive_of_hasDerivAt hl hd
    (hF.add ((continuousOn_average_Icc hl le_rfl hd.le hG).const_smul c)) hP hP0 ?_⟩
  intro s hs
  have h := hPd s hs
  rw [hq ⟨hs.1.le, hs.2⟩, primitive, smul_smul] at h
  have he : (c / s) * s = c := by field_simp [ne_of_gt hs.1]
  simpa only [he] using h

end EulerIntegral
