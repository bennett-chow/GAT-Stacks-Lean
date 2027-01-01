/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Jordan
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The triangular Green operator with exponents zero and three halves

The three rows use the standard nested product and its maximum norm. These
constants are the linear regular-singular block in the Bryant construction.
-/

noncomputable section
open Set EulerIntegral
open scoped ContDiff

namespace TriangularEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical three-row Green formula. The coupling is positive. -/
def green (F : ℝ → E × E × E) (s : ℝ) : E × E × E :=
  (primitive 0 (fun t => (F t).1) s,
   primitive (3 / 2) (fun t => (F t).2.1) s,
   coupled (3 / 2) (1 / 2) (fun t => (F t).2.2) (fun t => (F t).2.1) s)

/-- The actual constant linear part of the regular-singular system. -/
def linearPart : (E × E × E) →L[ℝ] (E × E × E) where
  toFun v := (0, -(3 / 2 : ℝ) • v.2.1, (1 / 2 : ℝ) • v.2.1 - (3 / 2 : ℝ) • v.2.2)
  map_add' v w := by ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  map_smul' c v := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, smul_sub,
      smul_smul, RingHom.id_apply]
    all_goals module
  cont := by fun_prop

/-- Every row vanishes at the singular origin. -/
theorem green_zero (F : ℝ → E × E × E) : green F 0 = 0 := by
  simp [green, primitive_zero, coupled_zero]

/-- The Green formula depends only on the original interval, including the
nested average in its coupled row. -/
theorem green_congrOn_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F G : ℝ → E × E × E} (hFG : EqOn F G (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    green F s = green G s := by
  have he (l : ℝ) (p : E × E × E → E) {t : ℝ} (ht : t ∈ Icc a b) :
      average l (fun u => p (F u)) t = average l (fun u => p (G u)) t :=
    average_congrOn_Icc ha hb (fun u hu => congrArg p (hFG hu)) l ht
  apply Prod.ext
  · exact congrArg (fun v => s • v) (he 0 Prod.fst hs)
  · apply Prod.ext
    · exact congrArg (fun v => s • v) (he (3 / 2) (fun v => v.2.1) hs)
    · change s • average (3 / 2) _ s = s • average (3 / 2) _ s
      apply congrArg (fun v => s • v)
      apply average_congrOn_Icc ha hb _ (3 / 2) hs
      intro t ht
      dsimp only
      rw [he (3 / 2) (fun v => v.2.1) ht, hFG ht]

/-- Local forcing gives continuity on the same closed interval. -/
theorem continuousOn_green_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ContinuousOn F (Icc a b)) :
    ContinuousOn (green F) (Icc a b) :=
  (continuousOn_primitive_Icc (by norm_num : (0 : ℝ) ≤ 0) ha hb hF.fst).prodMk
    ((continuousOn_primitive_Icc (by norm_num : (0 : ℝ) ≤ 3 / 2) ha hb hF.snd.fst).prodMk
      (continuousOn_coupled_Icc (by norm_num) ha hb (1 / 2) hF.snd.snd hF.snd.fst))

/-- Genuine derivatives of all three integral rows, including the singular
point when it lies in the interior. -/
theorem hasDerivAt_green_Icc [CompleteSpace E] {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ContinuousOn F (Icc a b)) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (green F)
      ((F s).1,
       (F s).2.1 - (3 / 2 : ℝ) • average (3 / 2) (fun t => (F t).2.1) s,
       (F s).2.2 + (1 / 2 : ℝ) • average (3 / 2) (fun t => (F t).2.1) s -
         (3 / 2 : ℝ) • average (3 / 2)
           (fun t => (F t).2.2 + (1 / 2 : ℝ) • average (3 / 2) (fun u => (F u).2.1) t) s) s := by
  have hw := hasDerivAt_primitive_Icc (by norm_num : (0 : ℝ) ≤ 0) ha hb hF.fst hs
  simp only [zero_smul, sub_zero] at hw
  exact hw.prodMk
    ((hasDerivAt_primitive_Icc (by norm_num) ha hb hF.snd.fst hs).prodMk
      (hasDerivAt_coupled_Icc (by norm_num) ha hb (1 / 2) hF.snd.snd hF.snd.fst hs))

/-- The exact derivative at zero, distinguished from the zero operator value. -/
theorem hasDerivAt_green_zero [CompleteSpace E] {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℝ → E × E × E} (hF : ContinuousOn F (Icc a b)) :
    HasDerivAt (green F)
      ((F 0).1, (2 / 5 : ℝ) • (F 0).2.1,
       (2 / 5 : ℝ) • (F 0).2.2 + (2 / 25 : ℝ) • (F 0).2.1) 0 := by
  apply (hasDerivAt_green_Icc ha.le hb.le hF ⟨ha, hb⟩).congr_deriv
  simp only [average_zero (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num
  constructor <;> module

/-- The actual Green formula solves the three-row Euler system throughout
the interior, with no supplied solution as a hypothesis. -/
theorem green_euler_equation_Icc [CompleteSpace E] {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ContinuousOn F (Icc a b)) {s : ℝ} (hs : s ∈ Ioo a b) :
    s • deriv (green F) s = linearPart (green F s) + s • F s := by
  rw [(hasDerivAt_green_Icc ha hb hF hs).deriv]
  ext <;> simp only [linearPart, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, green, coupled, primitive, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add] <;> module

/-- The same open interval supports the one-derivative gain for every finite
regularity order, including continuous input. -/
theorem contDiffOn_green_succ_Ioo [CompleteSpace E] (n : ℕ) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {F : ℝ → E × E × E}
    (hF : ContDiffOn ℝ n F (Ioo a b)) :
    ContDiffOn ℝ (n + 1) (green F) (Ioo a b) :=
  (contDiffOn_primitive_succ_Ioo n (by norm_num) ha hb hF.fst).prodMk
    ((contDiffOn_primitive_succ_Ioo n (by norm_num) ha hb hF.snd.fst).prodMk
      (contDiffOn_coupled_succ_Ioo n (by norm_num) ha hb (1 / 2) hF.snd.snd hF.snd.fst))

/-- Smooth forcing gives a smooth Green solution on the unchanged interval. -/
theorem contDiffOn_green_Ioo {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {F : ℝ → E × E × E}
    (hF : ContDiffOn ℝ ∞ F (Ioo a b)) : ContDiffOn ℝ ∞ (green F) (Ioo a b) :=
  (contDiffOn_primitive_Ioo (by norm_num) ha hb hF.fst).prodMk
    ((contDiffOn_primitive_Ioo (by norm_num) ha hb hF.snd.fst).prodMk
      (contDiffOn_coupled_Ioo (by norm_num) ha hb (1 / 2) hF.snd.snd hF.snd.fst))

/-- The exact three row constants in the standard product norm. -/
theorem norm_green_rows_le_Icc {a b M : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ∀ t ∈ Icc a b, ‖F t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖(green F s).1‖ ≤ |s| * M ∧
      ‖(green F s).2.1‖ ≤ (2 / 5) * |s| * M ∧
      ‖(green F s).2.2‖ ≤ (12 / 25) * |s| * M := by
  have hw : ∀ t ∈ Icc a b, ‖(F t).1‖ ≤ M :=
    fun t ht => (norm_fst_le (F t)).trans (hF t ht)
  have hq : ∀ t ∈ Icc a b, ‖(F t).2.1‖ ≤ M :=
    fun t ht => (norm_fst_le (F t).2).trans ((norm_snd_le (F t)).trans (hF t ht))
  have hp : ∀ t ∈ Icc a b, ‖(F t).2.2‖ ≤ M :=
    fun t ht => (norm_snd_le (F t).2).trans ((norm_snd_le (F t)).trans (hF t ht))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [green, zero_add, div_one] using
      norm_primitive_le_Icc (by norm_num : (0 : ℝ) ≤ 0) ha hb hw hs
  · have h := norm_primitive_le_Icc (by norm_num : (0 : ℝ) ≤ 3 / 2) ha hb hq hs
    convert h using 1 <;> first | rfl | ring
  · have h := norm_coupled_le_Icc (by norm_num : (0 : ℝ) ≤ 3 / 2) ha hb
      (1 / 2) hp hq hs
    norm_num at h
    convert h using 1 <;> first | rfl | ring

/-- The coupled operator has pointwise norm at most distance from zero times
the forcing bound, despite its nonzero Jordan coupling. -/
theorem norm_green_le_Icc {a b M : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ∀ t ∈ Icc a b, ‖F t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) : ‖green F s‖ ≤ |s| * M := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hF 0 ⟨ha, hb⟩)
  obtain ⟨hw, hq, hp⟩ := norm_green_rows_le_Icc ha hb hF hs
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le hw (max_le (hq.trans (by nlinarith [abs_nonneg s]))
    (hp.trans (by nlinarith [abs_nonneg s])))

/-- A zero continuous endpoint and genuine differential equation determine
the full triple on the positive half-open interval. -/
theorem eq_green_of_hasDerivAt [CompleteSpace E] {d : ℝ} (hd : 0 < d)
    {Y F : ℝ → E × E × E} (hF : ContinuousOn F (Icc 0 d))
    (hY : ContinuousWithinAt Y (Ico 0 d) 0) (hY0 : Y 0 = 0)
    (hYd : ∀ s ∈ Ioo 0 d, HasDerivAt Y (s⁻¹ • linearPart (Y s) + F s) s) :
    EqOn Y (green F) (Ico 0 d) := by
  have hw : EqOn (fun t => (Y t).1) (primitive 0 (fun t => (F t).1)) (Ico 0 d) := by
    apply eq_primitive_of_hasDerivAt (by norm_num) hd hF.fst hY.fst
      (congrArg Prod.fst hY0)
    intro s hs
    have h := (ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
    simpa [linearPart, Function.comp_def] using h
  have hq0 : (Y 0).2.1 = 0 := congrArg (fun v : E × E × E => v.2.1) hY0
  have hp0 : (Y 0).2.2 = 0 := congrArg (fun v : E × E × E => v.2.2) hY0
  obtain ⟨hq, hp⟩ := eqOn_primitive_coupled (by norm_num : (0 : ℝ) ≤ 3 / 2) hd (1 / 2)
    hF.snd.snd hF.snd.fst hY.snd.snd hY.snd.fst hp0 hq0 (fun s hs => by
      have h := ((ContinuousLinearMap.snd ℝ E E).comp
        (ContinuousLinearMap.snd ℝ E (E × E))).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
      apply h.congr_deriv
      change s⁻¹ • ((1 / 2 : ℝ) • (Y s).2.1 - (3 / 2 : ℝ) • (Y s).2.2) +
        (F s).2.2 = _
      module) (fun s hs => by
      have h := ((ContinuousLinearMap.fst ℝ E E).comp
        (ContinuousLinearMap.snd ℝ E (E × E))).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
      apply h.congr_deriv
      change s⁻¹ • (-(3 / 2 : ℝ) • (Y s).2.1) + (F s).2.1 = _
      module)
  intro s hs
  exact Prod.ext (hw hs) (Prod.ext (hq hs) (hp hs))

end TriangularEuler
