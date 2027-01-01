/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Regularity
import RicciFlow.Analysis.ODE.EulerIntegral.Operator
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-! # A diagonal Green operator for the four-dimensional regular-singular system

The squared-distance equations have exponents zero, two, and three halves.
We apply the scalar Euler primitives to each eigenspace. Their bounds in the
maximum norm give a contraction on a small symmetric interval.
-/

noncomputable section
open Set EulerIntegral
open scoped ContDiff
namespace BryantFour.Green

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variation of constants in the three eigendirections. -/
def green (F : ℝ → E × E × E) (s : ℝ) : E × E × E :=
  (primitive 0 (fun t => (F t).1) s, primitive 2 (fun t => (F t).2.1) s,
    primitive (3 / 2) (fun t => (F t).2.2) s)

/-- Diagonal form of the squared-distance linearization. -/
def linearPart : (E × E × E) →L[ℝ] (E × E × E) where
  toFun v := (0, -(2 : ℝ) • v.2.1, -(3 / 2 : ℝ) • v.2.2)
  map_add' v w := by ext <;> simp [Prod.fst_add, Prod.snd_add, smul_add]
  map_smul' c v := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, smul_smul,
      RingHom.id_apply] <;> module
  cont := by fun_prop

theorem green_zero (F : ℝ → E × E × E) : green F 0 = 0 := by
  simp [green, primitive_zero]

private theorem green_congrOn_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F G : ℝ → E × E × E} (hFG : EqOn F G (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    green F s = green G s := by
  have he (l : ℝ) (p : E × E × E → E) :
      primitive l (fun u => p (F u)) s = primitive l (fun u => p (G u)) s :=
    congrArg (fun v : E => s • v)
      (average_congrOn_Icc ha hb (fun u hu => congrArg p (hFG hu)) l hs)
  exact Prod.ext (he _ Prod.fst) (Prod.ext (he _ (fun v => v.2.1)) (he _ (fun v => v.2.2)))

private theorem continuousOn_green_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ContinuousOn F (Icc a b)) :
    ContinuousOn (green F) (Icc a b) :=
  (continuousOn_primitive_Icc (by norm_num) ha hb hF.fst).prodMk
    ((continuousOn_primitive_Icc (by norm_num) ha hb hF.snd.fst).prodMk
      (continuousOn_primitive_Icc (by norm_num) ha hb hF.snd.snd))

/-- The integral is a genuine solution throughout the interval, including zero. -/
theorem green_euler_equation_Icc [CompleteSpace E] {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ContinuousOn F (Icc a b)) {s : ℝ} (hs : s ∈ Ioo a b) :
    s • deriv (green F) s = linearPart (green F s) + s • F s := by
  have h := (hasDerivAt_primitive_Icc (by norm_num : (0:ℝ) ≤ 0) ha hb hF.fst hs).prodMk
    ((hasDerivAt_primitive_Icc (by norm_num : (0:ℝ) ≤ 2) ha hb hF.snd.fst hs).prodMk
      (hasDerivAt_primitive_Icc (by norm_num : (0:ℝ) ≤ 3/2) ha hb hF.snd.snd hs))
  rw [show deriv (green F) s = _ from h.deriv]
  ext <;> simp only [linearPart, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, green, primitive, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, zero_smul] <;> module

private theorem contDiffOn_green_succ_Ioo [CompleteSpace E] (n : ℕ) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {F : ℝ → E × E × E}
    (hF : ContDiffOn ℝ n F (Ioo a b)) :
    ContDiffOn ℝ (n + 1) (green F) (Ioo a b) :=
  (contDiffOn_primitive_succ_Ioo n (by norm_num) ha hb hF.fst).prodMk
    ((contDiffOn_primitive_succ_Ioo n (by norm_num) ha hb hF.snd.fst).prodMk
      (contDiffOn_primitive_succ_Ioo n (by norm_num) ha hb hF.snd.snd))

private theorem norm_green_le_Icc {a b M : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F : ℝ → E × E × E} (hF : ∀ t ∈ Icc a b, ‖F t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) : ‖green F s‖ ≤ |s| * M := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hF 0 ⟨ha, hb⟩)
  have hrow (l : ℝ) (hl : 0 ≤ l) (p : E × E × E → E)
      (h : ∀ v, ‖p v‖ ≤ ‖v‖) : ‖primitive l (fun t => p (F t)) s‖ ≤ |s| * M :=
    (norm_primitive_le_Icc hl ha hb (fun t ht => (h _).trans (hF t ht)) hs).trans
      (mul_le_mul_of_nonneg_left (div_le_self hM (by linarith)) (abs_nonneg _))
  exact max_le (hrow 0 (by norm_num) _ norm_fst_le)
    (max_le (hrow 2 (by norm_num) _ (fun v => (norm_fst_le v.2).trans (norm_snd_le v)))
      (hrow (3 / 2) (by norm_num) _ (fun v => (norm_snd_le v.2).trans (norm_snd_le v))))

private def greenLinear {d : ℝ} (hd : 0 ≤ d) :
    C(Icc (-d) d, E × E × E) →ₗ[ℝ] C(Icc (-d) d, E × E × E) where
  toFun F := ⟨fun s => green (IccExtend (neg_le_self hd) F) s,
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_green_Icc (neg_nonpos.mpr hd) hd F.continuous.Icc_extend'.continuousOn)⟩
  map_add' F G := by
    apply ContinuousMap.ext
    intro s
    apply Prod.ext
    · exact primitive_add_Icc (by norm_num) (neg_nonpos.mpr hd) hd
        F.continuous.Icc_extend'.continuousOn.fst
        G.continuous.Icc_extend'.continuousOn.fst s.property
    · apply Prod.ext
      · exact primitive_add_Icc (by norm_num) (neg_nonpos.mpr hd) hd
          F.continuous.Icc_extend'.continuousOn.snd.fst
          G.continuous.Icc_extend'.continuousOn.snd.fst s.property
      · exact primitive_add_Icc (by norm_num) (neg_nonpos.mpr hd) hd
          F.continuous.Icc_extend'.continuousOn.snd.snd
          G.continuous.Icc_extend'.continuousOn.snd.snd s.property
  map_smul' c F := by
    apply ContinuousMap.ext
    intro s
    apply Prod.ext
    · exact primitive_smul 0 c (fun t => (IccExtend (neg_le_self hd) F t).1) s
    · apply Prod.ext
      · exact primitive_smul 2 c (fun t => (IccExtend (neg_le_self hd) F t).2.1) s
      · exact primitive_smul (3 / 2) c
          (fun t => (IccExtend (neg_le_self hd) F t).2.2) s

private theorem norm_greenLinear_le {d : ℝ} (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E × E × E)) : ‖greenLinear hd F‖ ≤ d * ‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  exact (norm_green_le_Icc (neg_nonpos.mpr hd) hd
    (fun t _ => F.norm_coe_le_norm (projIcc (-d) d (neg_le_self hd) t)) s.property).trans
    (mul_le_mul_of_nonneg_right (abs_le.mpr s.property) (norm_nonneg F))

/-- The actual three-row Green operator on the standard space of continuous
triples. This function space is complete whenever the target is complete. -/
private def greenCLM {d : ℝ} (hd : 0 ≤ d) :
    C(Icc (-d) d, E × E × E) →L[ℝ] C(Icc (-d) d, E × E × E) :=
  (greenLinear (E := E) hd).mkContinuous d (norm_greenLinear_le (E := E) hd)

/-- Exact evaluation, tying the bundled map to the integral producer. -/
private theorem greenCLM_apply {d : ℝ} (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E × E × E)) (s : Icc (-d) d) :
    greenCLM hd F s = green (IccExtend (neg_le_self hd) F) s := rfl

/-- The maximum product norm gives the radius as the operator bound. -/
private theorem norm_greenCLM_le {d : ℝ} (hd : 0 ≤ d) : ‖greenCLM (E := E) hd‖ ≤ d :=
  (greenLinear (E := E) hd).mkContinuous_norm_le hd (norm_greenLinear_le (E := E) hd)

/-- The bound is on differences of actual inputs, as required by contraction. -/
private theorem norm_greenCLM_sub_le {d : ℝ} (hd : 0 ≤ d)
    (F G : C(Icc (-d) d, E × E × E)) :
    ‖greenCLM hd F - greenCLM hd G‖ ≤ d * ‖F - G‖ := by
  have h : ‖greenCLM hd (F - G)‖ ≤ d * ‖F - G‖ := norm_greenLinear_le hd (F - G)
  simpa only [map_sub] using h

variable [CompleteSpace E]

/-- A genuine uniform contraction produces an actual continuous integral solution.
The forcing is controlled only on the specified compact time interval and state
ball. The returned curve is tied to the canonical integral and is unique in that ball. -/
theorem exists_green_fixedPoint {d e M L : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hdM : d * M ≤ e) (hdL : d * L < 1)
    (Ψ : ℝ → E × E × E → E × E × E)
    (hΨ : ContinuousOn (fun p : ℝ × (E × E × E) => Ψ p.1 p.2)
      (Icc (-d) d ×ˢ Metric.closedBall 0 e))
    (hbound : ∀ s ∈ Icc (-d) d, ∀ v : E × E × E, ‖v‖ ≤ e → ‖Ψ s v‖ ≤ M)
    (hlip : ∀ s ∈ Icc (-d) d, ∀ v w : E × E × E, ‖v‖ ≤ e → ‖w‖ ≤ e →
      ‖Ψ s v - Ψ s w‖ ≤ L * ‖v - w‖) :
    ∃ V : C(Icc (-d) d, E × E × E), ‖V‖ ≤ e ∧
      (∀ s : Icc (-d) d, V s = green (fun t => Ψ t (IccExtend (neg_le_self hd) V t)) s) ∧
      (∀ W : C(Icc (-d) d, E × E × E), ‖W‖ ≤ e →
        (∀ s : Icc (-d) d, W s = green (fun t => Ψ t (IccExtend (neg_le_self hd) W t)) s) →
        W = V) := by
  let X := C(Icc (-d) d, E × E × E)
  let B := Metric.closedBall (0 : X) e
  have hnorm (v : B) : ‖(v : X)‖ ≤ e := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using v.property
  let force (v : B) : X := ⟨fun s => Ψ s (v.val s), by
    apply hΨ.comp_continuous (continuous_subtype_val.prodMk v.val.continuous)
    intro s
    exact ⟨s.property, by simpa only [Metric.mem_closedBall, dist_zero_right] using
      (v.val.norm_coe_le_norm s).trans (hnorm v)⟩⟩
  have hforce (v : B) : ‖force v‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM).mpr
    intro s
    exact hbound s s.property (v.val s) ((v.val.norm_coe_le_norm s).trans (hnorm v))
  have hforce_sub (v w : B) : ‖force v - force w‖ ≤ L * ‖(v : X) - (w : X)‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).mpr
    intro s
    exact (hlip s s.property (v.val s) (w.val s)
      ((v.val.norm_coe_le_norm s).trans (hnorm v))
      ((w.val.norm_coe_le_norm s).trans (hnorm w))).trans
      (mul_le_mul_of_nonneg_left (((v : X) - (w : X)).norm_coe_le_norm s) hL)
  have hmap (v : B) : ‖greenCLM (E := E) hd (force v)‖ ≤ e := by
    calc
      _ ≤ ‖greenCLM (E := E) hd‖ * ‖force v‖ := (greenCLM (E := E) hd).le_opNorm _
      _ ≤ d * M := mul_le_mul (norm_greenCLM_le (E := E) hd) (hforce v) (norm_nonneg _) hd
      _ ≤ e := hdM
  let φ : B → B := fun v => ⟨greenCLM (E := E) hd (force v), by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using hmap v⟩
  have hc : ContractingWith ⟨d * L, mul_nonneg hd hL⟩ φ := by
    refine ⟨hdL, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    change dist (greenCLM (E := E) hd (force v)) (greenCLM (E := E) hd (force w)) ≤
      (d * L) * dist (v.val : C(Icc (-d) d, E × E × E)) w.val
    rw [dist_eq_norm, dist_eq_norm]
    calc
      _ ≤ d * ‖force v - force w‖ := norm_greenCLM_sub_le (E := E) hd _ _
      _ ≤ d * (L * ‖(v : X) - (w : X)‖) := mul_le_mul_of_nonneg_left (hforce_sub v w) hd
      _ = _ := by ring
  let : CompleteSpace B := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let : Nonempty B := ⟨⟨0, by simp [B, he]⟩⟩
  let v := hc.fixedPoint φ
  have hv : φ v = v := hc.fixedPoint_isFixedPt
  have heq (w : B) (s : Icc (-d) d) :
      greenCLM (E := E) hd (force w) s =
        green (fun t => Ψ t (IccExtend (neg_le_self hd) w.val t)) s := by
    rw [greenCLM_apply]
    apply green_congrOn_Icc (neg_nonpos.mpr hd) hd _ s.property
    intro t ht
    simp only [IccExtend_of_mem (neg_le_self hd) _ ht, force]
    rfl
  refine ⟨v.val, hnorm v, ?_, ?_⟩
  · intro s
    have h := congrArg (fun w : B => w.val s) hv
    exact h.symm.trans (heq v s)
  · intro W hW hWeq
    let w : B := ⟨W, by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hW⟩
    have hw : φ w = w := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro s
      exact (heq w s).trans (hWeq s).symm
    exact congrArg Subtype.val (hc.fixedPoint_unique hw)

/-- A continuous actual Green fixed point is smooth on its original open
interval when the nonlinear forcing is smooth at every point of its graph.
The induction gains a derivative without ever shrinking that interval. -/
theorem contDiffOn_of_eq_green {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {V : ℝ → E × E × E} {Ψ : ℝ → E × E × E → E × E × E}
    (hV : ContinuousOn V (Ioo a b))
    (hΨ : ∀ s ∈ Ioo a b,
      ContDiffAt ℝ ∞ (fun p : ℝ × (E × E × E) => Ψ p.1 p.2) (s, V s))
    (heq : EqOn V (green (fun s => Ψ s (V s))) (Ioo a b)) :
    ContDiffOn ℝ ∞ V (Ioo a b) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hV
  | succ n ih =>
    have hforce : ContDiffOn ℝ n (fun s => Ψ s (V s)) (Ioo a b) := by
      intro s hs
      exact ((hΨ s hs).of_le (by simp)).comp_contDiffWithinAt s
        (contDiffWithinAt_id.prodMk (ih s hs))
    exact (contDiffOn_green_succ_Ioo n ha hb hforce).congr heq

end BryantFour.Green
