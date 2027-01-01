/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParametricLinearFieldFlowProof

/-! # (F1a): the Euclidean parametric linear flow

`ParametricLinearFieldFlowEuclidStatement` (`ParametricLinearFieldFlowProof.lean:48`, job J136)
is proved here (`parametricLinearFieldFlowEuclid`, and (F1) `parametricLinearFieldFlow`), via
`parametricLinearFieldFlowEuclid_of_localFlow` and the proved child:

* (F1a-i) `ParametricLinearLocalFlowStatement`: a local flow `φ τ w x t`, `|t| ≤ 1`, of
  `ẋ = Σₐ wₐ f τ a x` for parameters `(τ, w)` near `(τ₀, 0)` and initial points near `x₀`,
  continuous in `(τ, w, x)` at time `1`, with values in a set `S ⊆ V` on which the fields are
  uniformly Lipschitz (Picard–Lindelöf for the augmented autonomous state `(τ, w, x)`;
  `parametricLinearLocalFlow`).

The reparametrization step (uniqueness for `ẋ = λ v(x)` against `t ↦ φ (λ t)`) is proved here
(`eqOn_smul_reparam_of_lipschitzOnWith`), and `ψ τ w x := φ τ w x 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (F1a-i): a parametric local flow for time `1`.** For fields `f τ a` on `ℝᵈ`, `C¹`
in `(τ, x)` at `(τ₀, x₀)`, and an open `V ∋ x₀`, there are `r > 0`, `K`, a set `S ⊆ V` and
`φ τ w x t` such that for `τ ∈ B(τ₀, r)`, `w ∈ B(0, r)`, `x ∈ B(x₀, r)`: the field
`y ↦ Σₐ wₐ f τ a y` is `K`-Lipschitz on `S`, `φ τ w x 0 = x`, and on `[-1, 1]` the curve
`φ τ w x` stays in `S` and solves `ẋ = Σₐ wₐ f τ a x`; moreover `(τ, w, x) ↦ φ τ w x 1` is
continuous on `B(τ₀, r) × B(0, r) × B(x₀, r)`.

*Why true.* `F(τ, w, x) = (0, 0, Σₐ wₐ f τ a x)` is `C¹` (hence Lipschitz and bounded) on a
closed ball `B̄` around `(τ₀, 0, x₀)` in `ℝ × ℝᵏ × ℝᵈ` (sup norm), inside `ℝ × ℝᵏ × V`.
`IsPicardLindelof.of_contDiffAt_one` and
`IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn` give a flow
`α(p, t)`, `|t| ≤ T`, continuous on `B̄' × [-T, T]`, in `B̄`. Its `τ`- and `w`-components
are constant (zero derivative), so `β = α.x` solves `ẋ = Σₐ wₐ f τ a x`. Put
`φ τ w x t = α((τ, w / T, x), T t).x`, `S = B̄(x₀, a')`, and `r ≤ T · r'`.
*Check.* `k = 0`: the field is `0`, `φ τ 0 x t = x`. Proved below (`parametricLinearLocalFlow`). -/
def ParametricLinearLocalFlowStatement : Prop :=
  ∀ (d k : ℕ) (f : ℝ → Fin k → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : Set (EuclideanSpace ℝ (Fin d))) (τ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
    IsOpen V → x₀ ∈ V →
    (∀ a, ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) => f q.1 a q.2) (τ₀, x₀)) →
    ∃ (r : ℝ) (K : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
      (φ : ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) → ℝ →
        EuclideanSpace ℝ (Fin d)),
      0 < r ∧ S ⊆ V ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) => φ p.1 p.2.1 p.2.2 1)
        (ball τ₀ r ×ˢ ball 0 r ×ˢ ball x₀ r) ∧
      ∀ τ ∈ ball τ₀ r, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, ∀ x ∈ ball x₀ r,
        LipschitzOnWith K (fun y => ∑ a, w a • f τ a y) S ∧ φ τ w x 0 = x ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, φ τ w x t ∈ S ∧
          HasDerivWithinAt (φ τ w x) (∑ a, w a • f τ a (φ τ w x t)) (Icc (-1) 1) t

/-- **Reparametrization by uniqueness.** If `φ₁` solves `ẋ = v(x)` and `φ₂` solves
`ẋ = λ v(x)` on `[-1, 1]`, both in a set `S` where `v` is Lipschitz, with `φ₁ 0 = φ₂ 0` and
`|λ| ≤ 1`, then `φ₂ t = φ₁ (λ t)` on `[-1, 1]`. -/
theorem eqOn_smul_reparam_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {S : Set E} {K : ℝ≥0} {φ₁ φ₂ : ℝ → E} {lam : ℝ}
    (hlam : lam ∈ Icc (-1 : ℝ) 1) (hv : LipschitzOnWith K v S) (h0 : φ₁ 0 = φ₂ 0)
    (h₁ : ∀ t ∈ Icc (-1 : ℝ) 1, φ₁ t ∈ S ∧ HasDerivWithinAt φ₁ (v (φ₁ t)) (Icc (-1) 1) t)
    (h₂ : ∀ t ∈ Icc (-1 : ℝ) 1, φ₂ t ∈ S ∧
      HasDerivWithinAt φ₂ (lam • v (φ₂ t)) (Icc (-1) 1) t) :
    ∀ t ∈ Icc (-1 : ℝ) 1, φ₂ t = φ₁ (lam * t) := by
  have hmaps : MapsTo (fun t : ℝ => lam * t) (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    have h1 : |lam * t| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hlam)).trans (abs_le.2 ht)
    exact abs_le.1 h1
  have hγ : ∀ t ∈ Icc (-1 : ℝ) 1, φ₁ (lam * t) ∈ S ∧
      HasDerivWithinAt (fun t => φ₁ (lam * t)) (lam • v (φ₁ (lam * t))) (Icc (-1) 1) t := by
    intro t ht
    refine ⟨(h₁ _ (hmaps ht)).1, ?_⟩
    have hh : HasDerivWithinAt (fun t : ℝ => lam * t) lam (Icc (-1) 1) t := by
      simpa using ((hasDerivAt_id t).const_mul lam).hasDerivWithinAt
    exact (h₁ _ (hmaps ht)).2.scomp t hh hmaps
  have hL : LipschitzOnWith (‖lam‖₊ * K) (fun y => lam • v y) S :=
    (lipschitzWith_smul lam).comp_lipschitzOnWith hv
  have hint : ∀ t ∈ Ioo (-1 : ℝ) 1, Icc (-1 : ℝ) 1 ∈ 𝓝 t := fun t ht => Icc_mem_nhds ht.1 ht.2
  have key := ODE_solution_unique_of_mem_Icc (v := fun _ y => lam • v y) (s := fun _ => S)
    (f := φ₂) (g := fun t => φ₁ (lam * t)) (t₀ := 0) (a := -1) (b := 1)
    (fun _ _ => hL) (by norm_num)
    (fun t ht => (h₂ t ht).2.continuousWithinAt)
    (fun t ht => (h₂ t (Ioo_subset_Icc_self ht)).2.hasDerivAt (hint t ht))
    (fun t ht => (h₂ t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => (hγ t ht).2.continuousWithinAt)
    (fun t ht => (hγ t (Ioo_subset_Icc_self ht)).2.hasDerivAt (hint t ht))
    (fun t ht => (hγ t (Ioo_subset_Icc_self ht)).1)
    (by simp [h0])
  exact fun t ht => key ht

/-- **(F1a) over (F1a-i)**: `ψ τ w x := φ τ w x 1`; the derivative in `s` of `ψ τ (s w) x`
comes from `ψ τ (s' w) x = φ τ (c w) x (s' / c)` for `|s'| < c`, `‖c w‖ < r`. -/
theorem parametricLinearFieldFlowEuclid_of_localFlow
    (hA : ParametricLinearLocalFlowStatement) : ParametricLinearFieldFlowEuclidStatement := by
  intro d k f J₀ V τ₀ x₀ hJ₀ hτ₀ hV hx₀ hC1
  obtain ⟨r, K, S, φ, hr, hSV, hφc, hφ⟩ := hA d k f V τ₀ x₀ hV hx₀ hC1
  obtain ⟨ρ, hρ, hρJ⟩ := Metric.isOpen_iff.1 hJ₀ τ₀ hτ₀
  have hsum : ∀ τ (c : ℝ) (w : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin d)),
      ∑ a, (c • w) a • f τ a y = c • ∑ a, w a • f τ a y := by
    intro τ c w y
    simp [Finset.smul_sum, smul_smul]
  have hrep : ∀ τ ∈ ball τ₀ r, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, ∀ x ∈ ball x₀ r,
      ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, φ τ (lam • w) x t = φ τ w x (lam * t) := by
    intro τ hτ w hw x hx lam hlam
    have hlw : lam • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_smul, Real.norm_eq_abs]
      calc |lam| * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact abs_le.2 hlam
        _ < r := by simpa using hw
    obtain ⟨hL, h0, h1⟩ := hφ τ hτ w hw x hx
    obtain ⟨-, h0', h2⟩ := hφ τ hτ (lam • w) hlw x hx
    refine eqOn_smul_reparam_of_lipschitzOnWith hlam hL (h0.trans h0'.symm) h1 ?_
    intro t ht
    refine ⟨(h2 t ht).1, ?_⟩
    rw [← hsum]
    exact (h2 t ht).2
  refine ⟨r, ball x₀ r, ball τ₀ (min r ρ), fun τ w x => φ τ w x 1, hr, isOpen_ball,
    mem_ball_self hr, isOpen_ball, mem_ball_self (lt_min hr hρ),
    (ball_subset_ball (min_le_right _ _)).trans hρJ, ?_, ?_⟩
  · exact hφc.mono (prod_mono (ball_subset_ball (min_le_left _ _)) subset_rfl)
  intro τ hτJ w hw x hx
  beta_reduce
  have hτ : τ ∈ ball τ₀ r := ball_subset_ball (min_le_left _ _) hτJ
  refine ⟨?_, fun s hs => ⟨hSV ((hφ τ hτ _ hs x hx).2.2 1 (by norm_num)).1, ?_⟩⟩
  · have h := hrep τ hτ w hw x hx 0 (by norm_num) 1 (by norm_num)
    rw [zero_smul, zero_mul, (hφ τ hτ w hw x hx).2.1] at h
    exact h
  have hsw : |s| * ‖w‖ < r := by
    have := mem_ball_zero_iff.1 hs
    rwa [norm_smul, Real.norm_eq_abs] at this
  obtain ⟨c, hcpos, hsc, hcw⟩ : ∃ c : ℝ, 0 < c ∧ |s| < c ∧ c * ‖w‖ < r := by
    have hD : 0 < r - |s| * ‖w‖ := by linarith
    have hq : 0 < (r - |s| * ‖w‖) / (‖w‖ + 1) := div_pos hD (by positivity)
    refine ⟨|s| + (r - |s| * ‖w‖) / (‖w‖ + 1), by positivity, by linarith, ?_⟩
    have h1 : (r - |s| * ‖w‖) / (‖w‖ + 1) * ‖w‖ < r - |s| * ‖w‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (by linarith) hD
    rw [add_mul]
    linarith
  have hcne : c ≠ 0 := hcpos.ne'
  have hcw' : c • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    exact hcw
  have hev : (fun s' : ℝ => φ τ (s' • w) x 1) =ᶠ[𝓝 s] (φ τ (c • w) x ∘ fun s' => s' / c) := by
    have hIoo : Ioo (-c) c ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])
    filter_upwards [hIoo] with s' hs'
    have hl : s' / c ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hcpos]
        linarith [hs'.1]
      · rw [div_le_iff₀ hcpos]
        linarith [hs'.2]
    have := hrep τ hτ (c • w) hcw' x hx (s' / c) hl 1 (by norm_num)
    rw [smul_smul, div_mul_cancel₀ s' hcne, mul_one] at this
    simp only [Function.comp_apply]
    exact this
  have hsc' : s / c ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [lt_div_iff₀ hcpos]
      linarith [neg_abs_le s]
    · rw [div_lt_iff₀ hcpos]
      linarith [le_abs_self s]
  obtain ⟨-, -, h2⟩ := hφ τ hτ (c • w) hcw' x hx
  have hd := ((h2 (s / c) (Ioo_subset_Icc_self hsc')).2.hasDerivAt
    (Icc_mem_nhds hsc'.1 hsc'.2)).scomp s ((hasDerivAt_id s).div_const c)
  simp only [id_eq] at hd
  have hval : φ τ (c • w) x (s / c) = φ τ (s • w) x 1 := by
    have := hrep τ hτ (c • w) hcw' x hx (s / c) (Ioo_subset_Icc_self hsc') 1 (by norm_num)
    rw [smul_smul, div_mul_cancel₀ s hcne, mul_one] at this
    exact this.symm
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hval, hsum, smul_smul, one_div, inv_mul_cancel₀ hcne, one_smul]

/-- **(F1) over (F1a-i)**. -/
theorem parametricLinearFieldFlow_of_localFlow (hA : ParametricLinearLocalFlowStatement) :
    ParametricLinearFieldFlowStatement.{u} :=
  parametricLinearFieldFlow_of_euclid (parametricLinearFieldFlowEuclid_of_localFlow hA)

/-- **(F1a-i) proved.** Picard–Lindelöf for the augmented field
`F(τ, w, x) = (0, 0, Σₐ wₐ f τ a x)` on `ℝ × ℝᵏ × ℝᵈ`, cut off to `0` outside the closed ball
`B̄(p₀, a')` (so that the mean value inequality keeps every solution in `B̄(p₀, a')`), with
`a' ≤ δ / 2` for `B(x₀, δ) ⊆ V`; then `φ τ w x t = (α((τ, w / ε', x), ε' t)).x`. -/
theorem parametricLinearLocalFlow : ParametricLinearLocalFlowStatement := by
  classical
  intro d k f V τ₀ x₀ hV hx₀ hC1
  let F : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) :=
    fun p => (0, 0, ∑ a, p.2.1 a • f p.1 a p.2.2)
  set p₀ : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) := (τ₀, 0, x₀) with hp₀
  have hF : ContDiffAt ℝ 1 F p₀ := by
    refine contDiffAt_const.prodMk (contDiffAt_const.prodMk ?_)
    refine ContDiffAt.sum fun a _ => ContDiffAt.fun_smul ?_ ?_
    · exact ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_snd)).contDiffAt
    · exact (hC1 a).comp p₀ (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV x₀ hx₀
  have ha : (0 : ℝ) < a := by
    have h := (hPL 0).mul_max_le
    have e : max ((0 : ℝ) + ε - 0) (0 - (0 - ε)) = ε := by simp
    have h' : (L : ℝ) * ε ≤ a - r := by
      calc (L : ℝ) * ε = L * max ((0 : ℝ) + ε - 0) (0 - (0 - ε)) := by rw [e]
        _ ≤ a - r := h
    have hL0 : (0 : ℝ) ≤ L * ε := mul_nonneg L.2 hε.le
    have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr
    linarith
  set a' : ℝ≥0 := min a (Real.toNNReal (δ / 2)) with ha'
  have ha'pos : 0 < a' := lt_min (NNReal.coe_pos.1 ha) (Real.toNNReal_pos.2 (half_pos hδ))
  obtain ⟨ε', hε', hPL'⟩ := IsPicardLindelof.exists_shrink_radius hε (hPL 0) (a' := a')
    (r' := a' / 2) (min_le_left _ _) (half_lt_self ha'pos)
  set r' : ℝ≥0 := a' / 2 with hr'
  have hr'pos : (0 : ℝ) < r' := NNReal.coe_pos.2 (half_pos ha'pos)
  have hr'a : (r' : ℝ) < a' := NNReal.coe_lt_coe.2 (half_lt_self ha'pos)
  have h0mem : (0 : ℝ) ∈ Icc (0 - ε') (0 + ε') := ⟨by linarith, by linarith⟩
  have hm : (L : ℝ) * ε' ≤ a' - r' := by
    have h := hPL'.mul_max_le
    have e : max ((0 : ℝ) + ε' - 0) (0 - (0 - ε')) = ε' := by simp
    calc (L : ℝ) * ε' = L * max ((0 : ℝ) + ε' - 0) (0 - (0 - ε')) := by rw [e]
      _ ≤ a' - r' := h
  -- the cut-off field
  let G : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) :=
    fun p => if p ∈ closedBall p₀ a' then F p else 0
  have hGF : ∀ p ∈ closedBall p₀ a', G p = F p := fun p hp => ite_eq_left hp
  have hGb : ∀ p, ‖G p‖ ≤ L := by
    intro p
    by_cases hp : p ∈ closedBall p₀ a'
    · rw [hGF p hp]
      exact hPL'.norm_le 0 h0mem p hp
    · simp only [G, ite_eq_right hp, norm_zero]
      exact L.2
  have hPLG : IsPicardLindelof (fun _ => G) (tmin := 0 - ε') (tmax := 0 + ε') ⟨0, h0mem⟩ p₀
      a' r' L K := by
    refine IsPicardLindelof.of_time_independent (fun p _ => hGb p) ?_ hPL'.mul_max_le
    intro p hp q hq
    rw [hGF p hp, hGF q hq]
    exact hPL'.lipschitzOnWith 0 h0mem hp hq
  obtain ⟨α, hα, hαc⟩ := hPLG.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hα0 : ∀ p ∈ closedBall p₀ r', α (p, 0) = p := fun p hp => (hα p hp).1
  -- solutions stay in `B̄(p₀, a')`
  have hstay : ∀ p ∈ closedBall p₀ r', ∀ t ∈ Icc (0 - ε') (0 + ε'),
      α (p, t) ∈ closedBall p₀ a' := by
    intro p hp t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => α (p, u)) (fun u hu => (hα p hp).2 u hu) (fun u _ => hGb _)
      (convex_Icc _ _) h0mem ht
    simp only [hα0 p hp] at hmv
    have ht' : ‖t - 0‖ ≤ ε' := by
      rw [sub_zero, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have h1 : dist (α (p, t)) p ≤ L * ε' := by
      rw [dist_eq_norm]
      exact hmv.trans (mul_le_mul_of_nonneg_left ht' L.2)
    rw [mem_closedBall] at hp ⊢
    linarith [dist_triangle (α (p, t)) p p₀]
  -- the `τ`- and `w`-components are constant
  have hcomp : ∀ p ∈ closedBall p₀ r', ∀ t ∈ Icc (0 - ε') (0 + ε'),
      (α (p, t)).1 = p.1 ∧ (α (p, t)).2.1 = p.2.1 := by
    intro p hp t ht
    have hd := (hα p hp).2
    have hGα : ∀ u ∈ Icc (0 - ε') (0 + ε'), G (α (p, u)) = F (α (p, u)) :=
      fun u hu => hGF _ (hstay p hp u hu)
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun u => (α (p, u)).1) (f' := fun u => (G (α (p, u))).1)
      (fun u hu => by
        have h := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k) ×
          EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivWithinAt u (hd u hu)
        exact h)
      (fun u hu => by simp [hGα u hu, F]) (convex_Icc _ _) h0mem ht
    have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun u => (α (p, u)).2.1) (f' := fun u => (G (α (p, u))).2.1)
      (fun u hu => by
        have h := ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin d))).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k) ×
          EuclideanSpace ℝ (Fin d)))).hasFDerivAt.comp_hasDerivWithinAt u (hd u hu)
        exact h)
      (fun u hu => by simp [hGα u hu, F]) (convex_Icc _ _) h0mem ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, hα0 p hp] at h1 h2
    exact ⟨h1, h2⟩
  -- the `x`-component solves the parametric equation
  have hxd : ∀ p ∈ closedBall p₀ r', ∀ t ∈ Icc (0 - ε') (0 + ε'),
      HasDerivWithinAt (fun u => (α (p, u)).2.2)
        (∑ a, p.2.1 a • f p.1 a (α (p, t)).2.2) (Icc (0 - ε') (0 + ε')) t := by
    intro p hp t ht
    have h := ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.comp_hasDerivWithinAt t ((hα p hp).2 t ht)
    refine h.congr_deriv ?_
    obtain ⟨e1, e2⟩ := hcomp p hp t ht
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply]
    rw [hGF _ (hstay p hp t ht)]
    simp only [F, e1, e2]
  -- parameters
  set ρ : ℝ := min (r' : ℝ) (ε' * r') with hρ
  have hρpos : 0 < ρ := lt_min hr'pos (mul_pos hε' hr'pos)
  have hρa : ρ ≤ a' := (min_le_left _ _).trans hr'a.le
  have hpin : ∀ τ ∈ ball τ₀ ρ, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ρ, ∀ x ∈ ball x₀ ρ,
      ((τ, ε'⁻¹ • w, x) : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)) ∈
        closedBall p₀ r' := by
    intro τ hτ w hw x hx
    rw [mem_ball] at hτ hx
    rw [mem_ball_zero_iff] at hw
    have h1 : ρ ≤ r' := min_le_left _ _
    have h2 : ρ ≤ ε' * r' := min_le_right _ _
    rw [mem_closedBall, hp₀, Prod.dist_eq, Prod.dist_eq]
    refine max_le (by simpa using (hτ.trans_le h1).le)
      (max_le ?_ (by simpa using (hx.trans_le h1).le))
    have h3 : ‖w‖ ≤ ε' * r' := (hw.trans_le h2).le
    simp only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε']
    rw [inv_mul_le_iff₀ hε']
    exact h3
  have hLip : ∀ τ ∈ ball τ₀ ρ, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ρ,
      LipschitzOnWith K (fun y => ∑ a, w a • f τ a y) (closedBall x₀ a') := by
    intro τ hτ w hw
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    have hmem : ∀ z ∈ closedBall x₀ (a' : ℝ),
        ((τ, w, z) : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)) ∈
          closedBall p₀ a' := by
      intro z hz
      rw [mem_closedBall, hp₀, Prod.dist_eq, Prod.dist_eq]
      refine max_le ((mem_ball.1 hτ).le.trans hρa) (max_le ?_ (mem_closedBall.1 hz))
      exact (mem_ball.1 hw).le.trans hρa
    have h := (hPL'.lipschitzOnWith 0 h0mem).dist_le_mul _ (hmem y hy) _ (hmem y' hy')
    simpa [F, Prod.dist_eq, max_eq_right dist_nonneg] using h
  have hmapsT : MapsTo (fun y : ℝ => ε' * y) (Icc (-1) 1) (Icc (0 - ε') (0 + ε')) := by
    intro t ht
    constructor
    · nlinarith [mul_nonneg hε'.le (show (0 : ℝ) ≤ t + 1 by linarith [ht.1])]
    · nlinarith [mul_nonneg hε'.le (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])]
  refine ⟨ρ, K, closedBall x₀ a', fun τ w x t => (α ((τ, ε'⁻¹ • w, x), ε' * t)).2.2, hρpos,
    ?_, ?_, ?_⟩
  · intro y hy
    apply hδV
    have h := NNReal.coe_le_coe.2 (min_le_right a (Real.toNNReal (δ / 2)))
    rw [Real.coe_toNNReal _ (half_pos hδ).le] at h
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith
  · have hmaps : MapsTo
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) =>
          (((p.1, ε'⁻¹ • p.2.1, p.2.2) : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
            ε' * 1))
        (ball τ₀ ρ ×ˢ ball 0 ρ ×ˢ ball x₀ ρ) (closedBall p₀ r' ×ˢ Icc (0 - ε') (0 + ε')) :=
      fun p hp => ⟨hpin p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2, hmapsT ⟨by norm_num, by norm_num⟩⟩
    have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) =>
          (((p.1, ε'⁻¹ • p.2.1, p.2.2) : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
            ε' * 1)) := by fun_prop
    exact (continuous_snd.comp continuous_snd).comp_continuousOn
      (hαc.comp hcont.continuousOn hmaps)
  intro τ hτ w hw x hx
  have hp := hpin τ hτ w hw x hx
  refine ⟨hLip τ hτ w hw, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [mul_zero, hα0 _ hp]
  · have hs := hstay _ hp (ε' * t) (hmapsT ht)
    rw [mem_closedBall, hp₀, Prod.dist_eq, Prod.dist_eq] at hs
    exact mem_closedBall.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  · have hd := (hxd _ hp (ε' * t) (hmapsT ht)).scomp t
      ((hasDerivAt_id' (x := t)).const_mul ε').hasDerivWithinAt hmapsT
    refine hd.congr_deriv ?_
    rw [mul_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [smul_smul, hε'.ne']

/-- **(F1a)**, proved. -/
theorem parametricLinearFieldFlowEuclid : ParametricLinearFieldFlowEuclidStatement :=
  parametricLinearFieldFlowEuclid_of_localFlow parametricLinearLocalFlow

/-- **(F1)**, proved. -/
theorem parametricLinearFieldFlow : ParametricLinearFieldFlowStatement.{u} :=
  parametricLinearFieldFlow_of_euclid parametricLinearFieldFlowEuclid

end RicciFlow.Bamler.Structure
