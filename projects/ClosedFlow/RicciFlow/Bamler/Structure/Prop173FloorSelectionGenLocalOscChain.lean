/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorReductionGenFloorChains
import RicciFlow.Analysis.Manifold.ChartGradientBound

/-! # Tools for two-dimensional Morrey on a fiber ball

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6954–6975. Two pieces of the Morrey application in `Prop173FloorSelectionGenLocalOsc`:

* **Short chains that stay near the start.** If `x` and `z` are at path distance `< D R` in a
  subset `S`, then for `m > 20 D` there are `m + 1` points of `S` from `x` to `z` with
  consecutive path distances `< R / 20`, each at path distance `< D R` from `x`
  (`exists_short_subsetPath_chain_near`). This is `exists_short_subsetPath_chain` with the
  extra conclusion, read off the same arclength subdivision of one curve.
* **The pulled-back derivative of `e^{-f/4}`.** For a map `Φ` from the plane whose pullback
  metric is at most `P`, `‖D(e^{-f/4} ∘ Φ)‖⁴ ≤ P² / 256 · |∇f|⁴ e^{-f}` at `Φ`
  (`norm_fderiv_exp_neg_quarter_comp_pow_four_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure

section Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Short chains near the start for the path distance in a subset.** If `x` and `z` are at
path distance `< D R` in `S`, then for `m > 20 D` there are `m + 1` points of `S` from `x` to
`z` with consecutive path distances `< R / 20`, all at path distance `< D R` from `x`. -/
theorem exists_short_subsetPath_chain_near (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (S : Set M) (x z : M) {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hz : subsetPathEDist g S x z < ENNReal.ofReal (D * R)) (m : ℕ) (hm : 20 * D < (m : ℝ)) :
    ∃ p : ℕ → M, p 0 = x ∧ p m = z ∧ (∀ k, p k ∈ S) ∧
      (∀ k, subsetPathEDist g S x (p k) < ENNReal.ofReal (D * R)) ∧
      ∀ k < m, subsetPathEDist g S (p k) (p (k + 1)) < ENNReal.ofReal (R / 20) := by
  unfold subsetPathEDist at hz
  simp only [iInf_lt_iff] at hz
  obtain ⟨γ, hγ, h0, h1, hS, hlen⟩ := hz
  have hfin : riemannianPathELength g γ 0 1 ≠ ⊤ := ne_top_of_lt hlen
  set ℓ : ℝ → ℝ := fun s => (riemannianPathELength g γ 0 s).toReal with hℓ
  have hℓ0 : ℓ 0 = 0 := by
    simp only [hℓ, riemannianPathELength, Ioo_self, Measure.restrict_empty,
      lintegral_zero_measure, ENNReal.toReal_zero]
  have hL0 : 0 ≤ ℓ 1 := ENNReal.toReal_nonneg
  have hmpos : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, lt_irrefl] at hmpos
  have hivt := intermediate_value_Icc zero_le_one
    (continuousOn_riemannianPathELength_toReal g γ hfin)
  have hpick : ∀ k : ℕ, ∃ s ∈ Icc (0 : ℝ) 1, ℓ s = ((min k m : ℕ) : ℝ) * ℓ 1 / m := by
    intro k
    apply hivt
    change _ ∈ Icc (ℓ 0) (ℓ 1)
    rw [hℓ0]
    have hkm : ((min k m : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_right k m
    constructor
    · positivity
    · rw [div_le_iff₀ hmpos]
      nlinarith
  choose s hs hℓs using hpick
  let s' : ℕ → ℝ := fun k => if k = 0 then 0 else if k = m then 1 else s k
  have hs' : ∀ k, s' k ∈ Icc (0 : ℝ) 1 := by
    intro k
    simp only [s']
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hs k
  have hℓs' : ∀ k ≤ m, ℓ (s' k) = (k : ℝ) * ℓ 1 / m := by
    intro k hk
    simp only [s']
    split_ifs with hk0 hkm
    · rw [hℓ0, hk0, Nat.cast_zero, zero_mul, zero_div]
    · rw [hkm, mul_div_cancel_left₀ _ hmpos.ne']
    · rw [hℓs k, min_eq_left hk]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun k => γ (s' k), ?_, ?_, fun k => hS _ (hs' k), ?_, ?_⟩
  · simp only [s', ↓reduceIte, h0]
  · simp only [s', hm0, ↓reduceIte, h1]
  · intro k
    have hc := subsetPathEDist_le_of_curve g S γ hγ hS h01 (hs' k)
    rw [h0, min_eq_left (hs' k).1, max_eq_right (hs' k).1] at hc
    exact (hc.trans (riemannianPathELength_mono g γ le_rfl (hs' k).2)).trans_lt hlen
  intro k hk
  refine (subsetPathEDist_le_of_curve g S γ hγ hS (hs' k) (hs' (k + 1))).trans_lt ?_
  have hmin0 : 0 ≤ min (s' k) (s' (k + 1)) := le_min (hs' k).1 (hs' (k + 1)).1
  have hmax1 : max (s' k) (s' (k + 1)) ≤ 1 := max_le (hs' k).2 (hs' (k + 1)).2
  have hfin2 : riemannianPathELength g γ (min (s' k) (s' (k + 1)))
      (max (s' k) (s' (k + 1))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (riemannianPathELength_mono g γ hmin0 hmax1)
  rw [← ENNReal.ofReal_toReal hfin2]
  apply ENNReal.ofReal_lt_ofReal_iff'.mpr
  refine ⟨?_, by positivity⟩
  have hL : ℓ 1 < D * R := ENNReal.toReal_lt_of_lt_ofReal hlen
  have hadd := riemannianPathELength_toReal_add g γ hfin hmin0 (min_le_max) hmax1
  have hk1 := hℓs' k hk.le
  have hk2 := hℓs' (k + 1) hk
  have hring : (k : ℝ) * ℓ 1 / m + ℓ 1 / m = ((k : ℝ) + 1) * ℓ 1 / m := by ring
  have hval : (riemannianPathELength g γ (min (s' k) (s' (k + 1)))
      (max (s' k) (s' (k + 1)))).toReal = ℓ 1 / m := by
    rcases le_total (s' k) (s' (k + 1)) with h | h
    · rw [min_eq_left h, max_eq_right h] at hadd ⊢
      change ℓ (s' (k + 1)) = ℓ (s' k) + _ at hadd
      rw [hk1, hk2] at hadd
      push_cast at hadd
      linarith
    · rw [min_eq_right h, max_eq_left h] at hadd ⊢
      change ℓ (s' k) = ℓ (s' (k + 1)) + _ at hadd
      rw [hk1, hk2] at hadd
      push_cast at hadd
      have hnn := ENNReal.toReal_nonneg (a := riemannianPathELength g γ (s' (k + 1)) (s' k))
      have hL1 : 0 ≤ ℓ 1 / m := by positivity
      have : ℓ 1 / m = 0 := by linarith
      rw [this]
      linarith
  rw [hval, div_lt_iff₀ hmpos]
  nlinarith

end Metric

section Derivative
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- **The pulled-back derivative of `e^{-f/4}`.** If the pullback of `g` under `Φ` is at most
`P` times the Euclidean metric at `v`, then `‖D(e^{-f/4} ∘ Φ)(v)‖⁴ ≤ P² / 256 · |∇f|⁴ e^{-f}`
at `Φ v`. -/
theorem norm_fderiv_exp_neg_quarter_comp_pow_four_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) {Φ : EuclideanSpace ℝ (Fin 2) → N} {f : N → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, F) Φ v)
    (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f (Φ v)) {P : ℝ} (hP : 0 ≤ P)
    (hmetric : ∀ e : EuclideanSpace ℝ (Fin 2), g.inner (Φ v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, F) Φ v e)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, F) Φ v e) ≤ P * ‖e‖ ^ 2) :
    ‖fderiv ℝ (fun w => Real.exp (-f (Φ w) / 4)) v‖ ^ 4 ≤
      P ^ 2 / 256 * (normGradSqFun g f (Φ v) ^ 2 * Real.exp (-f (Φ v))) := by
  have h2 : ‖fderiv ℝ (f ∘ Φ) v‖ ^ 2 ≤ P * normGradSqFun g f (Φ v) :=
    RicciFlow.Analysis.Manifold.norm_fderiv_comp_sq_le_of_chart_metric_upper g hΦ hf hP
      (fun e => hmetric e)
  have hFd : DifferentiableAt ℝ (f ∘ Φ) v :=
    mdifferentiableAt_iff_differentiableAt.mp (hf.comp v hΦ)
  have hd : HasFDerivAt (fun w => Real.exp (-f (Φ w) / 4))
      (Real.exp (-f (Φ v) / 4) • ((-(1 / 4 : ℝ)) • fderiv ℝ (f ∘ Φ) v)) v := by
    have hlin := (hFd.hasFDerivAt.const_mul (-(1 / 4 : ℝ))).exp
    have heq : (fun w => Real.exp (-(1 / 4 : ℝ) * (f ∘ Φ) w)) =
        fun w => Real.exp (-f (Φ w) / 4) := by
      funext w
      congr 1
      simp only [Function.comp_apply]
      ring
    have hv : -(1 / 4 : ℝ) * (f ∘ Φ) v = -f (Φ v) / 4 := by
      simp only [Function.comp_apply]
      ring
    rw [heq, hv] at hlin
    exact hlin
  have hq : 0 ≤ normGradSqFun g f (Φ v) := metric_inner_self_nonneg g (Φ v) _
  have hnorm : ‖fderiv ℝ (fun w => Real.exp (-f (Φ w) / 4)) v‖ =
      Real.exp (-f (Φ v) / 4) * (1 / 4) * ‖fderiv ℝ (f ∘ Φ) v‖ := by
    rw [hd.fderiv, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    norm_num
    ring
  have hexp : Real.exp (-f (Φ v) / 4) ^ 4 = Real.exp (-f (Φ v)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : ‖fderiv ℝ (f ∘ Φ) v‖ ^ 4 ≤ P ^ 2 * normGradSqFun g f (Φ v) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg _) h2 2
    calc ‖fderiv ℝ (f ∘ Φ) v‖ ^ 4 = (‖fderiv ℝ (f ∘ Φ) v‖ ^ 2) ^ 2 := by ring
      _ ≤ (P * normGradSqFun g f (Φ v)) ^ 2 := this
      _ = P ^ 2 * normGradSqFun g f (Φ v) ^ 2 := by ring
  rw [hnorm]
  calc (Real.exp (-f (Φ v) / 4) * (1 / 4) * ‖fderiv ℝ (f ∘ Φ) v‖) ^ 4
      = Real.exp (-f (Φ v) / 4) ^ 4 / 256 * ‖fderiv ℝ (f ∘ Φ) v‖ ^ 4 := by ring
    _ = Real.exp (-f (Φ v)) / 256 * ‖fderiv ℝ (f ∘ Φ) v‖ ^ 4 := by rw [hexp]
    _ ≤ Real.exp (-f (Φ v)) / 256 * (P ^ 2 * normGradSqFun g f (Φ v) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = P ^ 2 / 256 * (normGradSqFun g f (Φ v) ^ 2 * Real.exp (-f (Φ v))) := by ring

end Derivative

end RicciFlow.Bamler.Structure
