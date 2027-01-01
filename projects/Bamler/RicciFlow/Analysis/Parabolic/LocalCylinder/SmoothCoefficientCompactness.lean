/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.CommonPDECompactness
import RicciFlow.Analysis.Calculus.Compactness.MixedJetUniformBounds

/-! # Common local compactness with smoothly converging coefficients -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {κ E ι : Type*} [Countable κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth convergence of coefficients supplies every finite coefficient bound
needed by the actual PDE compactness theorem. One common original subsequence
converges smoothly and solves the limiting equations on all smaller cylinders. -/
theorem exists_common_smooth_limits_of_smooth_coefficients
    (a a₁ b R r : κ → ℝ) (x₀ : κ → E)
    (haa : ∀ i, a i < a₁ i) (hab : ∀ i, a₁ i < b i)
    (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (U : κ → Set E) (hU : ∀ i, IsOpen (U i))
    (hball : ∀ i, closedBall (x₀ i) (R i) ⊆ U i)
    (e : OrthonormalBasis ι ℝ E) (u : κ → ℕ → ℝ → E → ℝ)
    (A : κ → ℕ → ℝ → E → Matrix ι ι ℝ) (Alim : κ → ℝ → E → Matrix ι ι ℝ)
    (drift : κ → ℕ → ℝ → E → E) (driftlim : κ → ℝ → E → E)
    (c : κ → ℕ → ℝ → E → ℝ) (clim : κ → ℝ → E → ℝ)
    (hu : ∀ i, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (u i n)) (Icc (a i) (b i) ×ˢ U i))
    (hA : ∀ i, ∀ᶠ n in atTop, ∀ j l,
      ContDiffOn ℝ ∞ (fun p : ℝ × E => A i n p.1 p.2 j l)
        (Icc (a i) (b i) ×ˢ ball (x₀ i) (R i)))
    (hB : ∀ i, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (drift i n))
        (Icc (a i) (b i) ×ˢ ball (x₀ i) (R i)))
    (hc : ∀ i, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (c i n))
        (Icc (a i) (b i) ×ˢ ball (x₀ i) (R i)))
    (hAsymm : ∀ i, ∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i),
      ∀ x ∈ ball (x₀ i) (R i), (A i n t x).IsHermitian)
    (helliptic : ∀ i, ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ ball (x₀ i) (R i), ∀ z : ι → ℝ,
        ell * (∑ j, z j ^ 2) ≤ ∑ j, ∑ l, A i n t x j l * z j * z l)
    (hbound : ∀ i, ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ closedBall (x₀ i) (R i), |u i n t x| ≤ M)
    (hPDE : ∀ i, ∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ ball (x₀ i) (R i),
      cylinderOperator (a i) (b i) e (A i n) (drift i n) (u i n) t x = c i n t x * u i n t x)
    (hAsmooth : ∀ i j l, ContDiffOn ℝ ∞ (fun p : ℝ × E => Alim i p.1 p.2 j l)
      (Icc (a i) (b i) ×ˢ U i))
    (hAjets : ∀ i j l q s, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => A i n t y j l)
          (Icc (a i) (b i)) p.1) p.2)
      (fun p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => Alim i t y j l)
          (Icc (a i) (b i)) p.1) p.2)
      atTop (Icc (a i) (b i) ×ˢ closedBall (x₀ i) (R i)))
    (hBsmooth : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (driftlim i)) (Icc (a i) (b i) ×ˢ U i))
    (hBjets : ∀ i q s, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => drift i n t y)
          (Icc (a i) (b i)) p.1) p.2)
      (fun p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => driftlim i t y)
          (Icc (a i) (b i)) p.1) p.2)
      atTop (Icc (a i) (b i) ×ˢ closedBall (x₀ i) (R i)))
    (hcsmooth : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (clim i)) (Icc (a i) (b i) ×ˢ U i))
    (hcjets : ∀ i q s, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => c i n t y)
          (Icc (a i) (b i)) p.1) p.2)
      (fun p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => clim i t y)
          (Icc (a i) (b i)) p.1) p.2)
      atTop (Icc (a i) (b i) ×ˢ closedBall (x₀ i) (R i))) :
    ∃ (φ : ℕ → ℕ) (v : κ → ℝ → E → ℝ), StrictMono φ ∧
      ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (v i))
          (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) ∧
        TendstoUniformlyOn (fun n => Function.uncurry (u i (φ n)))
          (Function.uncurry (v i)) atTop (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) ∧
        (∀ k m, TendstoUniformlyOn
          (fun n p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun s => u i (φ n) s y)
              (Icc (a₁ i) (b i)) p.1) p.2)
          (fun p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun s => v i s y)
              (Icc (a₁ i) (b i)) p.1) p.2)
          atTop (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i))) ∧
        ∀ t ∈ Icc (a₁ i) (b i), ∀ x ∈ ball (x₀ i) (r i),
          cylinderOperator (a₁ i) (b i) e (Alim i) (driftlim i) (v i) t x =
            clim i t x * v i t x := by
  open RicciFlow.Analysis.Calculus.Compactness in
  have hcoeff : ∀ i k m, ∃ K : ℝ≥0,
      (∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ ball (x₀ i) (R i),
        ∀ q ≤ k, ∀ s ≤ m + 2 * k, ∀ j l, ‖iteratedFDeriv ℝ s
          (fun y => iteratedDerivWithin q (fun t' => A i n t' y j l)
            (Icc (a i) (b i)) t) x‖ ≤ K) ∧
      (∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ ball (x₀ i) (R i),
        ∀ q ≤ k, ∀ s ≤ m + 2 * k, ‖iteratedFDeriv ℝ s
          (fun y => iteratedDerivWithin q (fun t' => drift i n t' y)
            (Icc (a i) (b i)) t) x‖ ≤ K) ∧
      (∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ ball (x₀ i) (R i),
        ∀ q ≤ k, ∀ s ≤ m + 2 * k, ‖iteratedFDeriv ℝ s
          (fun y => iteratedDerivWithin q (fun t' => c i n t' y)
            (Icc (a i) (b i)) t) x‖ ≤ K) := by
    intro i k m
    have hJ := uniqueDiffOn_Icc ((haa i).trans (hab i))
    obtain ⟨KA, hKA⟩ := exists_eventual_mixed_jet_rectangle_bound hJ isCompact_Icc
      (hU i) (isCompact_closedBall (x₀ i) (R i)) (hball i)
      (fun p : ι × ι => fun n t x => A i n t x p.1 p.2)
      (fun p : ι × ι => fun t x => Alim i t x p.1 p.2)
      (fun p => hAsmooth i p.1 p.2) (fun p => hAjets i p.1 p.2) k (m + 2 * k)
    obtain ⟨KB, hKB⟩ := exists_eventual_mixed_jet_rectangle_bound hJ isCompact_Icc
      (hU i) (isCompact_closedBall (x₀ i) (R i)) (hball i)
      (fun _ : Unit => drift i) (fun _ : Unit => driftlim i)
      (fun _ => hBsmooth i) (fun _ => hBjets i) k (m + 2 * k)
    obtain ⟨KC, hKC⟩ := exists_eventual_mixed_jet_rectangle_bound hJ isCompact_Icc
      (hU i) (isCompact_closedBall (x₀ i) (R i)) (hball i)
      (fun _ : Unit => c i) (fun _ : Unit => clim i)
      (fun _ => hcsmooth i) (fun _ => hcjets i) k (m + 2 * k)
    refine ⟨KA + KB + KC, ?_, ?_, ?_⟩
    · filter_upwards [hKA] with n hn
      intro t ht x hx q hq s hs j l
      exact (hn (j, l) q hq s hs t ht x (ball_subset_closedBall hx)).trans
        (by simp only [NNReal.coe_add]; linarith [KA.coe_nonneg, KB.coe_nonneg, KC.coe_nonneg])
    · filter_upwards [hKB] with n hn
      intro t ht x hx q hq s hs
      exact (hn () q hq s hs t ht x (ball_subset_closedBall hx)).trans
        (by simp only [NNReal.coe_add]; linarith [KA.coe_nonneg, KB.coe_nonneg, KC.coe_nonneg])
    · filter_upwards [hKC] with n hn
      intro t ht x hx q hq s hs
      exact (hn () q hq s hs t ht x (ball_subset_closedBall hx)).trans
        (by simp only [NNReal.coe_add]; linarith [KA.coe_nonneg, KB.coe_nonneg, KC.coe_nonneg])
  apply exists_common_smooth_limits_of_coordinate_pde a a₁ b R r x₀ haa hab hr hrR
    U hU hball e u A Alim drift driftlim c clim hu hA hB hc hAsymm helliptic
    hcoeff hbound hPDE
  · intro i t ht x hx j l
    have hlim := (hAjets i j l 0 0).tendsto_at (x := (t, x))
      ⟨Icc_subset_Icc (haa i).le le_rfl ht,
        ball_subset_closedBall (ball_subset_ball (hrR i).le hx)⟩
    simpa only [iteratedFDeriv_zero_apply, iteratedDerivWithin_zero] using
      hlim.eval (tendsto_const_nhds (x := fun _ : Fin 0 => (0 : E)))
  · intro i t ht x hx
    have hlim := (hBjets i 0 0).tendsto_at (x := (t, x))
      ⟨Icc_subset_Icc (haa i).le le_rfl ht,
        ball_subset_closedBall (ball_subset_ball (hrR i).le hx)⟩
    simpa only [iteratedFDeriv_zero_apply, iteratedDerivWithin_zero] using
      hlim.eval (tendsto_const_nhds (x := fun _ : Fin 0 => (0 : E)))
  · intro i t ht x hx
    have hlim := (hcjets i 0 0).tendsto_at (x := (t, x))
      ⟨Icc_subset_Icc (haa i).le le_rfl ht,
        ball_subset_closedBall (ball_subset_ball (hrR i).le hx)⟩
    simpa only [iteratedFDeriv_zero_apply, iteratedDerivWithin_zero] using
      hlim.eval (tendsto_const_nhds (x := fun _ : Fin 0 => (0 : E)))

end RicciFlow.Analysis.Parabolic.LocalCylinder
