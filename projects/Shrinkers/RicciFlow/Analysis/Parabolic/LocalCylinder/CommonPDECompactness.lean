/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.CommonEquationLimits
import RicciFlow.Analysis.Parabolic.LocalCylinder.EventualJetBounds

/-! # Common local smooth compactness from the actual PDE and scalar bounds -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {κ E ι : Type*} [Countable κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On countably many nested coordinate cylinders, the actual parabolic PDE,
local scalar supremum bounds, uniform ellipticity and finite coefficient-jet
bounds produce one common smooth subsequence solving the limiting equations.
Higher solution-jet bounds are conclusions of Bernstein, not caller hypotheses. -/
theorem exists_common_smooth_limits_of_coordinate_pde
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
    (hcoeff : ∀ i k m, ∃ K : ℝ≥0,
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
            (Icc (a i) (b i)) t) x‖ ≤ K))
    (hbound : ∀ i, ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ closedBall (x₀ i) (R i), |u i n t x| ≤ M)
    (hPDE : ∀ i, ∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ ball (x₀ i) (R i),
      cylinderOperator (a i) (b i) e (A i n) (drift i n) (u i n) t x = c i n t x * u i n t x)
    (hAlim : ∀ i, ∀ t ∈ Icc (a₁ i) (b i), ∀ x ∈ ball (x₀ i) (r i), ∀ j l,
      Tendsto (fun n => A i n t x j l) atTop (𝓝 (Alim i t x j l)))
    (hBlim : ∀ i, ∀ t ∈ Icc (a₁ i) (b i), ∀ x ∈ ball (x₀ i) (r i),
      Tendsto (fun n => drift i n t x) atTop (𝓝 (driftlim i t x)))
    (hclim : ∀ i, ∀ t ∈ Icc (a₁ i) (b i), ∀ x ∈ ball (x₀ i) (r i),
      Tendsto (fun n => c i n t x) atTop (𝓝 (clim i t x))) :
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
  have htimeSub (i : κ) : Icc (a₁ i) (b i) ⊆ Icc (a i) (b i) :=
    Icc_subset_Icc (haa i).le le_rfl
  have hsmall (i : κ) : closedBall (x₀ i) (r i) ⊆ U i :=
    (closedBall_subset_closedBall (hrR i).le).trans (hball i)
  have hint (i : κ) : interior (closedBall (x₀ i) (r i)) = ball (x₀ i) (r i) :=
    interior_closedBall (x₀ i) (hr i).ne'
  have hinner (i : κ) : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (u i n)) (Icc (a₁ i) (b i) ×ˢ U i) :=
    (hu i).mono (fun _ hn => hn.mono (prod_mono (htimeSub i) Subset.rfl))
  have hjets (i : κ) (k m : ℕ) : ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a₁ i) (b i), ∀ x ∈ closedBall (x₀ i) (r i),
        ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
          (fun s => u i n s y) (Icc (a₁ i) (b i)) t) x‖ ≤ C := by
    obtain ⟨ell, hell, he⟩ := helliptic i
    obtain ⟨M, hM⟩ := hbound i
    obtain ⟨K, hAK, hBK, hcK⟩ := hcoeff i k m
    exact exists_eventual_inner_mixed_jet_bound (haa i) (hab i) (hrR i) hell
      K.coe_nonneg M.coe_nonneg (x₀ i) (hU i) (hball i) e (A i) (drift i) (c i)
      (u i) k m (hu i) (hA i) (hB i) (hc i) (hAsymm i) he hAK hBK hcK (hPDE i) hM
  have hequation (i : κ) : ∀ᶠ n in atTop, ∀ t ∈ Icc (a₁ i) (b i),
      ∀ x ∈ interior (closedBall (x₀ i) (r i)),
        cylinderOperator (a₁ i) (b i) e (A i n) (drift i n) (u i n) t x =
          c i n t x * u i n t x := by
    filter_upwards [hu i, hPDE i] with n hun hPn
    intro t ht x hx
    have hxU := hsmall i (interior_subset hx)
    have hdt := (hun.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hxU⟩)).differentiableOn (by simp) t (htimeSub i ht)
    rw [cylinderOperator_time_restrict (hab i) (htimeSub i) ht e (A i n)
      (drift i n) (u i n) x hdt]
    exact hPn t (htimeSub i ht) x
      (ball_subset_ball (hrR i).le (by rwa [hint i] at hx))
  have hresult := exists_common_equation_limits_of_jet_bounds a₁ b hab U
    (fun i => closedBall (x₀ i) (r i)) hU (fun i => convex_closedBall (x₀ i) (r i))
    (fun i => isCompact_closedBall (x₀ i) (r i)) hsmall e u A Alim drift driftlim c clim
    hinner hjets
    (fun i t ht x hx => hAlim i t ht x (by rwa [hint i] at hx))
    (fun i t ht x hx => hBlim i t ht x (by rwa [hint i] at hx))
    (fun i t ht x hx => hclim i t ht x (by rwa [hint i] at hx)) hequation
  simpa only [hint] using hresult

end RicciFlow.Analysis.Parabolic.LocalCylinder
