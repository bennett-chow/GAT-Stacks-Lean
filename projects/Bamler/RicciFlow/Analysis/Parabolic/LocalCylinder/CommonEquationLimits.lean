/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothCylinders
import RicciFlow.Analysis.Parabolic.LocalCylinder.MixedJetEquationLimit

/-! # Common smooth coordinate-equation limits from local actual jet bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus.Compactness
variable {κ E ι : Type*} [Countable κ] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One original subsequence yields smooth solutions of the limiting coordinate
equations on every cylinder interior, from eventual local bounds of the actual
mixed jets. All convergence and PDE assertions refer to the same limit fields. -/
theorem exists_common_equation_limits_of_jet_bounds
    (a b : κ → ℝ) (hab : ∀ i, a i < b i) (U V : κ → Set E)
    (hU : ∀ i, IsOpen (U i)) (hconvV : ∀ i, Convex ℝ (V i))
    (hcompactV : ∀ i, IsCompact (V i)) (hVU : ∀ i, V i ⊆ U i)
    (e : ι → E) (f : κ → ℕ → ℝ → E → ℝ)
    (A : κ → ℕ → ℝ → E → Matrix ι ι ℝ) (Alim : κ → ℝ → E → Matrix ι ι ℝ)
    (drift : κ → ℕ → ℝ → E → E) (driftlim : κ → ℝ → E → E)
    (c : κ → ℕ → ℝ → E → ℝ) (clim : κ → ℝ → E → ℝ)
    (hf : ∀ i, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (f i n)) (Icc (a i) (b i) ×ˢ U i))
    (hbound : ∀ i k m, ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ V i, ‖iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f i n s y) (Icc (a i) (b i)) t) x‖ ≤ C)
    (hA : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ interior (V i), ∀ j l,
      Tendsto (fun n => A i n t x j l) atTop (𝓝 (Alim i t x j l)))
    (hB : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ interior (V i),
      Tendsto (fun n => drift i n t x) atTop (𝓝 (driftlim i t x)))
    (hc : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ interior (V i),
      Tendsto (fun n => c i n t x) atTop (𝓝 (clim i t x)))
    (hPDE : ∀ i, ∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ interior (V i),
      cylinderOperator (a i) (b i) e (A i n) (drift i n) (f i n) t x = c i n t x * f i n t x) :
    ∃ (φ : ℕ → ℕ) (u : κ → ℝ → E → ℝ), StrictMono φ ∧
      ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (u i)) (Icc (a i) (b i) ×ˢ interior (V i)) ∧
        TendstoUniformlyOn (fun n => Function.uncurry (f i (φ n)))
          (Function.uncurry (u i)) atTop (Icc (a i) (b i) ×ˢ interior (V i)) ∧
        (∀ k m, TendstoUniformlyOn
          (fun n p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun s => f i (φ n) s y)
              (Icc (a i) (b i)) p.1) p.2)
          (fun p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun s => u i s y)
              (Icc (a i) (b i)) p.1) p.2)
          atTop (Icc (a i) (b i) ×ˢ interior (V i))) ∧
        ∀ t ∈ Icc (a i) (b i), ∀ x ∈ interior (V i),
          cylinderOperator (a i) (b i) e (Alim i) (driftlim i) (u i) t x =
            clim i t x * u i t x := by
  obtain ⟨φ, u, hφ, hu⟩ := exists_common_smooth_cylinder_limits a b hab U V hU
    hconvV hcompactV hVU f hf hbound
  refine ⟨φ, u, hφ, ?_⟩
  intro i
  refine ⟨(hu i).1, (hu i).2.1, (hu i).2.2, ?_⟩
  intro t ht x hx
  apply cylinder_equation_of_mixed_jet_limits (a i) (b i) e t x
    (fun n => A i (φ n)) (Alim i) (fun n => drift i (φ n)) (driftlim i)
    (fun n => c i (φ n)) (clim i) (fun n => f i (φ n)) (u i)
  · intro j l
    exact (hA i t ht x hx j l).comp hφ.tendsto_atTop
  · exact (hB i t ht x hx).comp hφ.tendsto_atTop
  · exact (hc i t ht x hx).comp hφ.tendsto_atTop
  · intro k m
    exact ((hu i).2.2 k m).tendsto_at (x := (t, x)) ⟨ht, hx⟩
  · exact (hφ.tendsto_atTop.eventually (hPDE i)).mono (fun _ hn => hn t ht x hx)

end RicciFlow.Analysis.Parabolic.LocalCylinder
