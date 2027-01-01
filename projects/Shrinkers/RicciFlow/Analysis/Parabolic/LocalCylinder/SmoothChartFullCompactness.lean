/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartCompactness
import RicciFlow.Analysis.Calculus.Compactness.MixedToFullJetConvergence
import RicciFlow.Analysis.Calculus.Compactness.CanonicalSmoothConvergence

/-! # One global parabolic limit with all full spacetime jets -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter IsManifold
open RicciFlow.Geometry.Manifold
open scoped Topology ContDiff NNReal Manifold
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {M κ E ι : Type*} [Countable κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The common manifold PDE subsequence converges in every actual full
spacetime derivative on each closed coordinate cylinder, as well as in all
mixed derivatives, and has one smooth global limit solving the limiting PDE. -/
theorem exists_smooth_chart_full_parabolic_subsequence
    (f : ℕ → M → ℝ) (S : Set M)
    (chart : κ → OpenPartialHomeomorph M (ℝ × E))
    (hchart : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ × E) ∞ (chart i) (chart i).source)
    (a a₁ b R r : κ → ℝ) (x₀ : κ → E)
    (haa : ∀ i, a i < a₁ i) (hab : ∀ i, a₁ i < b i)
    (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (U : κ → Set E) (hU : ∀ i, IsOpen (U i))
    (hball : ∀ i, closedBall (x₀ i) (R i) ⊆ U i)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (chart i).source ∧
      chart i x ∈ Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i) ∧
      (chart i).source ∩ chart i ⁻¹' (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) ∈ 𝓝[S] x)
    (e : OrthonormalBasis ι ℝ E)
    (A : κ → ℕ → ℝ → E → Matrix ι ι ℝ) (Alim : κ → ℝ → E → Matrix ι ι ℝ)
    (drift : κ → ℕ → ℝ → E → E) (driftlim : κ → ℝ → E → E)
    (c : κ → ℕ → ℝ → E → ℝ) (clim : κ → ℝ → E → ℝ)
    (hu : ∀ i, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (fun t x => f n ((chart i).symm (t, x))))
        (Icc (a i) (b i) ×ˢ U i))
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
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ closedBall (x₀ i) (R i), |f n ((chart i).symm (t, x))| ≤ M)
    (hPDE : ∀ i, ∀ᶠ n in atTop, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ ball (x₀ i) (R i),
      cylinderOperator (a i) (b i) e (A i n) (drift i n)
        (fun t x => f n ((chart i).symm (t, x))) t x =
          c i n t x * f n ((chart i).symm (t, x)))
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
    (hBsmooth : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (driftlim i))
        (Icc (a i) (b i) ×ˢ U i))
    (hBjets : ∀ i q s, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => drift i n t y)
          (Icc (a i) (b i)) p.1) p.2)
      (fun p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => driftlim i t y)
          (Icc (a i) (b i)) p.1) p.2)
      atTop (Icc (a i) (b i) ×ˢ closedBall (x₀ i) (R i)))
    (hcsmooth : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (clim i))
        (Icc (a i) (b i) ×ˢ U i))
    (hcjets : ∀ i q s, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => c i n t y)
          (Icc (a i) (b i)) p.1) p.2)
      (fun p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => clim i t y)
          (Icc (a i) (b i)) p.1) p.2)
      atTop (Icc (a i) (b i) ×ˢ closedBall (x₀ i) (R i))) :
    ∃ (φ : ℕ → ℕ) (g : M → ℝ), StrictMono φ ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g S ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop S ∧
      (∀ K, K ⊆ S → IsCompact K →
        TendstoUniformlyOn (fun n => f (φ n)) g atTop K) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun p => g ((chart i).symm p))
          (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) ∧
        (∀ k m, TendstoUniformlyOn
          (fun n p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun t => f (φ n) ((chart i).symm (t, y)))
              (Icc (a₁ i) (b i)) p.1) p.2)
          (fun p => iteratedFDeriv ℝ m
            (fun y => iteratedDerivWithin k (fun t => g ((chart i).symm (t, y)))
              (Icc (a₁ i) (b i)) p.1) p.2)
          atTop (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i))) ∧
        (∀ q, TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ q (fun p => f (φ n) ((chart i).symm p))
            (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)))
          (iteratedFDerivWithin ℝ q (fun p => g ((chart i).symm p))
            (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)))
          atTop (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i))) ∧
        DifferentialGeometry.CheegerGromovCompactness.MapCInfConvergenceOnCompacts
          (interior (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)))
          (fun n p => f (φ n) ((chart i).symm p)) (fun p => g ((chart i).symm p)) ∧
        ∀ t ∈ Icc (a₁ i) (b i), ∀ x ∈ ball (x₀ i) (r i),
          cylinderOperator (a₁ i) (b i) e (Alim i) (driftlim i)
            (fun s y => g ((chart i).symm (s, y))) t x =
              clim i t x * g ((chart i).symm (t, x))) ∧
      ((∀ i, ∀ᶠ n in atTop, ∀ p ∈ Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i),
        0 ≤ f n ((chart i).symm p)) → ∀ x ∈ S, 0 ≤ g x) := by
  obtain ⟨φ, g, hφ, hgsmooth, hlocal, hcompact, hpatch, hpos⟩ :=
    exists_smooth_chart_parabolic_subsequence f S chart hchart
      a a₁ b R r x₀ haa hab hr hrR U hU hball hcover e A Alim drift driftlim c clim
      hu hA hB hc hAsymm helliptic hbound hPDE hAsmooth hAjets hBsmooth hBjets hcsmooth hcjets
  refine ⟨φ, g, hφ, hgsmooth, hlocal, hcompact, ?_, hpos⟩
  intro i
  have hsub : Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i) ⊆ Icc (a i) (b i) ×ˢ U i := by
    intro p hp
    exact ⟨Icc_subset_Icc (haa i).le le_rfl hp.1,
      hball i (closedBall_subset_closedBall (hrR i).le (ball_subset_closedBall hp.2))⟩
  have hf' : ∀ᶠ n in atTop, ContDiffOn ℝ ∞
      (Function.uncurry (fun t x => f (φ n) ((chart i).symm (t, x))))
      (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) :=
    (hφ.tendsto_atTop.eventually (hu i)).mono (fun _ hn => hn.mono hsub)
  have hfull (q : ℕ) : TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ q (fun p => f (φ n) ((chart i).symm p))
        (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)))
      (iteratedFDerivWithin ℝ q (fun p => g ((chart i).symm p))
        (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)))
      atTop (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) := by
    exact RicciFlow.Analysis.Calculus.Compactness.tendstoUniformlyOn_full_jets_of_mixed_jets
      (uniqueDiffOn_Icc (hab i)) (by rw [closure_interior_Icc (hab i).ne]) isOpen_ball
      (fun n t x => f (φ n) ((chart i).symm (t, x)))
      (fun t x => g ((chart i).symm (t, x))) hf'
      (by simpa only [Function.uncurry_def] using (hpatch i).1) (hpatch i).2.1 q
  refine ⟨(hpatch i).1, (hpatch i).2.1, hfull, ?_, (hpatch i).2.2⟩
  exact RicciFlow.Analysis.Calculus.Compactness.mapCInfConvergenceOnCompacts_interior_of_within_jets
    (Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i))
    (fun n p => f (φ n) ((chart i).symm p)) (fun p => g ((chart i).symm p))
    (by simpa only [Function.uncurry_def] using hf') (hpatch i).1 hfull


end RicciFlow.Analysis.Parabolic.LocalCylinder
