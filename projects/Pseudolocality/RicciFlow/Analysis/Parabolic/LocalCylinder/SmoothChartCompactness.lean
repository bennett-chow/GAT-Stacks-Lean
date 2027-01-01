/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothCoefficientCompactness
import RicciFlow.Analysis.Parabolic.LocalCylinder.GluedEquationLimits
import RicciFlow.Geometry.Manifold.SmoothnessFromSmoothCharts
import RicciFlow.Geometry.Manifold.CoordinateLimitConvergence

/-! # One global parabolic limit in the original manifold model -/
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

/-- Actual uniformly parabolic equations with smoothly convergent coefficients
and local scalar bounds yield one globally defined smooth limit in its original manifold
model, covered by countably many genuinely smooth coordinate cylinders. Every local mixed jet
and equation belongs to that same limit; the closed top times are retained. -/
theorem exists_smooth_chart_parabolic_subsequence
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
        ∀ t ∈ Icc (a₁ i) (b i), ∀ x ∈ ball (x₀ i) (r i),
          cylinderOperator (a₁ i) (b i) e (Alim i) (driftlim i)
            (fun s y => g ((chart i).symm (s, y))) t x =
              clim i t x * g ((chart i).symm (t, x))) ∧
      ((∀ i, ∀ᶠ n in atTop, ∀ p ∈ Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i),
        0 ≤ f n ((chart i).symm p)) → ∀ x ∈ S, 0 ≤ g x) := by
  let u : κ → ℕ → ℝ → E → ℝ := fun i n t x => f n ((chart i).symm (t, x))
  obtain ⟨φ, v, hφ, hv⟩ := exists_common_smooth_limits_of_smooth_coefficients
    a a₁ b R r x₀ haa hab hr hrR U hU hball e u A Alim drift driftlim c clim
    hu hA hB hc hAsymm helliptic hbound hPDE hAsmooth hAjets hBsmooth hBjets hcsmooth hcjets
  obtain ⟨g, hg⟩ := exists_glued_smooth_equation_limit (fun n => f (φ n))
    (fun i => (chart i).symm) a₁ b (fun i => ball (x₀ i) (r i)) (fun _ => isOpen_ball)
    v e Alim driftlim clim (fun i => (hv i).1)
    (fun i => by simpa only [u, Function.uncurry_def] using (hv i).2.1)
    (fun i => (hv i).2.2.1) (fun i => (hv i).2.2.2)
  have hlocal := tendstoLocallyUniformlyOn_of_coordinate_neighborhood_cover
    (fun n => f (φ n)) g atTop S chart
    (fun i => Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) hcover (fun i => (hg i).2.2.1)
  refine ⟨φ, g, hφ, ?_, hlocal, ?_, ?_, ?_⟩
  · exact RicciFlow.Geometry.Manifold.contMDiffOn_of_smooth_coordinate_cover
      g S chart (fun i => Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) hchart hcover
      (fun i => (hg i).2.1)
  · intro K hKS hK
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hlocal.mono hKS)
  · intro i
    exact ⟨(hg i).2.1, (hg i).2.2.2.1, (hg i).2.2.2.2⟩
  · intro hpos x hx
    obtain ⟨i, hsource, hmem, _⟩ := hcover x hx
    have hp := RicciFlow.Analysis.Calculus.Compactness.nonnegative_of_local_uniform_limits
      (fun n => f (φ n)) (fun i => (chart i).symm)
      (fun i => Icc (a₁ i) (b i) ×ˢ ball (x₀ i) (r i)) g
      (fun i => (hg i).2.2.1) (fun i => hφ.tendsto_atTop.eventually (hpos i))
    exact hp x (mem_iUnion.mpr ⟨i, chart i x, hmem, (chart i).left_inv hsource⟩)

end RicciFlow.Analysis.Parabolic.LocalCylinder
