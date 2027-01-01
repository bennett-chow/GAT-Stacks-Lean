/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TruncatedHeatApproximation
import RicciFlow.Analysis.Heat.Evolving.GradientPairingPerturbation
import RicciFlow.Analysis.Heat.Evolving.MomentApproximation

/-! # Gram estimates for the actual truncated heat-coordinate family

The same scalar cutoff is used for every coordinate. The estimate has
no dependence on the cardinality of the coordinate family.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual heat evolutions of a family's truncated initial data
have controlled Gram defects. Separate heat and gradient budgets retain
their correct scaling, and no Ricci equation is needed once the original
square-moment bounds are supplied. -/
theorem truncated_kernelEvolution_gram_error_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T Z C ρ δ B : ℝ} {k : ℕ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i)) (Icc s d ×ˢ univ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hbound : ∀ x, |φ x| ≤ Z) (hd : ∀ x, deriv φ x ∈ Icc (0 : ℝ) 1)
    (hinner : ∀ x, |x| < Z / 2 → deriv φ x = 1)
    (hsecond : ∀ x, |deriv (deriv φ) x| ≤ C / Z)
    (hsecond_inner : ∀ x, |x| < Z / 2 → deriv (deriv φ) x = 0)
    (hheat : ∀ i, (∫ t in s..d, ∫ x,
      |derivWithin (fun r => y i r x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (y i t) x| ∂conjugateKernelMeasure g K T p t) ≤ ρ)
    (hgram : ∀ i j, (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t) ≤ δ)
    (hmoment : ∀ i, (∫ t in s..d, ∫ x, y i t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ B) (i j : Fin k) :
    let v := fun m => kernelEvolution g K s (fun x => φ (y m s x))
    let η := 4 * Z * ρ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
    (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (v i t) x) (gradientFun (g t) (v j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t) ≤
      δ + 2 * Real.sqrt η * Real.sqrt (d - s + δ) + η := by
  dsimp only
  let v := fun m => kernelEvolution g K s (fun x => φ (y m s x))
  let η := 4 * Z * ρ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
  have hdiag (m : Fin k) : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (y m t) x - 1|
      ∂conjugateKernelMeasure g K T p t) ≤ δ := by
    have hh := hgram m m
    have he : (if m = m then (1 : ℝ) else 0) = 1 := by simp
    rw [he] at hh
    exact hh
  have hvs (m : Fin k) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (v m)) (Icc s d ×ˢ univ) := by
    have hys : ContMDiff I 𝓘(ℝ) ∞ (y m s) :=
      contMDiffOn_univ.mp ((hy m).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨⟨le_rfl, hsd⟩, mem_univ _⟩))
    have hini : ContMDiff I 𝓘(ℝ) ∞ (fun x => φ (y m s x)) := hφ.contMDiff.comp hys
    exact (hK.smoothInitial s ⟨has, hsd.trans_lt (hdT.trans_le hTb)⟩ _ hini).mono
      (prod_mono (Icc_subset_Icc le_rfl (hdT.le.trans hTb)) Subset.rfl)
  have herr (m : Fin k) : (∫ t in s..d, ∫ x,
      normGradSqFun (g t) (fun x => v m t x - y m t x) x
        ∂conjugateKernelMeasure g K T p t) ≤ η :=
    truncated_kernelEvolution_gradient_error_le hK hg has hsd hdT hTb p (y m) (hy m)
      hφ hZ hC hbound hd hinner hsecond hsecond_inner (hheat m) (hdiag m) (hmoment m)
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have henergy (m : Fin k) : (∫ t in s..d, ∫ x, normGradSqFun (g t) (y m t) x
      ∂conjugateKernelMeasure g K T p t) ≤ d - s + δ := by
    have hh := abs_moving_integral_sub_const_mul_length_le hK hg has hsd hdT hTb p
      (fun t x => normGradSqFun (g t) (y m t) x)
      (gradient_norm_sq_continuousOn_family g hmetric (y m) (hy m)) 1
    simp only [one_mul] at hh
    have hb := (le_abs_self _).trans (hh.trans (hdiag m))
    linarith only [hb]
  exact integral_gradient_pairing_defect_le_of_approximation hK hg has hsd hdT hTb p
    (y i) (y j) (v i) (v j) (hy i) (hy j) (hvs i) (hvs j) (if i = j then 1 else 0)
    (hgram i j) (henergy i) (henergy j) (herr i) (herr j)

end RicciFlow.Bamler.Structure
