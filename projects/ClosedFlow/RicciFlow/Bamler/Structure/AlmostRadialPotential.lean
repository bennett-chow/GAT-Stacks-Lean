/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity

/-! # The canonical almost-radial potential

Bamler III, arXiv:2009.03243v2, `eq_def_almost_radial`: the actual kernel
potential and scale-r² Nash entropy anchor, with the given splitting coordinates.
These are construction and regularity identities; quantitative almost-radial
estimates require additional selfsimilarity, staticity and splitting hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual function q=4τ(f-W)-Σyᵢ², with its prescribed Nash entropy W. -/
def almostRadialPotential (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T r : ℝ) (z : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  4 * (T - t) * (kernelPotential g K t T z x - pointedNashEntropy g K (T - r ^ 2) T z) -
    ∑ i : Fin k, y i t x ^ 2

/-- Joint smoothness on any original coordinate time domain before the pole;
no extension of the coordinates to a larger time interval is assumed. -/
theorem almostRadialPotential_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b)
    {U : Set ℝ} (hU : U ⊆ Ico a T) {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i)) (U ×ˢ univ))
    (r : ℝ) (z : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (almostRadialPotential g K T r z y)) (U ×ˢ univ) := by
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono (prod_mono hU Subset.rfl)
  have hτ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => (4 : ℝ) * (T - p.1)) (U ×ˢ univ) :=
    contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst)
  exact (hτ.mul (hf.sub contMDiffOn_const)).sub
    (contMDiffOn_finsetSum fun i _ => (hy i).pow 2)

/-- The exact spatial gradient of the prescribed almost-radial function. -/
theorem almostRadialPotential_gradient
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (z x : M) :
    gradientFun (g t) (almostRadialPotential g K T r z y t) x =
      (4 * (T - t)) • gradientFun (g t) (kernelPotential g K t T z) x -
        (2 : ℝ) • ∑ i : Fin k, y i t x • gradientFun (g t) (y i t) x := by
  have hf := kernelPotential_contMDiff hK ht.1 ht.2 hTb z
  have hsum : ContMDiff I 𝓘(ℝ) ∞ (fun w => ∑ i : Fin k, y i t w ^ 2) :=
    contMDiff_finsetSum fun i _ => (hy i).pow 2
  have hfirst : ContMDiff I 𝓘(ℝ) ∞ (fun w => 4 * (T - t) *
      (kernelPotential g K t T z w - pointedNashEntropy g K (T - r ^ 2) T z)) :=
    contMDiff_const.mul (hf.sub contMDiff_const)
  unfold almostRadialPotential
  rw [gradientFun_sub (g t) (hfirst.mdifferentiableAt (by simp))
    (hsum.mdifferentiableAt (by simp))]
  have hscale := gradientFun_const_smul (g t) (4 * (T - t))
    ((hf.sub (contMDiff_const (c := pointedNashEntropy g K (T - r ^ 2) T z))).mdifferentiableAt
      (by simp) (x := x))
  simp only [Pi.smul_def, smul_eq_mul] at hscale
  rw [hscale, gradientFun_sub (g t) (hf.mdifferentiableAt (by simp))
    (mdifferentiableAt_const (c := pointedNashEntropy g K (T - r ^ 2) T z)),
    gradientFun_const, sub_zero]
  congr 1
  have hsumfun : (fun w => ∑ i : Fin k, y i t w ^ 2) =
      ∑ i : Fin k, (fun w => y i t w ^ 2) := by ext w; simp
  rw [hsumfun, gradientFun_sum (g t) Finset.univ
    (fun i _ => ((hy i).pow 2).mdifferentiableAt (by simp)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradientFun_pow (g t) 1 ((hy i).mdifferentiableAt (by simp))]
  simp [smul_smul]

end RicciFlow.Bamler.Structure
