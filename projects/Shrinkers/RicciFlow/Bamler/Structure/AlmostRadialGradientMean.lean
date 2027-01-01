/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Bamler.Entropy.KernelPotentialGreen

/-! # Exact mean of the actual almost-radial gradient energy

The canonical gradient identity and kernel Green identity give the first
mean computation in Bamler III `eq_nabq_8nk`. The Nash anchor is spatially
constant, so the identity holds for every real radius parameter.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual mean squared gradient is a Laplacian mean minus the finite
coordinate-weighted radial pairings. No splitting or smallness is assumed. -/
theorem almostRadialPotential_gradient_energy_mean_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (p : M) :
    let q := almostRadialPotential g K T r p y t
    let ν := conjugateKernelMeasure g K T p t
    (∫ x, normGradSqFun (g t) q x ∂ν) =
      4 * (T - t) * (∫ x, laplacian (LeviCivita (g t)) (g t) q x ∂ν) -
        2 * ∑ i : Fin k, ∫ x, y i t x *
          (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) (y i t) x) ∂ν := by
  classical
  dsimp only
  let q := almostRadialPotential g K T r p y t
  let f := kernelPotential g K t T p
  let ν := conjugateKernelMeasure g K T p t
  let A := fun x => (g t).inner x (gradientFun (g t) f x) (gradientFun (g t) q x)
  let B := fun (i : Fin k) x =>
    y i t x * (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) (y i t) x)
  let := hK.isProbabilityMeasure_conjugate ht.1 ht.2.le hTb p
  have hf := kernelPotential_contMDiff hK ht.1 ht.2 hTb p
  have hq : ContMDiff I 𝓘(ℝ) ∞ q := by
    exact (contMDiff_const.mul (hf.sub contMDiff_const)).sub
      (contMDiff_finsetSum fun i _ => (hy i).pow 2)
  have hpair {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
      Continuous (fun x => (g t).inner x (gradientFun (g t) u x) (gradientFun (g t) v x)) :=
    (contMDiff_g_inner_of_smooth_sections (g t) (gradG (g t) ⟨u, hu⟩)
      (gradG (g t) ⟨v, hv⟩)).continuous
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAi : Integrable A ν := hi (hpair hf hq)
  have hBi (i : Fin k) : Integrable (B i) ν := hi ((hy i).continuous.mul (hpair hq (hy i)))
  have hsum : Integrable (fun x => ∑ i, B i x) ν :=
    integrable_finsetSum Finset.univ (fun i _ => hBi i)
  have he (x : M) : normGradSqFun (g t) q x =
      (4 * (T - t)) * A x - 2 * ∑ i, B i x := by
    have hh := congrArg (fun v : TangentSpace I x =>
      (g t).inner x (gradientFun (g t) q x) v)
      (almostRadialPotential_gradient hK hTb ht hy r p x)
    simp only [map_sub, map_smul, map_sum, smul_eq_mul] at hh
    rw [(g t).symm x (gradientFun (g t) q x) (gradientFun (g t) f x)] at hh
    exact hh
  have hgreen := integral_laplacian_eq_integral_gradient_kernelPotential hK ht.1 ht.2 hTb p hq
  calc
    (∫ x, normGradSqFun (g t) q x ∂ν) = ∫ x, (4 * (T - t)) * A x - 2 * ∑ i, B i x ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = (4 * (T - t)) * (∫ x, A x ∂ν) - 2 * ∑ i, ∫ x, B i x ∂ν := by
      rw [integral_sub (hAi.const_mul _) (hsum.const_mul _), integral_const_mul,
        integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hBi i)]
    _ = _ := by rw [← hgreen]

end RicciFlow.Bamler.Structure
