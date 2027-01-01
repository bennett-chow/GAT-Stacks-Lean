/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairing
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Bamler.Entropy.KernelPotentialGreen

/-! # Exact kernel mean of an almost-radial coordinate pairing

The actual kernel Green identity and the original coordinate mean zero
remove the potential gradient and linear coordinate terms. This is the
unlabelled mean computation preceding III `eq_nabyi_nabq_naby`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual radial-coordinate pairing mean is a Laplacian mean minus
coordinate-weighted Gram errors. Both original closed-band faces are allowed. -/
theorem IsStrongSplittingMap.almostRadial_gradient_pairing_mean_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T δ r t : ℝ}
    {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T δ r z y) (hK : IsEvolvingHeatKernel g a b K)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hδ : 0 < δ) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r)) (i : Fin k) :
    (∫ x, (g t).inner x (gradientFun (g t) (almostRadialPotential g K T r z y t) x)
      (gradientFun (g t) (y i t) x) ∂conjugateKernelMeasure g K T z t) =
      4 * (T - t) * (∫ x, laplacian (LeviCivita (g t)) (g t) (y i t) x
        ∂conjugateKernelMeasure g K T z t) -
      2 * ∑ j : Fin k, ∫ x, y j t x *
        ((g t).inner x (gradientFun (g t) (y j t) x) (gradientFun (g t) (y i t) x) -
          if j = i then 1 else 0) ∂conjugateKernelMeasure g K T z t := by
  classical
  let ν := conjugateKernelMeasure g K T z t
  let f := kernelPotential g K t T z
  let A := fun x => (g t).inner x (gradientFun (g t) f x) (gradientFun (g t) (y i t) x)
  let B := fun (j : Fin k) x => y j t x *
    ((g t).inner x (gradientFun (g t) (y j t) x) (gradientFun (g t) (y i t) x) -
      if j = i then 1 else 0)
  have htT : t < T := ht.2.trans_lt (sub_lt_self T (mul_pos hδ (sq_pos_of_pos hr)))
  have hat : a ≤ t := ha.trans ht.1
  let := hK.isProbabilityMeasure_conjugate hat htT.le hTb z
  have hys (j : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y j t) := contMDiffOn_univ.mp
    ((hy.smooth j).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hf := kernelPotential_contMDiff hK hat htT hTb z
  have hpair {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
      Continuous (fun x => (g t).inner x (gradientFun (g t) u x) (gradientFun (g t) v x)) :=
    (contMDiff_g_inner_of_smooth_sections (g t) (gradG (g t) ⟨u, hu⟩)
      (gradG (g t) ⟨v, hv⟩)).continuous
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAi : Integrable A ν := hi (hpair hf (hys i))
  have hBi (j : Fin k) : Integrable (B j) ν :=
    hi ((hys j).continuous.mul ((hpair (hys j) (hys i)).sub continuous_const))
  have hyi := hi (hys i).continuous
  have he : (∫ x, (g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r z y t) x)
      (gradientFun (g t) (y i t) x) ∂ν) =
      ∫ x, (4 * (T - t)) * A x - 2 * y i t x - 2 * ∑ j, B j x ∂ν := by
    apply integral_congr_ae
    filter_upwards with x
    exact almostRadialPotential_gradient_pairing_eq hK hTb ⟨hat, htT⟩ hys r z x i
  have hsum : Integrable (fun x => ∑ j, B j x) ν := integrable_finsetSum Finset.univ
    (fun j _ => hBi j)
  have hiA := hAi.const_mul (4 * (T - t))
  have hiY := hyi.const_mul 2
  have hiB := hsum.const_mul 2
  have hsub := integral_sub (hiA.sub hiY) hiB
  simp only [Pi.sub_apply] at hsub
  rw [integral_sub hiA hiY] at hsub
  simp only [integral_const_mul] at hsub
  rw [he, hsub, integral_finsetSum Finset.univ (fun j _ => hBi j)]
  have hm : (∫ x, y i t x ∂ν) = 0 := hy.mean i t ht
  rw [hm, mul_zero, sub_zero]
  have hgreen := integral_laplacian_eq_integral_gradient_kernelPotential hK hat htT hTb z (hys i)
  rw [← hgreen]

end RicciFlow.Bamler.Structure
