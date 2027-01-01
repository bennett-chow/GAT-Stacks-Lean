/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! The actual positive square root of a scalar heat-kernel row and its
smooth reciprocal, used to identify weighted and unweighted L² energies. -/

noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

/-- The smooth positive square root of the actual scalar-kernel density. -/
def kernelSqrtDensity (x : M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => Real.sqrt (K x t y s), by
    have hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) :=
      (hK.smooth.contMDiff_spatial has hst htb).comp
        (contMDiff_const.prodMk contMDiff_id (I := I))
    intro y
    exact (Real.contDiffAt_sqrt (hK.positive s t has hst htb x y).ne').contMDiffAt.comp
      y hk.contMDiffAt⟩

/-- The reciprocal square root is smooth because the kernel is strictly positive. -/
def kernelInvSqrtDensity (x : M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => (Real.sqrt (K x t y s))⁻¹,
    (kernelSqrtDensity hK has hst htb x).contMDiff.inv₀
      (fun y => (Real.sqrt_pos.mpr (hK.positive s t has hst htb x y)).ne')⟩

/-- The square root retains exactly the prescribed kernel density. -/
theorem kernelSqrtDensity_sq (x y : M) :
    kernelSqrtDensity hK has hst htb x y ^ 2 = K x t y s :=
  Real.sq_sqrt (hK.positive s t has hst htb x y).le

/-- The two smooth normalizing factors are pointwise reciprocal. -/
theorem kernelSqrtDensity_mul_inv (x y : M) :
    kernelSqrtDensity hK has hst htb x y * kernelInvSqrtDensity hK has hst htb x y = 1 :=
  mul_inv_cancel₀ (Real.sqrt_pos.mpr (hK.positive s t has hst htb x y)).ne'

/-- Multiplying the squared reciprocal by the density removes the weight. -/
theorem kernel_mul_invSqrtDensity_sq (x y : M) :
    K x t y s * kernelInvSqrtDensity hK has hst htb x y ^ 2 = 1 := by
  rw [← kernelSqrtDensity_sq hK has hst htb x y, ← mul_pow,
    kernelSqrtDensity_mul_inv, one_pow]

end RicciFlow.Analysis.Heat.Evolving
