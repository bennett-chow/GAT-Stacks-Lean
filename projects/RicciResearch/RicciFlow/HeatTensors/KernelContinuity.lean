/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPoissonInverse
import RicciFlow.Geometry.Operator.WeightedDivergence

/-! # Density flux and the continuity equation along source curves

The times and target volume are fixed. Differentiation here is only in the
source point, so the equation has no volume-variation or scalar-curvature term.
-/

noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

include hK has hst htb in
omit [I.Boundaryless] in
/-- The logarithmic score is the actual source derivative divided by the density. -/
theorem kernelScore_eq_derivative_div_density (x : M) (v : TangentSpace I x) (y : M) :
    kernelScore K t s x v y = (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t y s) x v) /
      K x t y s := by
  have hd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => K z t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const (I := I))
  have hl := (Real.hasDerivAt_log (hK.positive s t has hst htb x y).ne').hasFDerivAt
  have hh := hl.hasMFDerivAt.comp x (hd.mdifferentiableAt (by simp)).hasMFDerivAt
  have he := congrArg (fun L => L v) hh.mfderiv
  change kernelScore K t s x v y =
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t y s) x v) * (K x t y s)⁻¹ at he
  exact he.trans (div_eq_mul_inv
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t y s) x v) (K x t y s)).symm

/-- The weighted gradient is an actual smooth tangent field with density `K`. -/
def kernelWeightedGradient (x : M) (u : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  smoothSmul (kernelDensity hK has hst htb x)
    (kernelDensity hK has hst htb x).contMDiff (gradG (g s) u)

/-- Evaluation of the density flux uses the earlier-metric gradient. -/
theorem kernelWeightedGradient_apply (x : M) (u : C^∞⟮I, M; ℝ⟯) (y : M) :
    kernelWeightedGradient hK has hst htb x u y = K x t y s • gradFun (g s) u y := by
  change K x t y s • gradG (g s) u y = _
  rw [grad_g_apply]

/-- The heat-weighted operator has its prescribed pointwise divergence form. -/
theorem divergence_kernelWeightedGradient (x : M) (u : C^∞⟮I, M; ℝ⟯) (y : M) :
    divergenceG (g s) (kernelWeightedGradient hK has hst htb x u) y =
      -K x t y s * positiveWeightedLaplacian (g s)
        (kernelLogWeight hK has hst htb x) u y := by
  have he : kernelWeightedGradient hK has hst htb x u =
      smoothSmul (fun z => Real.exp (-kernelLogWeight hK has hst htb x z))
        (Real.contDiff_exp.contMDiff.comp (kernelLogWeight hK has hst htb x).contMDiff.neg)
        (gradG (g s) u) := by
    ext z
    change K x t z s • gradG (g s) u z =
      Real.exp (- -Real.log (K x t z s)) • gradG (g s) u z
    rw [neg_neg, Real.exp_log (hK.positive s t has hst htb x z)]
  rw [he, divergence_exp_neg_grad]
  change -Real.exp (- -Real.log (K x t y s)) * _ = _
  rw [neg_neg, Real.exp_log (hK.positive s t has hst htb x y)]

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The constructed potential gives exactly the prescribed source density variation. -/
theorem neg_divergence_kernelPotential (x : M) (v : TangentSpace I x) (y : M) :
    -divergenceG (g s) (kernelWeightedGradient hK has hst htb x
      (kernelPotential hK has hst htb hg hSR x v)) y =
      mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t y s) x v := by
  rw [divergence_kernelWeightedGradient, positiveWeightedLaplacian_kernelPotential,
    kernelScore_eq_derivative_div_density hK has hst htb]
  have hp := (hK.positive s t has hst htb x y).ne'
  field_simp

/-- The actual source curve satisfies the pointwise continuity equation with
its constructed velocity potential and fixed target metric. -/
theorem kernelPotential_source_curve_continuity (γ : ℝ → M) (ε : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ ε) (y : M) :
    deriv (fun r => K (γ r) t y s) ε +
      divergenceG (g s) (kernelWeightedGradient hK has hst htb (γ ε)
        (kernelPotential hK has hst htb hg hSR (γ ε)
          (mfderiv 𝓘(ℝ, ℝ) I γ ε 1))) y = 0 := by
  have hd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => K z t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const (I := I))
  have hc := mfderiv_comp ε (hd.mdifferentiableAt (by simp)) hγ
  rw [mfderiv_eq_fderiv] at hc
  have hh := congrArg (fun L => L 1) hc
  change deriv (fun r => K (γ r) t y s) ε =
    mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t y s) (γ ε)
      (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) at hh
  rw [hh]
  have he := neg_divergence_kernelPotential hK has hst htb hg hSR (γ ε)
    (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) y
  change mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t y s) (γ ε)
    (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) + _ = 0
  rw [← he]
  exact neg_add_cancel _

end RicciFlow.HeatTensors
