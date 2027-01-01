/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPotentialJointRegularity
import RicciFlow.HeatTensors.KernelContinuity
import RicciFlow.HeatTensors.KernelPotentialSobolevRegularity

/-! Joint regularity of the actual score and normalized potential evaluated
on the velocity of a smooth source curve. -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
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
/-- The source score in the actual curve velocity is jointly smooth in the
curve parameter and target point. -/
theorem kernelScore_source_curve_contMDiff (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M =>
      kernelScore K t s (γ p.1) (mfderiv 𝓘(ℝ, ℝ) I γ p.1 (1 : ℝ)) p.2) := by
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => K (γ p.1) t p.2 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      ((hγ.comp contMDiff_fst).prodMk contMDiff_snd)
  have hdf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun p : ℝ × M => fderiv ℝ (fun r => K (γ r) t p.2 s) p.1) := by
    intro p
    exact hρ.contMDiffAt.fderiv_fst (by simp)
  have hd : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => K (γ r) t p.2 s) p.1) := by
    apply ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contMDiff.comp hdf).congr
    intro p
    exact (fderiv_apply_one_eq_deriv (f := fun r => K (γ r) t p.2 s)).symm
  apply (hd.div₀ hρ (fun p => (hK.positive s t has hst htb (γ p.1) p.2).ne')).congr
  intro p
  rw [kernelScore_eq_derivative_div_density hK has hst htb]
  congr 1
  have hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => K z t p.2 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const (I := I))
  have hc := mfderiv_comp p.1 (hk.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  have he := congrArg (fun L => L (1 : ℝ)) hc
  change deriv (fun r => K (γ r) t p.2 s) p.1 =
    mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t p.2 s) (γ p.1)
      (mfderiv 𝓘(ℝ, ℝ) I γ p.1 (1 : ℝ)) at he
  exact he.symm

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The existing normalized potential evaluated on the actual source-curve
velocity is jointly smooth in the curve parameter and target point. -/
theorem kernelPotential_source_curve_contMDiff (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M =>
      kernelPotential hK has hst htb hg hSR (γ p.1)
        (mfderiv 𝓘(ℝ, ℝ) I γ p.1 (1 : ℝ)) p.2) := by
  let P (r : ℝ) := kernelPotential hK has hst htb hg hSR (γ r)
    (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
  let f (r : ℝ) := kernelLogWeight hK has hst htb (γ r)
  let q (r : ℝ) := (kernelScoreMeanZero hK has hst htb (γ r)
    (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))).val
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => K (γ p.1) t p.2 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      ((hγ.comp contMDiff_fst).prodMk contMDiff_snd)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) := by
    intro p
    have hl : ContDiffAt ℝ ∞ Real.log (K (γ p.1) t p.2 s) :=
      Real.contDiffAt_log.mpr (hK.positive s t has hst htb (γ p.1) p.2).ne'
    exact (hl.comp_contMDiffAt (f := fun p : ℝ × M => K (γ p.1) t p.2 s)
      (x := p) hρ.contMDiffAt).neg
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => q p.1 p.2) := kernelScore_source_curve_contMDiff hK has hst htb γ hγ
  have hparam (k : ℕ) : ContDiffOn ℝ ∞ (fun r => smoothScalarToHs (g s) (k : ℝ) (P r))
      (univ : Set ℝ) := by
    have hi := contDiffOn_weightedPoissonHsOperator_inverse (g s) isOpen_univ f
      hf.contMDiffOn (fun r _ => by
        rw [← kernelDensity_eq_expNeg]
        exact kernelDensity_mass hK has hst htb (γ r)) (fun r _ => by
        rw [← kernelDensity_eq_expNeg]
        exact ⟨2 * (t - s), by positivity,
          kernelDensity_poincare_H1 hK has hst htb hg hSR (γ r)⟩) k
    have hqs := contDiffOn_smoothScalarToHs (g s) isOpen_univ q hq.contMDiffOn k
    let J : TensorHs (g s) 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs (g s) 0 0 (k : ℝ) :=
      tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2)
    apply (J.contDiff.comp_contDiffOn (hi.clm_apply hqs)).congr
    intro r _
    let e := kernelPoissonHsEquiv hK has hst htb hg hSR (γ r) k
    have he : e.toContinuousLinearMap = weightedPoissonHsOperator (g s) (f r) k := rfl
    change smoothScalarToHs (g s) (k : ℝ) (P r) =
      J ((weightedPoissonHsOperator (g s) (f r) k).inverse
        (smoothScalarToHs (g s) (k : ℝ) (q r)))
    rw [← he, ContinuousLinearMap.inverse_equiv]
    have hp := kernelPotentialHs_eq_inverse hK has hst htb hg hSR (γ r)
      (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) k
    change smoothScalarToHs (g s) ((k + 2 : ℕ) : ℝ) (P r) =
      e.symm (smoothScalarToHs (g s) (k : ℝ) (q r)) at hp
    change smoothScalarToHs (g s) (k : ℝ) (P r) =
      J (e.symm (smoothScalarToHs (g s) (k : ℝ) (q r)))
    rw [← hp]
    exact (tensorHsInclusion_smoothScalarToHs (g s) _ _).symm
  have hh := contMDiffOn_uncurry_of_smoothScalarToHs (g s) univ P hparam
  simpa only [univ_prod_univ, contMDiffOn_univ] using hh

end RicciFlow.HeatTensors
