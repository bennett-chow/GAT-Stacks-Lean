/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelDiagonalTranslation
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Simultaneous translation of the later pole and the earlier regular point -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- On a regular trajectory of the earlier vector field, the pointwise
later-pole kernel equation gives invariance under the two translations.
The parameters range over the same connected open interval. -/
theorem closedLine_kernel_on_two_translations (K : ℝ → M → ℝ)
    (X : ∀ z : M, TangentSpace (𝓡 d) z) {J : Set ℝ} (hJ : IsOpen J) (hj : IsPreconnected J)
    (hk : ∀ t ∈ J, MDifferentiable (𝓡 d) 𝓘(ℝ) (K t))
    (hd : ContinuousOn (fun z : ℝ × M => mvfderiv (𝓡 d) (K z.1) z.2 (X z.2)) (J ×ˢ univ))
    (hlater : ∀ a ∈ J, ∀ z, HasDerivAt (fun q => K q z) (-mvfderiv (𝓡 d) (K a) z (X z)) a)
    (γ : ℝ → M) (hγ : IsMIntegralCurveOn γ X J) :
    ∀ a ∈ J, ∀ b ∈ J, K a (γ a) = K b (γ b) := by
  let D (a b : ℝ) := mvfderiv (𝓡 d) (K a) (γ b) (X (γ b))
  apply closedLine_diagonal_translation_eq hJ hj (fun a b => K a (γ b)) D
  · have hmap : ContinuousOn (fun z : ℝ × ℝ => (z.1, γ z.2)) (J ×ˢ J) :=
      continuousOn_fst.prodMk (hγ.continuousOn.comp continuousOn_snd fun _ hz => hz.2)
    let f (z : ℝ × ℝ) : ℝ × M := (z.1, γ z.2)
    have maps : MapsTo f (J ×ˢ J) (J ×ˢ univ) := fun _ h => ⟨h.1, mem_univ _⟩
    have composed := ContinuousOn.comp (f := f) hd hmap maps
    change ContinuousOn
      ((fun z : ℝ × M => mvfderiv (𝓡 d) (K z.1) z.2 (X z.2)) ∘ f) (J ×ˢ J)
    exact composed
  · exact fun a ha b _ => hlater a ha (γ b)
  · intro a ha b hb
    have hvel := (hγ b hb).hasMFDerivAt (hJ.mem_nhds hb)
    have h := hasDerivAt_comp_mfderiv_along (𝓡 d) (K a) γ b (hk a ha _) hvel.mdifferentiableAt
    apply h.congr_deriv
    change mvfderiv (𝓡 d) (K a) (γ b) (mfderiv 𝓘(ℝ) (𝓡 d) γ b (1 : ℝ)) = _
    rw [hvel.mfderiv]
    change mvfderiv (𝓡 d) (K a) (γ b) ((1 : ℝ) • X (γ b)) = _
    rw [one_smul]

end RicciFlow.VolumeDichotomy
