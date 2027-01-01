/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParametricIntervalIntegral
import DifferentialGeometry.Geometry.Metric.Comparison.CurveEnergy

/-!
# Joint regularity of actual velocities and curve energies

Finite-dimensional parameters may include endpoint coordinates and metric time.
Metrics need joint smoothness only on the stated open parameter domain.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `curveVelocity_contMDiff_param` from
`curveEnergyDensity_contDiff` in `Geometry/Comparison/Variation/SmoothEnergy.lean`. Changes: the
smoothness of the velocity lift `(p, r) ↦ (f (p, r), ∂ᵣ f (p, r))` for a parameter `p` in `P`, in
place of the smoothness of the energy density for a parameter in `ℝ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {P E H M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual slice velocity is jointly smooth with arbitrary normed parameters. -/
theorem curveVelocity_contMDiff_param
    (f : P × ℝ → M) (hf : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ f) :
    ContMDiff 𝓘(ℝ, P × ℝ) I.tangent ∞ (fun p : P × ℝ =>
      (⟨f p, mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ)⟩ :
        TangentBundle I M)) := by
  have hconst : ContMDiff 𝓘(ℝ, P × ℝ) (𝓘(ℝ, P × ℝ)).tangent ∞
      (fun p : P × ℝ => (⟨p, (0, 1)⟩ : TangentBundle 𝓘(ℝ, P × ℝ) (P × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hvel := (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hconst
  have hs (p : P × ℝ) :
      mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ) =
        mfderiv 𝓘(ℝ, P × ℝ) I f p (0, 1) := by
    have hinc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, P × ℝ) ∞ (fun r : ℝ => (p.1, r)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    have hc := mfderiv_comp p.2 (hf.mdifferentiable (by simp) (p.1, p.2))
      (hinc.mdifferentiable (by simp) p.2)
    have hd : fderiv ℝ (fun r : ℝ => (p.1, r)) p.2 =
        (0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).fderiv
    rw [mfderiv_eq_fderiv, hd] at hc
    exact congrArg (fun A => A (1 : ℝ)) hc
  convert hvel using 1
  funext p
  exact congrArg (fun v : TangentSpace I (f p) =>
    (⟨f p, v⟩ : TangentBundle I M)) (hs p)

/-- The actual energy density is jointly smooth for arbitrary normed parameters. -/
theorem curveEnergyDensity_contDiff_param (g : SmoothRiemannianMetric I M)
    (f : P × ℝ → M) (hf : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ f) :
    ContDiff ℝ ∞ (fun p : P × ℝ => g.inner (f p)
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))) := by
  have hvel := curveVelocity_contMDiff_param f hf
  have ht := ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
    (b := f) (ψ := fun p => g.inner (f p))
    (v := fun p => mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
    (w := fun p => mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
    (g.contMDiff.comp hf) hvel hvel
  have hc : ContMDiff 𝓘(ℝ, P × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : P × ℝ => g.inner (f p)
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))) := by
    intro p
    have h := ht.contMDiffAt (x := p)
    rw [contMDiffAt_totalSpace] at h
    exact h.2
  exact hc.contDiff

/-- Actual curve energy is jointly smooth in any finite-dimensional parameter family. -/
theorem curveEnergy_contDiff_param [FiniteDimensional ℝ P]
    (g : SmoothRiemannianMetric I M) (f : P × ℝ → M)
    (hf : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun p => curveEnergy g (fun r => f (p, r)) a b) :=
  Analysis.Calculus.contDiff_paramIntervalIntegral _ (curveEnergyDensity_contDiff_param g f hf) a b

/-- Jointly smooth metrics and path families give the actual jointly smooth energy density. -/
theorem curveEnergyDensity_contDiffOn_metricFamily
    (g : P → SmoothRiemannianMetric I M) {U : Set P}
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (f : P × ℝ → M) (hf : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ f) :
    ContDiffOn ℝ ∞ (fun p : P × ℝ => (g p.1).inner (f p)
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))) (U ×ˢ univ) := by
  have hbase : ContMDiff 𝓘(ℝ, P × ℝ) (𝓘(ℝ, P).prod I) ∞
      (fun p : P × ℝ => (p.1, f p)) := contDiff_fst.contMDiff.prodMk hf
  have hmetric := hg.comp (hbase.contMDiffOn (s := U ×ˢ (univ : Set ℝ)))
    (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hvel := (curveVelocity_contMDiff_param f hf).contMDiffOn (s := U ×ˢ univ)
  have ht := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
    (b := f) (ψ := fun p => (g p.1).inner (f p))
    (v := fun p => mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
    (w := fun p => mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
    hmetric hvel hvel
  have hc : ContMDiffOn 𝓘(ℝ, P × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : P × ℝ => (g p.1).inner (f p)
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => f (p.1, r)) p.2 (1 : ℝ))) (U ×ˢ univ) := by
    intro p hp
    have h := ht p hp
    rw [contMDiffWithinAt_totalSpace] at h
    exact h.2
  exact hc.contDiffOn

/-- Actual curve energy is jointly smooth on an open parameter domain of smooth metrics. -/
theorem curveEnergy_contDiffOn_metricFamily [FiniteDimensional ℝ P]
    (g : P → SmoothRiemannianMetric I M) {U : Set P} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (f : P × ℝ → M) (hf : ContMDiff 𝓘(ℝ, P × ℝ) I ∞ f) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun p => curveEnergy (g p) (fun r => f (p, r)) a b) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply Analysis.Calculus.contDiffAt_paramIntervalIntegral_of_near_slice
    _ (hU.prod isOpen_univ) _ (curveEnergyDensity_contDiffOn_metricFamily g hg f hf)
  rintro ⟨q, r⟩ ⟨hq, _⟩
  exact ⟨(mem_singleton_iff.mp hq) ▸ hp, mem_univ _⟩

end DifferentialGeometry.Geometry.Riemannian.Variation
