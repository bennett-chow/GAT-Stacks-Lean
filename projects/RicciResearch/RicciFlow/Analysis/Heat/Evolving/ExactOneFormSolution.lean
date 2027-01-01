/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution
import RicciFlow.Analysis.Heat.Evolving.ExactOneFormEquation
import RicciFlow.Geometry.Operator.DifferentialFamily

/-!
# Exact initial data for one-form heat

Differentiating the constructed scalar evolution produces a smooth one-form
solution for every exact initial form. Uniqueness on Ricci flow then identifies
any one-form solution with this differential throughout the closed slab.
This is not existence for arbitrary one-form data.
-/

noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The differential of a jointly smooth scalar heat solution is a classical
one-form heat solution, retaining regularity at both time endpoints. -/
theorem scalar_heat_differential_solution
    {s t : ℝ} (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Icc s t ×ˢ univ))
    (hheat : ∀ r ∈ Ioo s t, ∀ x : M, HasDerivAt (fun q => u q x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r) :
    IsOneFormHeatSolution g s t (fun q => duSec (u q) (u q).contMDiff) := by
  refine ⟨differential_family_contMDiffOn (fun q y => u q y) hu, ?_⟩
  intro r hr
  exact scalar_heat_differential_equation isOpen_Ioo g u
    ((hu.mono (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩)).of_le (by simp)) hheat hr

variable [CompactSpace M]

/-- Construct the one-form heat solution with exact initial data by differentiating
the same scalar kernel evolution. The metric need not satisfy Ricci flow. -/
theorem exists_exact_oneForm_heat_solution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (f : C^∞⟮I, M; ℝ⟯) :
    ∃ alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      IsOneFormHeatSolution g s t alpha ∧ alpha s = duSec f f.contMDiff ∧
      ∀ r ∈ Icc s t, ∀ x : M,
        alpha r x = differential1FormFun (kernelEvolution g K s f r) x := by
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  have hsm := hK.smoothInitial s hs f f.contMDiff
  have hslice (r : ℝ) (hr : r ∈ Icc s b) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution g K s f r) := by
    rw [← contMDiffOn_univ]
    exact hsm.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr, mem_univ y⟩)
  let u : ℝ → C^∞⟮I, M; ℝ⟯ := fun r =>
    if hr : r ∈ Icc s b then ⟨kernelEvolution g K s f r, hslice r hr⟩ else 0
  have he (r : ℝ) (hr : r ∈ Icc s b) : (u r : M → ℝ) =
      kernelEvolution g K s f r := by
    simp [u, hr]
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Icc s t ×ˢ univ) := by
    apply (hsm.mono (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩)).congr
    intro p hp
    exact congrFun (he p.1 ⟨hp.1.1, hp.1.2.trans htb⟩) p.2
  have hheat : ∀ r ∈ Ioo s t, ∀ x : M, HasDerivAt (fun q => u q x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r := by
    intro r hr x
    have hv := (hK.solvesContinuousData s hs f f.contMDiff.continuous).equation r
      ⟨hr.1, hr.2.trans_le htb⟩ x
    have hlocal : (fun q => u q x) =ᶠ[𝓝 r] (fun q => kernelEvolution g K s f q x) := by
      filter_upwards [Icc_mem_nhds hr.1 (hr.2.trans_le htb)] with q hq
      exact congrFun (he q hq) x
    simpa only [sliceLaplacian, he r ⟨hr.1.le, hr.2.le.trans htb⟩] using
      hv.congr_of_eventuallyEq hlocal
  refine ⟨fun q => duSec (u q) (u q).contMDiff,
    scalar_heat_differential_solution g u hu hheat, ?_, ?_⟩
  · apply ContMDiffSection.ext
    intro x
    have h0 : kernelEvolution g K s f s = (f : M → ℝ) := by
      funext y
      exact kernelEvolution_self g K s f y
    simp only [duSec_apply, he s ⟨le_rfl, hst.le.trans htb⟩, h0]
  · intro r hr x
    simp only [duSec_apply, he r ⟨hr.1, hr.2.trans htb⟩]

/-- Exact-data intertwining for any classical one-form solution on Ricci flow.
The scalar evolution and the differential on the right are the actual objects. -/
theorem oneForm_heat_exact_intertwining
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (f : C^∞⟮I, M; ℝ⟯)
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha)
    (hflow : ∀ r ∈ Ioo s t, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun q => (g q).inner x v w) (-2 * ricciTensor (g r) x v w) r)
    (hinit : alpha s = duSec f f.contMDiff) :
    ∀ r ∈ Icc s t, ∀ x : M,
      alpha r x = differential1FormFun (kernelEvolution g K s f r) x := by
  obtain ⟨beta, hb, hb0, hrepr⟩ := exists_exact_oneForm_heat_solution hK has hst htb f
  have he := ha.eqOn_of_initial_eq hK hg has htb hb hflow (hinit.trans hb0.symm)
  intro r hr x
  rw [he hr]
  exact hrepr r hr x

end RicciFlow.Analysis.Heat.Evolving
