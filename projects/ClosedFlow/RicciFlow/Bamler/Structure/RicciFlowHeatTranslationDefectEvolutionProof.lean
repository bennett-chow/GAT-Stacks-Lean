/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectChildren
import DifferentialGeometry.Geometry.Operator.Laplacian.TimeDerivative
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-! # The evolution of the Laplacian of a heat solution under Ricci flow

Proof of the child `RicciFlowLaplacianEvolutionStatement`
(`RicciFlowHeatTranslationDefectChildren.lean`) of the time-translation defect estimate in
Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, TeX lines 5487–5496
(`□ ∂_t u'' = 2 Ric · ∇²u''`).

The pinned identity `laplacian_leviCivita_hasDerivAt_of_ricci_deriv` (with `∂_t g = c Ric`,
`c = -2`, the contracted Bianchi identity built in) gives
`∂_r (Δ_r y_r) = Δ_r (∂_r y) + 2 ⟨Ric, ∇²y⟩`; the heat equation `∂_r y = Δ_r y_r` finishes.
That lemma asks for every time slice to be smooth, so `y` is first clamped by `projIcc`; the
clamped family agrees with `y` near the interior time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`RicciFlowLaplacianEvolutionStatement` holds.** -/
theorem ricciFlowLaplacianEvolution : RicciFlowLaplacianEvolutionStatement.{u} E := by
  intro _ M _ _ _ _ _ g J hRF y t₀ t₁ hJ h01 hy hyh r hr x
  let D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closed t₀ t₁ h01.le
  let S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := 𝓘(ℝ, E)) (M := M) D :=
    { base := { metric := g } }
  have hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S :=
    (hRF.mono (fun q (hq : q ∈ Icc t₀ t₁) => hJ hq)).isSolutionOn (D := D)
      (uniqueDiffOn_Icc h01)
  have hrc : r ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hr
  have hnhds : Icc t₀ t₁ ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  -- the clamped family
  let y' : ℝ → M → ℝ := fun q => y (projIcc t₀ t₁ h01.le q)
  have hy'eq : ∀ q ∈ Icc t₀ t₁, y' q = y q := fun q hq => by
    simp only [y', projIcc_of_mem h01.le hq]
  have hslice : ∀ q ∈ Icc t₀ t₁, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y q) := fun q hq =>
    hy.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun z => ⟨hq, mem_univ z⟩
  have hfs : ∀ q, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y' q) := fun q =>
    hslice _ (projIcc t₀ t₁ h01.le q).2
  have hev : ∀ᶠ q in 𝓝 r, y' q = y q := Filter.mem_of_superset hnhds hy'eq
  have hft : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (sliceLaplacian g r (y r)) :=
    contMDiff_laplacian_leviCivita (g r) (hslice r hrc)
  have hfj : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => y' p.1 p.2) (r, z) := by
    intro z
    have hU : Icc t₀ t₁ ×ˢ (univ : Set M) ∈ 𝓝 (r, z) := prod_mem_nhds hnhds univ_mem
    refine (hy.contMDiffAt hU).congr_of_eventuallyEq ?_
    filter_upwards [hU] with p hp
    change y' p.1 p.2 = y p.1 p.2
    rw [hy'eq p.1 hp.1]
  have hderiv : ∀ z, HasDerivAt (fun q => y' q z) (sliceLaplacian g r (y r) z) r := by
    intro z
    have h1 : HasDerivAt (fun q => y q z) (sliceLaplacian g r (y r) z) r := hyh r hr z
    exact h1.congr_of_eventuallyEq (hev.mono fun q hq => congrFun hq z)
  -- the Ricci-flow equation and the joint smoothness of the metric at `r`
  have hgd : ∀ (z : M) (v w : TangentSpace 𝓘(ℝ, E) z),
      HasDerivAt (fun q => (g q).inner z v w) (-2 * metricRicci (g r) z (vec2 v w)) r := by
    intro z v w
    rw [metricRicci_apply]
    exact DifferentialGeometry.PDE.RicciFlow.metricDerivAt S hS ⟨r, hr⟩ z v w
  have hreg : D.regular ∈ 𝓝 r := D.regular_isOpen.mem_nhds hr
  have hgs : ∀ (Y Z : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E))) (z : M),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (r, z) := by
    intro Y Z z
    simpa using (hS.smoothMetric.pairSmoothAt (x := z) hreg ![Y, Z]).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from by
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top)
  have hmain := laplacian_leviCivita_hasDerivAt_of_ricci_deriv g (-2) r hgd hgs y' hfs
    (sliceLaplacian g r (y r)) hft hfj hderiv x
  have hmain' : HasDerivAt (fun q => sliceLaplacian g q (y q) x)
      (laplacian (LeviCivita (g r)) (g r) (sliceLaplacian g r (y r)) x -
        -2 * inner0S (g r) x 2 (metricRicci (g r) x)
          (hessianSec (LeviCivita (g r))
            (leviCivita_contMDiffCovariantDerivativeLocally (g r)) (y' r) (hfs r) x)) r :=
    hmain.congr_of_eventuallyEq (hev.mono fun q hq => by simp only [sliceLaplacian, hq])
  have hH : hessianSec (LeviCivita (g r))
      (leviCivita_contMDiffCovariantDerivativeLocally (g r)) (y' r) (hfs r) x =
      hessTensorAt (g r) (y r) x := by
    rw [← hy'eq r hrc]
    exact hessianSec_eq_hessTensorAt (g r) (hfs r) x
  rw [hmain'.deriv, hH, metricRicci_apply]
  simp only [sliceLaplacian]
  ring

end RicciFlow.Bamler.Structure
