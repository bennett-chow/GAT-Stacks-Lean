/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartFormalCoefficients
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic

/-! # Actual chart-density and Dirac-expression smoothness on genuine domains -/
public section
noncomputable section
open Bundle TauCeti Module Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- Smoothness of the ORIGINAL metric density after the actual inverse chart
is derived only on the true chart-target interior. -/
theorem contDiffOn_originalDiracChartDensity (a : M) (Ω : Set F)
    (hΩ : Ω ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ContDiffOn ℝ ∞ (fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)) Ω := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  change ContDiffOn ℝ ∞
    (fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)) Ω
  intro y hy
  have hyt := interior_subset (hΩ hy)
  have hx : (extChartAt I a).symm y ∈
      (trivializationAt F (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target hyt
  have hd := ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a) _ hx).contMDiffAt
    ((trivializationAt F (TangentSpace I) a).open_baseSet.mem_nhds hx)
  have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) y hyt).contMDiffAt
    (mem_interior_iff_mem_nhds.mp (hΩ hy))
  exact (hd.comp y hi).contDiffAt.contDiffWithinAt

/-- The original variable-direction Dirac expression is smooth on a genuine
open overlap whenever its model input is smooth there. -/
theorem contDiffOn_spinorDiracChartOperator (a b : M) (Ω : Set F) (ho : IsOpen Ω)
    (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (g : F → S) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (s.spinorDiracChartOperator a b g) Ω := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let β := Module.finBasisOfFinrankEq ℝ F s.modelRank
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  have hp (j : Fin 4) : ContDiffOn ℝ ∞ (fun y =>
      s.spinorDiracChartPrincipalCoefficient a b β j y (fderiv ℝ g y (β j))) Ω :=
    (R.contDiff.comp_contDiffOn
      (s.contDiffOn_spinorDiracChartPrincipalCoefficient a b β j Ω hΩ hb)).clm_apply
        ((hg.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const)
  have hz : ContDiffOn ℝ ∞
      (fun y => s.spinorDiracChartZeroCoefficient a b y (g y)) Ω :=
    (R.contDiff.comp_contDiffOn
      (s.contDiffOn_spinorDiracChartZeroCoefficient a b Ω hΩ hb)).clm_apply hg
  apply ((ContDiffOn.sum (s := Finset.univ) fun j _ => hp j).add hz).congr
  intro y _
  exact s.spinorDiracChartOperator_eq_fixedDirections a b β g y

/-- The actual coefficient derivatives give smoothness of the formal-transpose
expression on its genuine open overlap; no outside-domain regularity is asserted. -/
theorem contDiffOn_spinorDiracChartFormalTranspose (a b : M) (β : Basis (Fin 4) ℝ F)
    (Ω : Set F) (ho : IsOpen Ω) (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (g : F → S) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (s.spinorDiracChartFormalTranspose a b β g) Ω := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  have hp (j : Fin 4) : ContDiffOn ℝ ∞ (fun y =>
      s.spinorDiracChartPrincipalCoefficient a b β j y (fderiv ℝ g y (β j))) Ω :=
    (R.contDiff.comp_contDiffOn
      (s.contDiffOn_spinorDiracChartPrincipalCoefficient a b β j Ω hΩ hb)).clm_apply
        ((hg.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const)
  have hz : ContDiffOn ℝ ∞
      (fun y => s.spinorDiracChartTransposeZeroCoefficient a b β y (g y)) Ω :=
    (R.contDiff.comp_contDiffOn
      (s.contDiffOn_spinorDiracChartTransposeZeroCoefficient a b β Ω ho hΩ hb)).clm_apply hg
  exact (ContDiffOn.sum fun j _ => hp j).add hz

end Smoothability.TangentSpinLift
