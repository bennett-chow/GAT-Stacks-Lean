/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Bundle.PartialMfderiv.Basic

/-! # All spatial scalar jets on a controlled time neighborhood

The time interval may be closed. Native spatial differentiation preserves
joint smoothness when the time set has unique derivatives and the spatial
coordinate domain is open. The induction supplies all orders, not only the
first two special cases used by the native operator regularity file.
-/
noncomputable section
open Set Function DifferentialGeometry
open scoped ContDiff Manifold Topology
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every ordinary spatial derivative of a jointly smooth scalar family is
jointly smooth on the same time set and open spatial coordinate domain. -/
theorem spatial_iteratedFDeriv_contDiffOn
    {G : ℝ → E → F} {S : Set ℝ} {V : Set E}
    (hS : UniqueDiffOn ℝ S) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ V)) (r : ℕ) :
    ContDiffOn ℝ ∞ (uncurry (fun t y => iteratedFDeriv ℝ r (G t) y)) (S ×ˢ V) := by
  induction r with
  | zero =>
    refine ((continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hG).congr ?_
    rintro ⟨t, y⟩ _
    rfl
  | succ r ih =>
    have hd := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn hS hV ih
    have hi := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (r + 1) => E) F).symm.contDiff.comp_contDiffOn hd
    refine hi.congr ?_
    rintro ⟨t, y⟩ _
    change iteratedFDeriv ℝ (r + 1) (G t) y = _
    rw [iteratedFDeriv_succ_eq_comp_left]
    rfl

section Coordinates
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual time-dependent scalar in the fixed spatial chart is jointly
smooth. This constructs the coordinate scalar needed by the operator bounds. -/
theorem scalar_in_chart_contDiffOn
    (v : ℝ → M → F) {S : Set ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ (uncurry v) (S ×ˢ univ))
    (p : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 ((extChartAt I p).symm z.2))
      (S ×ˢ (extChartAt I p).target) := by
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ Prod.fst
      (S ×ˢ (extChartAt I p).target) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ Prod.snd
      (S ×ˢ (extChartAt I p).target) :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
  have hm : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × E => (z.1, (extChartAt I p).symm z.2)) (S ×ˢ (extChartAt I p).target) :=
    hfst.prodMk ((contMDiffOn_extChartAt_symm (I := I) p).comp hsnd
      (fun _ hz => hz.2))
  exact (hv.comp hm (fun _ hz => ⟨hz.1, mem_univ _⟩)).contDiffOn

/-- The native closed-band within time derivative is a continuous spatial
function, including both endpoints, from smoothness on an open time buffer. -/
theorem scalar_time_derivWithin_continuous
    (v : ℝ → M → ℝ) {S J : Set ℝ} (hS : IsOpen S) (hJS : J ⊆ S)
    (hJ : UniqueDiffOn ℝ J)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry v) (S ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) :
    Continuous (fun x => derivWithin (fun s => v s x) J t) := by
  have hfull (x : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (uncurry v) (t, x) :=
    hv.contMDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hJS ht, mem_univ x⟩)
  have hs (x : M) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => deriv (fun s => v s y) t) x := by
    exact (DifferentialGeometry.timeDeriv_smoothAt (hfull x)
      (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hdiff (x : M) : DifferentiableAt ℝ (fun s => v s x) t := by
    have hd := (hfull x).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    exact hd.contDiffAt.differentiableAt (by simp)
  have heq : (fun x => derivWithin (fun s => v s x) J t) =
      (fun x => deriv (fun s => v s x) t) := by
    funext x
    exact (hdiff x).derivWithin (hJ t ht)
  rw [heq]
  exact continuous_iff_continuousAt.mpr (fun x => (hs x).continuousAt)

end Coordinates
end RicciFlow.VolumeDichotomy
