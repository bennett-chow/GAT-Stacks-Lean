/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompatibleCharacteristicGerms
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicField
import RicciFlow.VolumeDichotomy.NativeLimitWorldlines
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict

/-! # Chart independence of the calibrated soliton characteristic on the selected limit -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- If the two actual negative-gradient characteristics meet, they describe the same
spacetime germ. Both use the nonterminal density of the prescribed closed limit. -/
theorem tangent_regular_characteristics_agree_on_chart_overlap {H : ℝ≥0}
    (conc : Q.flow.IsHConcentrated H)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) {t : ℝ}
    (hA : t ∈ interior A.lim.times) (hB : t ∈ interior B.lim.times)
    (γ : ℝ → U) (η : ℝ → V) (W : ℝ)
    (hit : A.lim.toSpaceTime ((γ t).val, ⟨t, interior_subset hA⟩) =
      B.lim.toSpaceTime ((η t).val, ⟨t, interior_subset hB⟩)) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let f (q : ℝ) (y : U) := -Real.log (pullFun A.lim id v (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    let g (q : ℝ) (z : V) := -Real.log (pullFun B.lim id v (q,z.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    (∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ r ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun ((A.lim.metric r).restrictOpen U) (f r) (γ r)))) →
    (∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η r ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun ((B.lim.metric r).restrictOpen V) (g r) (η r)))) →
    ∀ᶠ r in 𝓝 t, ∃ (ha : r ∈ A.lim.times) (hb' : r ∈ B.lim.times),
      A.lim.toSpaceTime ((γ r).val,⟨r,ha⟩) = B.lim.toSpaceTime ((η r).val,⟨r,hb'⟩) := by
  intro R hI v f g first second
  let C := RegularChart.restrictOpen A.lim U A.lim.times Subset.rfl A.lim.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  let D := RegularChart.restrictOpen B.lim V B.lim.times Subset.rfl B.lim.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  have c : t ∈ C.openTimes := ⟨interior_subset hA,mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hA)⟩
  have d : t ∈ D.openTimes := ⟨interior_subset hB,mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hB)⟩
  have rconc : R.flow.IsHConcentrated H := IsHConcentrated.restrict Q.flow conc inter_subset_right
  have compat := RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      rconc) C D
  have window : R.times ∈ 𝓝 t := by
    rw [htimes none]
    exact isOpen_Ioo.mem_nhds ((htimes none).le (A.lim.times_subset (interior_subset hA)))
  have dg : ∀ᶠ r in 𝓝 t, ∀ z, MDifferentiableAt (𝓡 B.lim.dim) 𝓘(ℝ) (g r) z := by
    have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ B).1
    filter_upwards [isOpen_interior.mem_nhds hB] with r hr
    have vs : ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ (fun z : V => pullFun B.lim id v (r,z.val)) :=
      contMDiffOn_univ.mp (pos.1.comp
        (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn (fun _ _ => hr))
    intro z
    exact (((((Real.contDiffAt_log.mpr (pos.2 (r,z.val) hr).ne').comp_contMDiffAt
      (f := fun k : V => pullFun B.lim id v (r,k.val)) (x := z) (vs z)).neg).sub
        contMDiffAt_const).sub contMDiffAt_const).mdifferentiableAt (by simp)
  have reg :=
    (P.tangent_regular_chart_characteristic_field_smooth hb htimes σ hσ B V W).contMDiffAt
    ((isOpen_interior.prod isOpen_univ).mem_nhds (show (t,η t) ∈
      interior B.lim.times ×ˢ (univ : Set V) from ⟨hB,mem_univ _⟩))
  have eq := closedRegularChart_characteristic_germs_agree
    C.toRegularPartChart D.toRegularPartChart
    compat window c d γ η (Subtype.ext hit) f g (by
      intro r hr hs y z hyz
      have val : A.lim.toSpaceTime (y.val,⟨r,hr.1⟩) =
        B.lim.toSpaceTime (z.val,⟨r,hs.1⟩) := congrArg Subtype.val hyz
      have ra : r ∈ A.lim.times := hr.1
      have rb : r ∈ B.lim.times := hs.1
      simp only [f, g, SmoothConvergence.pullFun, dite_eq_left ra, dite_eq_left rb, id_eq, val]) dg
    (reg.of_le (by simp)) first second
  filter_upwards [eq] with r er
  obtain ⟨hr,hs,coord⟩ := er
  exact ⟨hr.1,hs.1,congrArg Subtype.val coord⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
