/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularParabolicTimeRestriction
/-! # Worldline supremum decay under time restriction
A relative left time window suffices to transport the actual worldline limsup
condition in both directions, even when the limiting endpoint is excluded.
Full slice-ball images retain their exact radius.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open RicciFlow.Geometry
open scoped ENNReal
universe u
namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}
variable (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)

/-- Actual worldline supremum decay agrees across a cut retaining a relative left window. -/
theorem supTendstoZero_restrictRegularPart_iff
    (U : Set (F.restrict hJI).regularPart) (T : ℝ) (f : F.regularPart → ℝ)
    (hnear : ∃ η > 0, Ioo (T - η) T ∩ I ⊆ J) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    SJ.SupTendstoZero U T (fun z => f (e z).val) ↔
      S.SupTendstoZero ((fun z => (e z).val) '' U) T f := by
  intro e SJ S
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    obtain ⟨η, hη, hn⟩ := hnear
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro t ht y hy z hsurv
    obtain ⟨y, hy, rfl⟩ := hy
    have htδ : t ∈ Ioo (T - δ) T :=
      ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left δ η) T) ht.1, ht.2⟩
    have htη : t ∈ Ioo (T - η) T :=
      ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_right δ η) T) ht.1, ht.2⟩
    have htJ : t ∈ J := hn ⟨htη, hsurv.mem_interval⟩
    have hzt : (z.1.time : ℝ) = t := hsurv.time_eq
    have hzJ : (z.1.time : ℝ) ∈ J := hzt.symm ▸ htJ
    let zJ := e.symm ⟨z, hzJ⟩
    have he : (e zJ).val = z := congrArg Subtype.val (e.apply_symm_apply _)
    have hcut := (survivesTo_restrictRegularPart_iff hJI hJ hopen hleft
      hI hIn hJn hc hcJ y zJ t).mpr (he.symm ▸ hsurv)
    exact he ▸ hd t htδ y hy zJ hcut
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t ht y hy z hsurv
    exact hd t ht (e y).val ⟨y, hy, rfl⟩ (e z).val
      ((survivesTo_restrictRegularPart_iff hJI hJ hopen hleft
        hI hIn hJn hc hcJ y z t).mp hsurv)

/-- The full slice-ball supremum condition agrees at the unchanged radius. -/
theorem supTendstoZero_sliceBall_restrictRegularPart_iff
    (x : (F.restrict hJI).regularPart) (r T : ℝ) (f : F.regularPart → ℝ)
    (hnear : ∃ η > 0, Ioo (T - η) T ∩ I ⊆ J) :
    let e := restrictRegularPartHomeomorph hJI hJ hopen hleft
    let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
    let S := F.regularPartSpacetime hI hIn hc
    SJ.SupTendstoZero (SJ.sliceBall x r) T (fun z => f (e z).val) ↔
      S.SupTendstoZero (S.sliceBall (e x).val r) T f := by
  intro e SJ S
  have h := supTendstoZero_restrictRegularPart_iff hJI hJ hopen hleft
    hI hIn hJn hc hcJ (SJ.sliceBall x r) T f hnear
  have hB : (fun z => (e z).val) '' SJ.sliceBall x r = S.sliceBall (e x).val r :=
    sliceBall_restrictRegularPart_image hJI hJ hopen hleft hI hIn hJn hc hcJ x r
  exact hB ▸ h

end Bamler.MetricFlow
