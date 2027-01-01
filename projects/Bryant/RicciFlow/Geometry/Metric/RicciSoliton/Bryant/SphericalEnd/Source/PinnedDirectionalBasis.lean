/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRealizeDirection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundBasis

/-! # Four independent directions with both physical endpoints in the regular locus -/
noncomputable section
open Set Filter Topology DifferentialGeometry Real
open scoped Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

theorem continuous_roundCylinderLength_left (t : Iio (0 : ℝ)) (o : RoundCylinder) :
    Continuous (fun x => roundCylinderLength t x o) := by
  have he (x : RoundCylinder) : roundCylinderLength t x o =
      √((sliceRadius t*sphereAngle x.1 o.1)^2+(x.2-o.2)^2) := by
    rw [← roundCylinderLength_sq]
    exact (sqrt_sq (show 0 ≤ roundCylinderLength t x o from ENNReal.toReal_nonneg)).symm
  simp_rw [he]
  unfold sphereAngle
  fun_prop

private theorem continuousAt_terminalDirection (t : Iio (0 : ℝ)) (o x : RoundCylinder)
    (h₁ : -1 < angularCos o.1 x.1) (h₂ : angularCos o.1 x.1 < 1) :
    ContinuousAt (terminalDirection t o) x := by
  have hpos := (roundCylinderLength_pos_of_angularCos_lt_one t o x h₂).ne'
  have hsin := (angularSin_pos_of_cos h₁ h₂).ne'
  have hl := (continuous_roundCylinderLength_left t o).continuousAt (x := x)
  have Hs : ContinuousAt (fun y : RoundCylinder => angularSin o.1 y.1) x := by
    unfold angularSin angularCos
    fun_prop
  have Hγ : ContinuousAt (fun y : RoundCylinder => sliceRadius t*sphereAngle o.1 y.1) x := by
    unfold sphereAngle
    fun_prop
  have Hv : ContinuousAt (fun y : RoundCylinder => terminalTangential o.1 y.1) x := by
    unfold terminalTangential
    fun_prop
  have Hheight : ContinuousAt (fun y : RoundCylinder => y.2-o.2) x := by fun_prop
  exact (hl.inv₀ hpos).smul (((Hγ.div Hs hsin).smul Hv).add (Hheight.smul continuousAt_const))

private theorem nonempty_nonaxial_patch (o : RoundLink) :
    {w : RoundLink | terminalTangential o w ≠ 0}.Nonempty := by
  by_contra! hh
  have hspan : Submodule.span ℝ (Subtype.val '' (univ : Set RoundLink)) = ⊤ :=
    span_unit_sphere_patch _ isOpen_univ ⟨o,mem_univ _⟩
  let L := ℝ ∙ (o : Euc 4)
  have hL : Submodule.span ℝ (Subtype.val '' (univ : Set RoundLink)) ≤ L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,_,rfl⟩
    have hx : terminalTangential o x = 0 := by
      by_contra he
      exact Set.notMem_empty x (hh ▸ (show x ∈ {w : RoundLink | terminalTangential o w ≠ 0}
        from he))
    rw [terminalTangential,sub_eq_zero] at hx
    rw [hx]
    exact L.smul_mem _ (Submodule.mem_span_singleton_self _)
  have hdim := finrank_span_singleton (K := ℝ) (v := (o : Euc 4))
    (by intro hz; have h := norm_eq_of_mem_sphere o; rw [hz,norm_zero] at h; norm_num at h)
  change Module.finrank ℝ L = 1 at hdim
  rw [hspan] at hL
  rw [top_le_iff.mp hL,finrank_top] at hdim
  norm_num at hdim

/-- Arbitrarily short genuine regular endpoint pairs about an arbitrary
centre. Their segment gradients form a basis of the entire radial Euclidean
four-space. No regularity of the centre is required. -/
theorem exists_regular_directional_basis (t : Iio (0 : ℝ)) (o : RoundCylinder)
    {U : Set RoundCylinder} (hU : IsOpen U) (hD : Dense U) {D : ℝ} (hpos : 0 < D) :
    ∃ b : Module.Basis (Fin 4) ℝ (Euc 4), ∃ p : Fin 4 → RoundCylinder,
      ∀ i, terminalDirection t o (p i) = b i ∧ p i ∈ U ∧ (roundSymmetry o).map (p i) ∈ U ∧
        0 < angularCos o.1 (p i).1 ∧ angularCos o.1 (p i).1 < 1 ∧
        2*roundCylinderLength t (p i) o < D := by
  classical
  let X := {p : RoundCylinder | p ∈ U ∧ (roundSymmetry o).map p ∈ U ∧
    0 < angularCos o.1 p.1 ∧ angularCos o.1 p.1 < 1 ∧ 2*roundCylinderLength t p o < D}
  let W := Submodule.span ℝ (terminalDirection t o '' X)
  let A := {w : RoundLink | terminalTangential o.1 w ≠ 0}
  have hA : IsOpen A := by
    have hc : Continuous (fun w : RoundLink => terminalTangential o.1 w) := by
      unfold terminalTangential
      fun_prop
    exact isOpen_ne_fun hc continuous_const
  have hfull := span_unit_sphere_patch A hA (nonempty_nonaxial_patch o.1)
  have hW : Submodule.span ℝ (Subtype.val '' A) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    by_contra hnot
    obtain ⟨x,hc,hc',hL,hdir⟩ := exists_short_endpoint_of_direction t o w hw hpos
    have hl : -1 < angularCos o.1 x.1 := by linarith
    have hcos : Continuous (fun y : RoundCylinder => angularCos o.1 y.1) := by
      unfold angularCos
      fun_prop
    have hu : (W : Set (Euc 4))ᶜ ∈ 𝓝 (terminalDirection t o x) :=
      W.closed_of_finiteDimensional.isOpen_compl.mem_nhds (hdir ▸ hnot)
    have hneigh : {y : RoundCylinder | 0 < angularCos o.1 y.1 ∧ angularCos o.1 y.1 < 1 ∧
        2*roundCylinderLength t y o < D ∧ terminalDirection t o y ∉ W} ∈ 𝓝 x := by
      filter_upwards [hcos.continuousAt (Ioi_mem_nhds hc),hcos.continuousAt (Iio_mem_nhds hc'),
        (continuous_const.mul (continuous_roundCylinderLength_left t o)).continuousAt
          (Iio_mem_nhds hL),(continuousAt_terminalDirection t o x hl hc') hu] with y h₁ h₂ h₃ h₄
      exact ⟨h₁,h₂,h₃,h₄⟩
    obtain ⟨y,hs,hy⟩ := (dense_open_symmetric_pairs o hU hD).2.inter_nhds_nonempty hneigh
    exact hy.2.2.2 (Submodule.subset_span (mem_image_of_mem _ ⟨hs.1,hs.2,hy.1,hy.2.1,hy.2.2.1⟩))
  rw [hfull] at hW
  have he : W = ⊤ := top_le_iff.mp hW
  let b₀ := Module.Basis.ofSpan (s := terminalDirection t o '' X) he.ge
  let b' := Module.finBasisOfFinrankEq ℝ (Euc 4) (show Module.finrank ℝ (Euc 4) = 4 by simp)
  let b := b₀.reindex (b₀.indexEquiv b')
  have hb : range b ⊆ terminalDirection t o '' X := by
    rw [show range b = range b₀ from b₀.range_reindex _]
    exact Module.Basis.ofSpan_subset he.ge
  have hm (i : Fin 4) := hb (mem_range_self i)
  choose p hp hdir using hm
  exact ⟨b,p,fun i => ⟨hdir i,hp i⟩⟩

end BryantBlueprint.SphericalEnd
