/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceJordanLevel
import DifferentialGeometry.Topology.PlanarJordan.RegularCurve
import DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies

/-! # The outer circle of a regular planar domain

A circle through a rightmost point of a relatively compact regular domain
bounds a smooth disk containing that connected domain.
-/
set_option autoImplicit false
noncomputable section
open Set Metric Bornology
open scoped ContDiff Manifold Topology
open Schoenflies DifferentialGeometry.Topology.PlanarJordan
namespace RicciFlow.VolumeDichotomy

private theorem right_halfPlane_subset_outside {C : Set Plane} {p : Plane}
    (hmax : ∀ x ∈ C, x 0 ≤ p 0) :
    {x : Plane | p 0 < x 0} ⊆ outside C := by
  let R : Set Plane := {x | p 0 < x 0}
  have hconv : Convex ℝ R :=
    convex_halfSpace_gt
      ({ toFun := fun x : Plane => x 0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Plane →ₗ[ℝ] ℝ).isLinear (p 0)
  have hRc : R ⊆ Cᶜ := fun x hx hc => (hmax x hc).not_gt hx
  have hunbounded : ¬ IsBounded R := by
    intro hb
    obtain ⟨B, hB⟩ := hb.exists_norm_le
    let x : Plane := Plane.mk (max (p 0 + 1) (B + 1)) 0
    have hx : x ∈ R := by
      change p 0 < max (p 0 + 1) (B + 1)
      linarith [le_max_left (p 0 + 1) (B + 1)]
    have hcoord : x 0 ≤ B :=
      (le_abs_self (x 0)).trans ((PiLp.norm_apply_le x 0).trans (hB x hx))
    change max (p 0 + 1) (B + 1) ≤ B at hcoord
    linarith [le_max_right (p 0 + 1) (B + 1)]
  intro x hx
  exact ⟨hRc hx, fun hb => hunbounded
    (hb.subset (hconv.isPreconnected.subset_connectedComponentIn hx hRc))⟩

/-- The circle locally defining the regular boundary through a rightmost point
has the connected domain on its bounded side. -/
theorem subset_inside_of_regular_boundary_of_rightmost
    {O C V : Set Plane} {H : Plane → ℝ} {r : ℝ} {p : Plane}
    (hO : IsOpen O) (hconn : IsPreconnected O)
    (hC : IsSeparating C) (hCO : C ⊆ frontier O) (hpC : p ∈ C)
    (hmax : ∀ x ∈ closure O, x 0 ≤ p 0)
    (hV : IsOpen V) (hpV : p ∈ V)
    (hH : ContDiffOn ℝ ∞ H V)
    (hzero : ∀ x ∈ V, x ∈ C ↔ H x = r)
    (hsublevel : ∀ x ∈ V, x ∈ O ↔ H x < r)
    (hreg : fderiv ℝ H p ≠ 0) : O ⊆ inside C := by
  let f : Plane → ℝ := fun x => r - H x
  have hf : ContDiffOn ℝ ∞ f V := contDiffOn_const.sub hH
  have hzf : ∀ x ∈ V, x ∈ C ↔ f x = 0 := by
    intro x hx
    simpa only [f, sub_eq_zero, eq_comm] using hzero x hx
  have hrf : fderiv ℝ f p ≠ 0 := by
    rw [show f = fun x => r - H x from rfl,
      fderiv_const_sub r]
    simpa using hreg
  have hright := right_halfPlane_subset_outside
    (fun x hx => hmax x (frontier_subset_closure (hCO hx)))
  have hpout : p ∈ closure (outside C ∩ {x | f x < 0}) := by
    rw [_root_.mem_closure_iff]
    intro W hW hpW
    let T : ℝ → Plane := fun t => p + t • Plane.mk 1 0
    have hT : Continuous T := continuous_const.add (continuous_id.smul continuous_const)
    have hz : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
    have hopen : IsOpen (T ⁻¹' (W ∩ V)) := (hW.inter hV).preimage hT
    have hzeroT : (0 : ℝ) ∈ T ⁻¹' (W ∩ V) := by simpa [T] using And.intro hpW hpV
    obtain ⟨t, ht, htpos⟩ := _root_.mem_closure_iff.mp hz _ hopen hzeroT
    have htright : p 0 < (T t) 0 := by
      change 0 < t at htpos
      change p 0 < p 0 + t * 1
      linarith
    have hnot : T t ∉ closure O := fun hx => (hmax _ hx).not_gt htright
    have hgt : r < H (T t) := by
      by_contra hn
      have hle := le_of_not_gt hn
      rcases hle.eq_or_lt with he | hl
      · exact hnot (frontier_subset_closure
          (hCO ((hzero _ ht.2).mpr he)))
      · exact hnot (subset_closure ((hsublevel _ ht.2).mpr hl))
    exact ⟨T t, ht.1, hright htright, by dsimp [f]; linarith⟩
  obtain ⟨W, hW, hpW, hWV, _, hsign, _⟩ :=
    exists_neighborhood_inside_iff_pos_of_regular_defining_function
      hC hV hpC hpV hf hzf hrf hpout
  have hmeet : (O ∩ inside C).Nonempty := by
    have hpcl : p ∈ closure (inside C) := by
      rw [← hC.frontier_inside] at hpC
      exact frontier_subset_closure hpC
    obtain ⟨x, hxW, hxI⟩ := _root_.mem_closure_iff.mp hpcl W hW hpW
    have hxpos := (hsign x hxW).mp hxI
    exact ⟨x, (hsublevel x (hWV hxW)).mpr (by dsimp [f] at hxpos; linarith), hxI⟩
  have hcover : O ⊆ inside C ∪ outside C := by
    rw [inside_union_outside]
    intro x hx hxC
    have hfr := hCO hxC
    rw [hO.frontier_eq] at hfr
    exact hfr.2 hx
  rcases hconn.subset_or_subset hC.isOpen_inside hC.isOpen_outside
      disjoint_inside_outside hcover with hi | ho
  · exact hi
  · obtain ⟨x, hxO, hxI⟩ := hmeet
    exact False.elim (disjoint_left.mp disjoint_inside_outside hxI (ho hxO))


private theorem exists_enclosing_disk_regular_domain_euclidean
    {O U : Set Plane} {H : Plane → ℝ} {r : ℝ}
    (hO : IsOpen O) (hconn : IsConnected O) (hc : IsCompact (closure O))
    (hU : IsOpen U) (hclU : closure O ⊆ U) (hH : ContDiff ℝ ∞ H)
    (hfront : frontier O = {x | x ∈ U ∧ H x = r})
    (hinside : ∀ x ∈ U, x ∈ O ↔ H x < r)
    (hreg : ∀ x, H x = r → fderiv ℝ H x ≠ 0) :
    ∃ e : Plane ≃ₘ[ℝ] Plane, closure O ⊆ e '' closedBall 0 1 ∧
      e '' sphere 0 1 ⊆ frontier O := by
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn
    (hconn.nonempty.mono subset_closure)
    (f := fun x : Plane => x 0) (by fun_prop)
  have hpnot : p ∉ O := by
    intro hpO
    let T : ℝ → Plane := fun t => p + t • Plane.mk 1 0
    have hT : Continuous T := continuous_const.add (continuous_id.smul continuous_const)
    have hz : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
    have hopen : IsOpen (T ⁻¹' O) := hO.preimage hT
    have hzeroT : (0 : ℝ) ∈ T ⁻¹' O := by simpa [T] using hpO
    obtain ⟨t, ht, htpos⟩ := _root_.mem_closure_iff.mp hz _ hopen hzeroT
    have htmax := hmax (subset_closure ht)
    change p 0 + t * 1 ≤ p 0 at htmax
    change 0 < t at htpos
    linarith
  have hpfr : p ∈ frontier O := by
    rw [hO.frontier_eq]
    exact ⟨hp, hpnot⟩
  have hpr : H p = r := (hfront ▸ hpfr).2
  have hlevel : IsCompact {x | x ∈ U ∧ H x = r} := by
    rw [← hfront]
    exact hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨V, γ, hV, hpV, hVU, hγ, hγrange⟩ :=
    exists_isolated_circle_of_compact_regular_level_of_finrank_eq_two
      (by simp [Plane] : Module.finrank ℝ Plane = 2) hU hH.contDiffOn hlevel
      (fun x _ hx => hreg x hx) (hclU hp) hpr
  have hγO : range γ ⊆ frontier O := by
    rw [hγrange, hfront]
    exact fun x hx => ⟨hVU hx.1, hx.2⟩
  have hpγ : p ∈ range γ := by rw [hγrange]; exact ⟨hpV, hpr⟩
  have hsep := jordan_curve_theorem
    (isJordanCurve_range_of_isEmbedding_addCircle one_ne_zero hγ.isEmbedding)
  have hins : O ⊆ inside (range γ) :=
    subset_inside_of_regular_boundary_of_rightmost hO hconn.isPreconnected hsep hγO hpγ
      hmax hV hpV (hH.contDiffOn.mono hVU)
      (by intro x hx; rw [hγrange]; exact ⟨And.right, fun h => ⟨hx,h⟩⟩)
      (fun x hx => hinside x (hVU hx)) (hreg p hpr)
  obtain ⟨e, hes, _, hec⟩ := smooth_schoenflies hγ
  refine ⟨e, ?_, ?_⟩
  · rw [hec]
    exact closure_mono hins
  · rw [hes]
    exact hγO

/-- A relatively compact connected smooth regular planar domain is contained
in a smoothly parametrized closed disk whose boundary belongs to its frontier. -/
theorem exists_enclosing_disk_of_regular_domain_plane
    {O U : Set ℂ} {H : ℂ → ℝ} {r : ℝ}
    (hO : IsOpen O) (hconn : IsConnected O) (hc : IsCompact (closure O))
    (hU : IsOpen U) (hclU : closure O ⊆ U) (hH : ContDiff ℝ ∞ H)
    (hfront : frontier O = {x | x ∈ U ∧ H x = r})
    (hinside : ∀ x ∈ U, x ∈ O ↔ H x < r)
    (hreg : ∀ x, H x = r → fderiv ℝ H x ≠ 0) :
    ∃ e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ,
      closure O ⊆ e '' closedBall 0 1 ∧ e '' sphere 0 1 ⊆ frontier O := by
  let A : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  let O' : Set Plane := A.symm ⁻¹' O
  let U' : Set Plane := A.symm ⁻¹' U
  let H' : Plane → ℝ := H ∘ A.symm
  have hcl : closure O' = A.symm ⁻¹' closure O :=
    A.symm.toHomeomorph.preimage_closure O |>.symm
  have hfr : frontier O' = A.symm ⁻¹' frontier O :=
    A.symm.toHomeomorph.preimage_frontier O |>.symm
  have hreg' (x : Plane) (hx : H' x = r) : fderiv ℝ H' x ≠ 0 := by
    change fderiv ℝ (H ∘ A.symm) x ≠ 0
    rw [fderiv_comp x (hH.differentiable (by simp) _) A.symm.differentiableAt,
      A.symm.fderiv]
    intro hz
    apply hreg (A.symm x) hx
    ext v
    have he := congrArg (fun L : Plane →L[ℝ] ℝ => L (A v)) hz
    simpa using he
  obtain ⟨Φ, hΦc, hΦs⟩ := exists_enclosing_disk_regular_domain_euclidean
    (hO.preimage A.symm.continuous)
    (A.symm.toHomeomorph.isConnected_preimage.mpr hconn)
    (by rw [hcl]; exact A.symm.toHomeomorph.isCompact_preimage.mpr hc)
    (hU.preimage A.symm.continuous)
    (by intro x hx; rw [hcl] at hx; exact hclU hx)
    (hH.comp A.symm.toContinuousLinearEquiv.contDiff)
    (by rw [hfr, hfront]; rfl)
    (fun x hx => hinside (A.symm x) hx) hreg'
  let a := A.toContinuousLinearEquiv.toDiffeomorph
  let e := a.trans (Φ.trans a.symm)
  refine ⟨e, ?_, ?_⟩
  · intro z hz
    have hAz : A z ∈ closure O' := by rw [hcl]; simpa using hz
    obtain ⟨w, hw, hew⟩ := hΦc hAz
    refine ⟨A.symm w, ?_, ?_⟩
    · simpa only [mem_closedBall_zero_iff, A.symm.norm_map] using hw
    · change A.symm (Φ (A (A.symm w))) = z
      simpa only [A.apply_symm_apply, A.symm_apply_apply] using congrArg A.symm hew
  · rintro z ⟨x, hx, rfl⟩
    have hAx : A x ∈ sphere (0 : Plane) 1 := by
      simpa only [mem_sphere_zero_iff_norm, A.norm_map] using hx
    have hmem := hΦs (mem_image_of_mem Φ hAx)
    rw [hfr] at hmem
    exact hmem

end RicciFlow.VolumeDichotomy
