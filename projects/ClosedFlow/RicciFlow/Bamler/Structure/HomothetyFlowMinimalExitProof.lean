/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeRadialSweepCaptureSplit
import RicciFlow.Bamler.Structure.HomothetyFlowDomainSmoothSplit

/-! # Box 2.18, (Cp-1): the minimal exit time along a curve is attained

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (route J457, J516).
The target is (Cp-1) `HomothetyFlowMinimalExitStatement` (`ConeRadialSweepCaptureSplit.lean`).
Write `W = -2∇f` (`coneRadialHomothetyField`), `D_t` (`homothetyFlowDomain`), `J(x)` for the
maximal interval of the integral curve of `W` through `x` and `Ω = {(x, t) : t ∈ J(x)}` for the
domain of the maximal flow (TauCeti).

* `homothetyFlowMinimalExit`: (Cp-1), PROVED. `D_t = {x : (x, t) ∈ Ω}` for `t ≥ 0`
  (`homothetyFlowDomain_eq_preimage`, J514), and `Ω` is open. With `K = σ([0, 1])` compact, the
  set `G = {t : K × {t} ⊆ Ω}` is open (tube lemma), so `B = [0, T] \ G` is compact; it contains
  `T` (the failing `s`) and not `0` (`0 ∈ J(x)`). Then `τ₀ = inf B ∈ B` lies in `(0, T]`,
  `[0, τ₀) ⊆ G`, and some `x = σ s₀ ∈ K` has `τ₀ ∉ J(x)`. Since `J(x)` is an interval containing
  `[0, τ₀)` but not `τ₀`, `τ₀ = sup J(x)`, and the maximal curve through `x` has no cluster point
  as `t → τ₀⁻` (`not_mapClusterPt_nhdsLT_maximalIntegralCurve`). The openness hypothesis of the
  statement is not needed: it follows from the openness of `Ω`.
* `coneRadialSweepCapture_of_lipChild`: (Sw-cap) `ConeRadialSweepCaptureStatement` over (Cp-3)
  `HomothetyFlowCurveLipschitzStatement` alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- **(Cp-1) `HomothetyFlowMinimalExitStatement`, PROVED.** The first time `τ₀ ∈ (0, T]` at
which some `σ s` leaves the domain of the maximal flow of `W = -2∇f` is attained, by the tube
lemma for the compact `σ([0, 1])` and the open maximal flow domain; the maximal curve through
`σ s₀` then escapes at `τ₀ = sup J(σ s₀)`. -/
theorem homothetyFlowMinimalExit : HomothetyFlowMinimalExitStatement := by
  intro n M _ _ _ _ g f _ σ T hT hσ hbad
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  set v := coneRadialHomothetyField g f with hvdef
  set Ω := TauCeti.maximalIntegralCurveFlowDomain v with hΩ
  have hΩo : IsOpen Ω := TauCeti.isOpen_maximalIntegralCurveFlowDomain hv
  set K := σ '' Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hσ
  -- the good times `G = {t : K × {t} ⊆ Ω}` form an open set (tube lemma)
  set G := {t : ℝ | ∀ y ∈ K, (y, t) ∈ Ω} with hG
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    refine hKc.eventually_forall_of_forall_eventually (x₀ := t) (P := fun t y => (y, t) ∈ Ω) ?_
    intro y hy
    exact continuous_swap.continuousAt.preimage_mem_nhds (hΩo.mem_nhds (ht y hy))
  have hG0 : (0 : ℝ) ∈ G := fun y _ => zero_mem_maximalIntegralCurveInterval (hv y)
  have hD : ∀ (t : ℝ) (y : M), 0 ≤ t → (y ∈ homothetyFlowDomain g f t ↔ (y, t) ∈ Ω) := by
    intro t y ht
    rw [homothetyFlowDomain_eq_preimage g f ht]
    rfl
  -- the bad times `B = [0, T] \ G`: compact, containing `T`
  set B := Icc 0 T ∩ Gᶜ with hB
  have hBc : IsCompact B := isCompact_Icc.inter_right hGo.isClosed_compl
  have hTB : T ∈ B := by
    refine ⟨⟨hT.le, le_rfl⟩, fun hTG => ?_⟩
    obtain ⟨s, hs, hsT⟩ := hbad
    exact hsT ((hD T (σ s) hT.le).2 (hTG (σ s) (mem_image_of_mem σ hs)))
  have hBbdd : BddBelow B := ⟨0, fun x hx => hx.1.1⟩
  set τ₀ := sInf B with hτ₀
  have hτ₀B : τ₀ ∈ B := hBc.sInf_mem ⟨T, hTB⟩
  have hτ₀pos : 0 < τ₀ := by
    refine lt_of_le_of_ne hτ₀B.1.1 fun h => hτ₀B.2 ?_
    rw [← h]
    exact hG0
  have hτ₀T : τ₀ ≤ T := hτ₀B.1.2
  have hbefore : ∀ t ∈ Ico 0 τ₀, t ∈ G := by
    intro t ht
    by_contra htG
    exact absurd (csInf_le hBbdd ⟨⟨ht.1, ht.2.le.trans hτ₀T⟩, htG⟩) (not_le.mpr ht.2)
  obtain ⟨x, ⟨s₀, hs₀, rfl⟩, hxτ₀⟩ : ∃ x ∈ K, (x, τ₀) ∉ Ω := by
    by_contra h
    push Not at h
    exact hτ₀B.2 h
  refine ⟨s₀, hs₀, τ₀, ⟨hτ₀pos, hτ₀T⟩, fun s hs t ht => ?_, ?_⟩
  · exact (hD t (σ s) ht.1).2 (hbefore t ht (σ s) (mem_image_of_mem σ hs))
  -- the maximal interval through `σ s₀` has supremum `τ₀`
  set J := maximalIntegralCurveInterval v (σ s₀) with hJ
  have hJ0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv (σ s₀))
  have hτ₀J : τ₀ ∉ J := hxτ₀
  have hsub : Ico 0 τ₀ ⊆ J := fun t ht => hbefore t ht (σ s₀) (mem_image_of_mem σ hs₀)
  have hsup : J ⊆ Iic τ₀ := by
    intro t ht
    by_contra hlt
    exact hτ₀J (ordConnected_maximalIntegralCurveInterval.out hJ0 ht
      ⟨hτ₀pos.le, (not_le.mp hlt).le⟩)
  have hlub : IsLUB J τ₀ := (isLUB_Ico hτ₀pos).of_subset_of_superset isLUB_Iic hsub hsup
  refine ⟨maximalIntegralCurve v (σ s₀), maximalIntegralCurve_zero hJ0,
    (isMIntegralCurveOn_maximalIntegralCurve hv).mono hsub, fun b => ?_⟩
  exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hv hJ0 hlub b

/-- **(Sw-cap) `ConeRadialSweepCaptureStatement` over (Cp-3) alone**: (Cf-1) is
`homothetyFlowDomainSmooth` (J514), (Cp-1) is `homothetyFlowMinimalExit` and (Cp-2) is proved
in `coneRadialSweepCapture_of_openChildren`. -/
theorem coneRadialSweepCapture_of_lipChild (h3 : HomothetyFlowCurveLipschitzStatement) :
    ConeRadialSweepCaptureStatement :=
  coneRadialSweepCapture_of_openChildren homothetyFlowDomainSmooth homothetyFlowMinimalExit h3

end RicciFlow.Bamler.Structure
