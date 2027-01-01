/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.PartialMfderiv.Basic

/-! # Spatial derivatives within arbitrary manifold parameter domains -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Bundle.Parameter
/-- Spatial directional differentiation preserves joint smoothness within any manifold
  parameter set;
only the spatial domain is required to be open. -/
theorem contMDiffWithinAt_partial_mvfderiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {J : Set P} {u : Set M} (hu : IsOpen u)
    {F : P × M → ℝ} {X : (x : M) → TangentSpace I x}
    {t : P} {x : M} (ht : t ∈ J) (hx : x ∈ u)
    (hF : ContMDiffWithinAt (IP.prod I) 𝓘(ℝ, ℝ)
      ∞ F (J ×ˢ u) (t, x))
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E))
      ∞ (T% X) x) :
    ContMDiffWithinAt (IP.prod I) 𝓘(ℝ, ℝ)
      ∞
      (fun p : P × M =>
        mvfderiv (I := I) (fun y : M => F (p.1, y)) p.2 (X p.2))
      (J ×ˢ u) (t, x) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let XcoordM : M → E := fun y => e.continuousLinearMapAt ℝ y (X y)
  let Xcoord : P × M → E := fun p => XcoordM p.2
  have hXcoordM :
      ContMDiffAt I 𝓘(ℝ, E) ∞ XcoordM x := by
    have hXTop :
        ContMDiffAt I 𝓘(ℝ, E) ∞
          (fun y : M => (e ⟨y, X y⟩).2) x := by
      simpa [e] using
        (e.contMDiffAt_section_iff
          (s := fun y : M => X y)
          (x₀ := x)
          (by
            simp [e])).mp hX
    refine hXTop.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds (by
        simp [e])] with y hy
    have hcoe : ⇑(e.linearMapAt ℝ y) = fun z => (e ⟨y, z⟩).2 :=
      e.coe_linearMapAt_of_mem (R := ℝ) hy
    simp [XcoordM, Bundle.Trivialization.continuousLinearMapAt_apply, hcoe]
  have hXcoord :
      ContMDiffWithinAt (IP.prod I) 𝓘(ℝ, E)
        ∞ Xcoord (J ×ˢ u) (t, x) := by
    exact (hXcoordM.comp (t, x)
      (contMDiffAt_snd (I := IP) (J := I)
        (p := (t, x)))).contMDiffWithinAt
  have harg :
      ContMDiffWithinAt ((IP.prod I).prod I)
        (IP.prod I) ∞
        (fun q : (P × M) × M => (q.1.1, q.2))
        ((J ×ˢ u) ×ˢ u) ((t, x), x) := by
    exact (contMDiffWithinAt_fst.fst).prodMk contMDiffWithinAt_snd
  have hmaps :
      Set.MapsTo (fun q : (P × M) × M => (q.1.1, q.2))
        ((J ×ˢ u) ×ˢ u) (J ×ˢ u) := by
    intro q hq
    exact ⟨hq.1.1, hq.2⟩
  have hFprod :
      ContMDiffWithinAt ((IP.prod I).prod I) 𝓘(ℝ, ℝ)
        ∞
        (fun q : (P × M) × M => F (q.1.1, q.2))
        ((J ×ˢ u) ×ˢ u) ((t, x), x) :=
    hF.comp ((t, x), x) harg hmaps
  have hApply :=
    ContMDiffWithinAt.mfderivWithin_apply
      (I := I) (I' := 𝓘(ℝ, ℝ))
      (f := fun (p : P × M) (y : M) => F (p.1, y))
      (g := fun p : P × M => p.2)
      (g₁ := fun p : P × M => p)
      (g₂ := Xcoord)
      (t := J ×ˢ u) (u := u) (v := J ×ˢ u)
      (x₀ := (t, x))
      (n := ∞) (m := ∞)
      hFprod contMDiffWithinAt_snd contMDiffWithinAt_id hXcoord
      (by simp) (Set.mapsTo_id _) ⟨ht, hx⟩
      (fun q hq => hq.2) hu.uniqueMDiffOn
  apply hApply.congr_of_eventuallyEq_of_mem
  · have hbase :
        {p : P × M | p.2 ∈ e.baseSet} ∈ 𝓝 (t, x) := by
      exact (continuous_snd.tendsto (t, x)).eventually
        (e.open_baseSet.mem_nhds (by simp [e]))
    filter_upwards [Filter.mem_inf_of_left hbase, self_mem_nhdsWithin] with p hp hpJu
    have hp_source : p.2 ∈ (chartAt H x).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hp
    have hf_source : F (p.1, p.2) ∈
        (chartAt ℝ (F (t, x))).source := by
      rw [chartAt_self_eq]
      exact Set.mem_univ _
    rw [inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, ℝ))
      (f := fun p : P × M => p.2)
      (g := fun p : P × M => F (p.1, p.2))
      (ϕ := fun p : P × M =>
        mfderivWithin I 𝓘(ℝ, ℝ) (fun y : M => F (p.1, y)) u p.2)
      hp_source hf_source]
    rw [mfderivWithin_of_isOpen hu hpJu.2]
    have htarget :
        (tangentBundleCore 𝓘(ℝ, ℝ) ℝ).coordChange
          (achart ℝ (F (p.1, p.2))) (achart ℝ (F (t, x)))
            (F (p.1, p.2)) = (1 : ℝ →L[ℝ] ℝ) := by
      simp
    have hsource :=
      (TangentBundle.symmL_trivializationAt_eq_core
        (𝕜 := ℝ) (I := I) (b₀ := x) (b := p.2) hp_source).symm
    have hcancel :
        e.symmL ℝ p.2 (Xcoord p) = X p.2 := by
      exact e.symmL_continuousLinearMapAt (R := ℝ) hp (X p.2)
    rw [htarget]
    erw [hsource]
    change
      (mfderiv I 𝓘(ℝ, ℝ) (fun y : M => F (p.1, y)) p.2) (X p.2) =
        (mfderiv I 𝓘(ℝ, ℝ) (fun y : M => F (p.1, y)) p.2)
          (e.symmL ℝ p.2 (Xcoord p))
    rw [hcancel]
  · exact ⟨ht, hx⟩

end RicciFlow.Bundle.Parameter
