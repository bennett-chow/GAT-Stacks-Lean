/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.UniformExistence
import RicciFlow.Analysis.ODE.CompactLocalization
import RicciFlow.Topology.UniformSpace.CompactFamilyBounds

/-! Actual finite-time families for compactly supported parameter-dependent fields. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped NNReal ContDiff

namespace ParametricODE

variable {P W E : Type*} [TopologicalSpace P] [TopologicalSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem stateDerivative (F : ℝ → E → E) (hF : ContDiff ℝ 1 (uncurry F))
    (t : ℝ) (z : E) :
    HasFDerivAt (F t)
      ((fderiv ℝ (uncurry F) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z := by
  have hh : HasFDerivAt (fun x : E => (t, x)) (ContinuousLinearMap.inr ℝ ℝ E) z := by
    have heq : ContinuousLinearMap.inr ℝ ℝ E =
        (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) := by ext v <;> rfl
    rw [heq]
    exact (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact (hF.differentiable (by norm_num) (t, z)).hasFDerivAt.comp z hh

/-- A fixed compact support produces actual nearby solutions on any prescribed finite interval.
All constants and neighborhoods are chosen before the parameter and initial label. -/
theorem exists_family_of_compact_support (F : P → ℝ → E → E) (ξ : P → W → E)
    (p₀ : P) {W₀ K : Set W} (hW₀ : IsOpen W₀) (hK : IsCompact K) (hKW : K ⊆ W₀)
    (hξ : ContinuousOn (fun q : P × W => ξ q.1 q.2) (univ ×ˢ W₀))
    (hF : ∀ p, ContDiff ℝ 1 (uncurry (F p)))
    (hc : Continuous (fun q : P × (ℝ × E) => F q.1 q.2.1 q.2.2))
    (hd : Continuous (fun q : P × (ℝ × E) => fderiv ℝ (uncurry (F q.1)) q.2))
    {C : Set (ℝ × E)} (hC : IsCompact C)
    (hFC : ∀ p, tsupport (uncurry (F p)) ⊆ C) (T : ℝ≥0) (hT : 0 < T) :
    ∃ U : Set P, ∃ V : Set W, IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ K ⊆ V ∧ V ⊆ W₀ ∧
      ∃ R₀ M L : ℝ≥0, 0 < R₀ ∧ 0 < M ∧ 0 < L ∧
      (∀ p ∈ U, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z, ‖F p t z‖ ≤ M) ∧
      (∀ p ∈ U, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z, ‖fderiv ℝ (F p t) z‖ ≤ L) ∧
      ∃ γ : U → V → ℝ → E,
        (∀ p w, γ p w 0 = ξ p w) ∧
        (∀ p w, Continuous (γ p w)) ∧
        (∀ p w, ∀ t ∈ Ioo (-(T : ℝ)) T,
          HasDerivAt (γ p w) (F p t (γ p w t)) t) ∧
        (∀ p w, ∀ t ∈ Icc (-(T : ℝ)) T, ‖γ p w t‖ ≤ R₀ + M * |t|) ∧
        (∀ (p : U) (w : V) (α : ℝ → E), α 0 = ξ p w →
          (∀ t ∈ Ioo (-(T : ℝ)) T, HasDerivAt α (F p t (α t)) t) →
          EqOn α (γ p w) (Ioo (-(T : ℝ)) T)) := by
  let Q : Set E := Prod.snd '' C
  have hQ : IsCompact Q := hC.image continuous_snd
  have hz (p : P) (t : ℝ) (z : E) (h : z ∉ Q) : (t, z) ∉ C := by
    intro hm
    exact h ⟨(t, z), hm, rfl⟩
  obtain ⟨m, hm, U₁, hU₁, hp₁, hb₁⟩ :=
    ContinuousOn.exists_norm_lt_of_support_subset (H := F) hc.continuousOn isOpen_univ
      (p := p₀) (I := Icc (-(T : ℝ)) T) isCompact_Icc hQ
      (fun _ _ _ _ => mem_univ _) (by
        intro p t _ z h
        exact image_eq_zero_of_notMem_tsupport (f := uncurry (F p))
          (fun hh => hz p t z h (hFC p hh)))
  obtain ⟨l, hl, U₂, hU₂, hp₂, hb₂⟩ :=
    ContinuousOn.exists_norm_lt_of_support_subset
      (H := fun p t z => fderiv ℝ (uncurry (F p)) (t, z)) hd.continuousOn isOpen_univ
      (p := p₀) (I := Icc (-(T : ℝ)) T) isCompact_Icc hQ
      (fun _ _ _ _ => mem_univ _) (by
        intro p t _ z h
        exact fderiv_of_notMem_tsupport ℝ (fun hh => hz p t z h (hFC p hh)))
  obtain ⟨r, hr, U₃, V, hU₃, hV, hp₃, hKV, hb₃⟩ :=
    hξ.exists_norm_lt_on_open_prod (isOpen_univ.prod hW₀) (p := p₀) hK
      (fun w hw => ⟨mem_univ _, hKW hw⟩)
  let U := U₁ ∩ U₂ ∩ U₃
  have hp : p₀ ∈ U := ⟨⟨hp₁, hp₂⟩, hp₃⟩
  have hVW : V ⊆ W₀ := fun w hw => (hb₃ p₀ hp₃ w hw).1.2
  let R₀ : ℝ≥0 := ⟨r, hr.le⟩
  let M : ℝ≥0 := ⟨m, hm.le⟩
  let L : ℝ≥0 := ⟨l, hl.le⟩
  have hbound : ∀ p ∈ U, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z, ‖F p t z‖ ≤ M :=
    fun p hp t ht z => (hb₁ p hp.1.1 t ht z).le
  have hderiv : ∀ p ∈ U, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z,
      ‖fderiv ℝ (F p t) z‖ ≤ L := by
    intro p hp t ht z
    rw [(stateDerivative (F p) (hF p) t z).fderiv]
    calc
      ‖(fderiv ℝ (uncurry (F p)) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
          ≤ ‖fderiv ℝ (uncurry (F p)) (t, z)‖ *
            ‖ContinuousLinearMap.inr ℝ ℝ E‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (uncurry (F p)) (t, z)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
      _ ≤ L := (hb₂ p hp.1.2 t ht z).le
  refine ⟨U, V, (hU₁.inter hU₂).inter hU₃, hV, hp, hKV, hVW,
    R₀, M, L, hr, hm, hl, hbound, hderiv, ?_⟩
  exact exists_solution_family_of_global_bounds (fun p : U => F p)
    (fun (p : U) (w : V) => ξ p w) R₀ M L T hT
    (fun p w => (hb₃ p p.property.2 w w.property).2.le)
    (fun p z => ((hF p).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (fun p t _ z => (stateDerivative (F p) (hF p) t z).differentiableAt)
    (fun p t ht z => hbound p p.property t ht z)
    (fun p t ht z => hderiv p p.property t ht z)

end ParametricODE
