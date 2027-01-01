/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Kahler.AnticanonicalFrames
import RicciFlow.Geometry.Kahler.AnticanonicalRealConnection

/-! # Scalar coordinates of sections of the actual anticanonical line -/
set_option backward.defeqAttrib.useBackward true

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Scalar coordinates on the determinant line are a continuous linear equivalence. -/
def anticanonicalBasisContinuousEquiv
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) : AnticanonicalModel E ≃L[ℂ] ℂ where
  toLinearEquiv := anticanonicalBasisEquiv E b
  continuous_toFun := continuous_eval_const (continuousBasisDet E b)
  continuous_invFun := continuous_id.smul continuous_const

set_option maxHeartbeats 2000000 in
-- Identifying the real and complex dual-bundle charts requires unfolding both atlases.
/-- A section is differentiable at a point precisely when its scalar coordinate is. -/
theorem anticanonicalSection_mdifferentiableAt_iff
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p x : M)
    (hx : x ∈ (chartAt E p).source) (s : ∀ y : M, AnticanonicalBundle E M y) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, AnticanonicalModel E))
        (fun y => (⟨y, s y⟩ : TotalSpace (AnticanonicalModel E) (AnticanonicalBundle E M))) x ↔
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun y => anticanonicalComponent b p y (s y)) x := by
  let e := anticanonicalTrivialization E M p
  let φ := anticanonicalBasisContinuousEquiv b
  let L : AnticanonicalModel E →L[ℝ] ℂ := φ.toContinuousLinearMap.restrictScalars ℝ
  let Li : ℂ →L[ℝ] AnticanonicalModel E := φ.symm.toContinuousLinearMap.restrictScalars ℝ
  have hφ : ContMDiff 𝓘(ℝ, AnticanonicalModel E) 𝓘(ℝ, ℂ) ∞ φ :=
    (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := AnticanonicalModel E) (F := ℂ) L)
  have hiφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, AnticanonicalModel E) ∞ φ.symm :=
    (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := ℂ) (F := AnticanonicalModel E) Li)
  have he : x ∈ e.baseSet := by simpa [e, anticanonicalTrivialization] using hx
  rw [e.mdifferentiableAt_section_iff 𝓘(ℝ, E) s he]
  have heq : (fun y => anticanonicalComponent b p y (s y)) =ᶠ[𝓝 x]
      (fun y => φ ((e ⟨y, s y⟩).2)) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy
    exact anticanonicalComponent_eq_trivialization b p y hy (s y)
  constructor
  · intro hs
    have h := (hφ.mdifferentiableAt (by simp)).comp x hs
    exact h.congr_of_eventuallyEq heq
  · intro hs
    have h := hs.congr_of_eventuallyEq heq.symm
    have hi := (hiφ.mdifferentiableAt (by simp)).comp x h
    exact hi.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (φ.symm_apply_apply ((e ⟨y, s y⟩).2)).symm)

set_option maxHeartbeats 2000000 in
-- Elaboration compares the real and complex total-space charts at each regularity order.
/-- Smoothness of a section is equivalent to smoothness of its scalar component on a chart. -/
theorem anticanonicalSection_contMDiffAt_iff
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p x : M) (n : ℕ∞ω) (hn : n ≤ ∞)
    (hx : x ∈ (chartAt E p).source) (s : ∀ y : M, AnticanonicalBundle E M y) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, AnticanonicalModel E))
        n (fun y => (⟨y, s y⟩ : TotalSpace (AnticanonicalModel E) (AnticanonicalBundle E M))) x ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        n (fun y => anticanonicalComponent b p y (s y)) x := by
  let e := anticanonicalTrivialization E M p
  let φ := anticanonicalBasisContinuousEquiv b
  let L : AnticanonicalModel E →L[ℝ] ℂ := φ.toContinuousLinearMap.restrictScalars ℝ
  let Li : ℂ →L[ℝ] AnticanonicalModel E := φ.symm.toContinuousLinearMap.restrictScalars ℝ
  have hφ : ContMDiff 𝓘(ℝ, AnticanonicalModel E) 𝓘(ℝ, ℂ) ∞ φ :=
    (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := AnticanonicalModel E) (F := ℂ) L)
  have hiφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, AnticanonicalModel E) ∞ φ.symm :=
    (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := ℂ) (F := AnticanonicalModel E) Li)
  have he : x ∈ e.baseSet := by simpa [e, anticanonicalTrivialization] using hx
  let _ : ContMDiffVectorBundle n (AnticanonicalModel E) (AnticanonicalBundle E M) 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.of_le hn
  rw [e.contMDiffAt_section_iff he]
  have heq : (fun y => anticanonicalComponent b p y (s y)) =ᶠ[𝓝 x]
      (fun y => φ ((e ⟨y, s y⟩).2)) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy
    exact anticanonicalComponent_eq_trivialization b p y hy (s y)
  constructor
  · intro hs
    have h := (hφ.contMDiffAt.of_le hn).comp x hs
    exact h.congr_of_eventuallyEq heq
  · intro hs
    have h := hs.congr_of_eventuallyEq heq.symm
    have hi := (hiφ.contMDiffAt.of_le hn).comp x h
    exact hi.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (φ.symm_apply_apply ((e ⟨y, s y⟩).2)).symm)

/-- A scalar component determines an anticanonical vector on its chart. -/
theorem anticanonicalComponent_injective
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p x : M)
    (hx : x ∈ (chartAt E p).source) :
    Function.Injective (anticanonicalComponent b p x) := by
  intro s t h
  let e := anticanonicalTrivialization E M p
  have he : x ∈ e.baseSet := by simpa [e, anticanonicalTrivialization] using hx
  have hc : (e ⟨x, s⟩).2 = (e ⟨x, t⟩).2 :=
    (anticanonicalBasisEquiv E b).injective
      ((anticanonicalComponent_eq_trivialization b p x hx s).symm.trans
        (h.trans (anticanonicalComponent_eq_trivialization b p x hx t)))
  calc
    s = e.symm x ((e ⟨x, s⟩).2) := (e.symm_apply_apply_mk he s).symm
    _ = e.symm x ((e ⟨x, t⟩).2) := congrArg (e.symm x) hc
    _ = t := e.symm_apply_apply_mk he t

omit [FiniteDimensional ℂ E] in
/-- The global connection differentiates in the fixed frame centered at its evaluation point. -/
theorem anticanonicalGlobalConnection_apply
    (a : ∀ y : M, TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ)
    (s : ∀ y : M, AnticanonicalBundle E M y) (x : M) (X : TangentSpace 𝓘(ℝ, E) x) :
    anticanonicalGlobalConnection E M a s x X =
      (anticanonicalTrivialization E M x).symmL ℝ
        (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) x
        (mvfderiv 𝓘(ℝ, E) (fun y =>
          (anticanonicalTrivialization E M x).continuousLinearMapAt ℝ
            (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) y (s y)) x X) +
      a x X • s x := rfl

set_option maxHeartbeats 2000000 in
-- The model and the actual dual exterior-power fiber have distinct bundle instances.
/-- The centered frame sends the connection to the derivative of its model coefficient,
plus the scalar connection form. -/
theorem anticanonicalGlobalConnection_component_model
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (a : ∀ y : M, TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ)
    (s : ∀ y : M, AnticanonicalBundle E M y) (x : M) (X : TangentSpace 𝓘(ℝ, E) x) :
    anticanonicalComponent b x x (anticanonicalGlobalConnection E M a s x X) =
      anticanonicalBasisEquiv E b
        (mvfderiv 𝓘(ℝ, E) (fun y =>
          (anticanonicalTrivialization E M x).continuousLinearMapAt ℝ
            (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) y (s y)) x X) +
      a x X * anticanonicalComponent b x x (s x) := by
  let e := anticanonicalTrivialization E M x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hflat (u : AnticanonicalModel E) :
      anticanonicalComponent b x x
        (e.symmL ℝ (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) x u) =
        anticanonicalBasisEquiv E b u := by
    rw [anticanonicalComponent_eq_trivialization b x x (mem_chart_source E x)]
    change anticanonicalBasisEquiv E b
      ((e ⟨x, e.symmL ℝ (F := AnticanonicalModel E)
        (E := AnticanonicalBundle E M) x u⟩).2) = _
    rw [e.symmL_apply (R := ℝ) (F := AnticanonicalModel E)
      (E := AnticanonicalBundle E M) he]
    exact congrArg (anticanonicalBasisEquiv E b) (congrArg Prod.snd (e.apply_mk_symm he u))
  rw [anticanonicalGlobalConnection_apply]
  change (_ + _ : AnticanonicalBundle E M x) _ = _
  rw [add_apply, smul_apply]
  change _ + a x X * anticanonicalComponent b x x (s x) = _
  exact congrArg (fun c : ℂ => c + a x X * anticanonicalComponent b x x (s x)) (hflat _)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mvfderiv_clm_comp {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : M → F) (x : M)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
    mvfderiv 𝓘(ℝ, E) (fun y => L (f y)) x = L.comp (mvfderiv 𝓘(ℝ, E) f x) := by
  change mvfderiv 𝓘(ℝ, E) (L ∘ f) x = _
  unfold mvfderiv
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hf, mfderiv_eq_fderiv, L.fderiv]
  ext v
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 2000000 in
-- Elaboration compares the centered bundle covariant derivative with its complex coordinate.
/-- In the centered anticanonical frame the genuine global connection has scalar form `ds+a s`. -/
theorem anticanonicalGlobalConnection_component
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (a : ∀ y : M, TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ)
    (s : ∀ y : M, AnticanonicalBundle E M y) (x : M) (X : TangentSpace 𝓘(ℝ, E) x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, AnticanonicalModel E))
      (fun y => (⟨y, s y⟩ : TotalSpace (AnticanonicalModel E) (AnticanonicalBundle E M))) x) :
    anticanonicalComponent b x x (anticanonicalGlobalConnection E M a s x X) =
      mvfderiv 𝓘(ℝ, E) (fun y => anticanonicalComponent b x y (s y)) x X +
      a x X * anticanonicalComponent b x x (s x) := by
  let e := anticanonicalTrivialization E M x
  let f : M → AnticanonicalModel E := fun y =>
    e.continuousLinearMapAt ℝ (F := AnticanonicalModel E) (E := AnticanonicalBundle E M) y (s y)
  let L : AnticanonicalModel E →L[ℝ] ℂ :=
    (anticanonicalBasisContinuousEquiv b).toContinuousLinearMap.restrictScalars ℝ
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, AnticanonicalModel E) f x := by
    apply ((e.mdifferentiableAt_section_iff 𝓘(ℝ, E) s he).mp hs).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ (F := AnticanonicalModel E)
      (E := AnticanonicalBundle E M) hy (s y)
  have heq : (fun y => anticanonicalComponent b x y (s y)) =ᶠ[𝓝 x] (fun y => L (f y)) := by
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    rw [anticanonicalComponent_eq_trivialization b x y hy]
    change anticanonicalBasisEquiv E b ((e ⟨y, s y⟩).2) =
      anticanonicalBasisEquiv E b (e.continuousLinearMapAt ℝ (F := AnticanonicalModel E)
        (E := AnticanonicalBundle E M) y (s y))
    rw [e.continuousLinearMapAt_apply_of_mem ℝ (F := AnticanonicalModel E)
      (E := AnticanonicalBundle E M) (by simpa [e, anticanonicalTrivialization] using hy)]
  have hcongr : mvfderiv 𝓘(ℝ, E) (fun y => anticanonicalComponent b x y (s y)) x =
      mvfderiv 𝓘(ℝ, E) (fun y => L (f y)) x := by
    ext Y
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ => A Y)
      (heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)))
  have hd := mvfderiv_clm_comp L f x hf
  rw [anticanonicalGlobalConnection_component_model]
  congr 1
  exact (congrArg (fun A => A X) (hcongr.trans hd)).symm

end RicciFlow.Geometry.Kahler
