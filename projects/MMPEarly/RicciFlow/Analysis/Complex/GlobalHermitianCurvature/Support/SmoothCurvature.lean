/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.ChartFramePullback

/-! Smooth native curvature and its geometric exterior derivative. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof

namespace HermitianCurvatureCandidates
universe uE uM uF uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The compatible real smooth structure of the original complex manifold. -/
local instance curvatureRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := compatibleRealIsManifold

/-- Smoothness of a genuine local pullback requires only smoothness at the point
and equality near that point, not an extension of the local weight. -/
theorem contMDiffAt_local_chart_pullback {k : ℕ} (L : E ≃L[ℂ] Model k) (x : M)
    (ρ : RawTwoForm (E := E) (M := M)) (β : Model k → RealForm k 2)
    (hβ : ContDiffAt ℝ ∞ β (linearChart L x x))
    (hρ : ∀ᶠ p in 𝓝 x, ρ p = (β (linearChart L x p)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model k) (linearChart L x) p)) :
    ContMDiffAt 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) p (ρ p)) x := by
  let Lr : E →L[ℝ] Model k := (L : E →L[ℂ] Model k).restrictScalars ℝ
  rw [Bundle.Trivialization.contMDiffAt_section_iff
    (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Bundle.Trivial M ℝ)) x) (mem_baseSet_trivializationAt _ _ x)]
  have hs := (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  have hc := (isStandardChartFor_linearChart L x).1.contMDiffAt
    ((linearChart L x).open_source.mem_nhds (mem_linearChart_source L x))
  have h1 := hβ.contMDiffAt.comp x hc
  have h2 := ((ContinuousAlternatingMap.compContinuousLinearMapCLM Lr :
      RealForm k 2 →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)).contDiff.contMDiff
        (n := ∞)).contMDiffAt.comp x h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hs, hρ] with p hp hpe
  rw [hpe]
  exact trivialization_linearChart_pullback L x
    (fun y => (β (linearChart L x y)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model k) (linearChart L x) y)) β (fun _ _ => rfl) hp

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- The full frame law fixes the expression in each original chart near its centre. -/
theorem rawCurvature_local_formula
    (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) (x : M)
    {p : M} (hp : p ∈ (linearChart qE x).source ∩ (trivializationAt F V x).baseSet) :
    rawCurvature h qE qF p =
      (ddC (chartWeight h qE qF x) (linearChart qE x p)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart qE x) p) := by
  let e := linearChart qE x
  let W := e.target ∩ e.symm ⁻¹' (trivializationAt F V x).baseSet
  have hW : IsOpen W := e.isOpen_inter_preimage_symm (trivializationAt F V x).open_baseSet
  have hWmap : MapsTo e.symm W (trivializationAt F V x).baseSet := fun _ hy => hy.2
  have ha := (linearChart_symm_complex qE x).mono (inter_subset_left : W ⊆ e.target)
  have hs := (chartFrame_contMDiffOn (V := V) qF x).comp ha hWmap
  have hz : e p ∈ W := ⟨e.map_source hp.1, by simpa only [mem_preimage, e.left_inv hp.1] using hp.2⟩
  have heq := rawCurvature_frameLaw h hh qE qF hW e.symm ha
    (fun y => chartFrame qF x (e.symm y)) hs
    (fun y hy => chartFrame_ne_zero qF x (e.symm y) hy.2) hz
  rw [e.left_inv hp.1] at heq
  have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) :=
    ⟨(isStandardChartFor_linearChart qE x).1.mdifferentiableOn (by simp),
      (isStandardChartFor_linearChart qE x).2.1.mdifferentiableOn (by simp)⟩
  have hinv := hd.symm_comp_deriv hp.1
  apply ContinuousAlternatingMap.ext
  intro v
  have hval := congrArg (fun T : RealForm (Module.finrank ℂ E) 2 =>
    T (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e p (v i))) heq
  have hv : (fun i => mfderiv 𝓘(ℝ, Model (Module.finrank ℂ E)) 𝓘(ℝ, E) e.symm (e p)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e p (v i))) = v := by
    funext i
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p => A (v i)) hinv
  exact (congrArg (rawCurvature h qE qF p) hv).symm.trans hval

/-- Local smoothness is derived for the raw global form, before bundling it. -/
theorem rawCurvature_smooth
    (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) :
    ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (rawCurvature h qE qF x)) := by
  intro x
  let e := linearChart qE x
  let W := e.target ∩ e.symm ⁻¹' (trivializationAt F V x).baseSet
  have hW := e.isOpen_inter_preimage_symm (trivializationAt F V x).open_baseSet
  have hx : e x ∈ W := ⟨e.map_source (mem_linearChart_source qE x), by
    simpa only [mem_preimage, e.left_inv (mem_linearChart_source qE x)] using
      mem_baseSet_trivializationAt F V x⟩
  have hφ : ContDiffOn ℝ ∞ (chartWeight h qE qF x) W :=
    contDiffOn_comp_symm_of_standardChart (isStandardChartFor_linearChart qE x)
      (frameLogWeight_contMDiffOn h qF x)
  apply contMDiffAt_local_chart_pullback qE x (rawCurvature h qE qF)
    (ddC (chartWeight h qE qF x)) ((contDiffOn_ddC hW hφ).contDiffAt (hW.mem_nhds hx))
  filter_upwards [e.open_source.mem_nhds (mem_linearChart_source qE x),
    (trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x)] with p hp hb
  exact rawCurvature_local_formula h hh qE qF x ⟨hp, hb⟩

/-- The actual smooth global curvature on the original manifold. -/
def nativeCurvature (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) :
    DifferentialForm 𝓘(ℝ, E) M 2 := ⟨rawCurvature h qE qF, rawCurvature_smooth h hh qE qF⟩

/-- The original arbitrary dependent-frame identity holds for the produced smooth form. -/
theorem nativeCurvature_frameLaw (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) :
    FrameLaw h (nativeCurvature h hh qE qF) := by
  intro n U hU a ha s hs hsn z hz
  exact rawCurvature_frameLaw h hh qE qF hU a ha s hs hsn hz

/-- Closedness is obtained from the actual local exterior derivative complex. -/
theorem nativeCurvature_closed (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) :
    DifferentialForm.exteriorDerivative (nativeCurvature h hh qE qF) = 0 := by
  apply ContMDiffSection.ext
  intro x
  let e := linearChart qE x
  let D := e.source ∩ (trivializationAt F V x).baseSet
  let W := e.target ∩ e.symm ⁻¹' (trivializationAt F V x).baseSet
  have hD := e.open_source.inter (trivializationAt F V x).open_baseSet
  have hW := e.isOpen_inter_preimage_symm (trivializationAt F V x).open_baseSet
  have hxD : x ∈ D := ⟨mem_linearChart_source qE x, mem_baseSet_trivializationAt F V x⟩
  have hxW : e x ∈ W := ⟨e.map_source hxD.1, by
    simpa only [mem_preimage, e.left_inv hxD.1] using hxD.2⟩
  have hφ : ContDiffOn ℝ ∞ (chartWeight h qE qF x) W :=
    contDiffOn_comp_symm_of_standardChart (isStandardChartFor_linearChart qE x)
      (frameLogWeight_contMDiffOn h qF x)
  have hd := DifferentialForm.exteriorDerivative_eq_of_eqOn_pullback hD
    ((isStandardChartFor_linearChart qE x).1.mono (inter_subset_left : D ⊆ e.source))
    (nativeCurvature h hh qE qF) (ddC (chartWeight h qE qF x))
    (fun p hp => rawCurvature_local_formula h hh qE qF x hp) hxD
    (((contDiffOn_ddC hW hφ).contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp))
  rw [hd, extDeriv_ddC hW hφ hxW]
  ext v
  rfl

/-- Pairwise J-invariance is the actual Hessian symmetry identity in a holomorphic chart. -/
theorem nativeCurvature_real11 (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) :
    Real11 (nativeCurvature h hh qE qF) := by
  intro x v w
  let e := linearChart qE x
  let W := e.target ∩ e.symm ⁻¹' (trivializationAt F V x).baseSet
  have hx := mem_linearChart_source qE x
  have hW := e.isOpen_inter_preimage_symm (trivializationAt F V x).open_baseSet
  have hxW : e x ∈ W := ⟨e.map_source hx, by
    simpa only [mem_preimage, e.left_inv hx] using mem_baseSet_trivializationAt F V x⟩
  have hφ : ContDiffOn ℝ ∞ (chartWeight h qE qF x) W :=
    contDiffOn_comp_symm_of_standardChart (isStandardChartFor_linearChart qE x)
      (frameLogWeight_contMDiffOn h qF x)
  let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x
  have hvw : (fun i : Fin 2 => D (![canonicalRealTangentJ x v,
      canonicalRealTangentJ x w] i)) =
      ![complexJ _ (D v), complexJ _ (D w)] := by
    funext i
    fin_cases i
    · exact (isStandardChartFor_linearChart qE x).2.2 x hx v
    · exact (isStandardChartFor_linearChart qE x).2.2 x hx w
  have hplain : (fun i : Fin 2 => D (![v, w] i)) = ![D v, D w] := by
    funext i
    fin_cases i <;> rfl
  calc
    _ = ddC (chartWeight h qE qF x) (e x)
        ![complexJ _ (D v), complexJ _ (D w)] :=
      congrArg (ddC (chartWeight h qE qF x) (e x)) hvw
    _ = ddC (chartWeight h qE qF x) (e x) ![D v, D w] :=
      ddC_complexJ (hφ.contDiffAt (hW.mem_nhds hxW)) _ _
    _ = _ := (congrArg (ddC (chartWeight h qE qF x) (e x)) hplain).symm

/-- All three defining geometric conclusions for the constructed native form. -/
theorem nativeCurvature_law (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) :
    CurvatureLaw h (nativeCurvature h hh qE qF) :=
  ⟨nativeCurvature_frameLaw h hh qE qF, nativeCurvature_closed h hh qE qF,
    nativeCurvature_real11 h hh qE qF⟩

omit [IsScalarTower ℝ ℂ F] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The frame law determines any candidate form in a genuine local frame. -/
theorem frameLaw_local_formula
    (h : Metric (E := E) (F := F) (V := V))
    (R : DifferentialForm 𝓘(ℝ, E) M 2) (hR : FrameLaw h R)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) (x : M)
    {p : M} (hp : p ∈ (linearChart qE x).source ∩ (trivializationAt F V x).baseSet) :
    R p =
      (ddC (chartWeight h qE qF x) (linearChart qE x p)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (linearChart qE x) p) := by
  let e := linearChart qE x
  let W := e.target ∩ e.symm ⁻¹' (trivializationAt F V x).baseSet
  have hW : IsOpen W := e.isOpen_inter_preimage_symm (trivializationAt F V x).open_baseSet
  have hWmap : MapsTo e.symm W (trivializationAt F V x).baseSet := fun _ hy => hy.2
  have ha := (linearChart_symm_complex qE x).mono (inter_subset_left : W ⊆ e.target)
  have hs := (chartFrame_contMDiffOn (V := V) qF x).comp ha hWmap
  have hz : e p ∈ W := ⟨e.map_source hp.1, by simpa only [mem_preimage, e.left_inv hp.1] using hp.2⟩
  have heq := hR _ W hW e.symm ha
    (fun y => chartFrame qF x (e.symm y)) hs
    (fun y hy => chartFrame_ne_zero qF x (e.symm y) hy.2) (e p) hz
  rw [e.left_inv hp.1] at heq
  have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) :=
    ⟨(isStandardChartFor_linearChart qE x).1.mdifferentiableOn (by simp),
      (isStandardChartFor_linearChart qE x).2.1.mdifferentiableOn (by simp)⟩
  have hinv := hd.symm_comp_deriv hp.1
  apply ContinuousAlternatingMap.ext
  intro v
  have hval := congrArg (fun T : RealForm (Module.finrank ℂ E) 2 =>
    T (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e p (v i))) heq
  have hv : (fun i => mfderiv 𝓘(ℝ, Model (Module.finrank ℂ E)) 𝓘(ℝ, E) e.symm (e p)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e p (v i))) = v := by
    funext i
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p => A (v i)) hinv
  exact (congrArg (R p) hv).symm.trans hval

/-- The original frame law has a unique smooth native realization. -/
theorem nativeCurvature_unique (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ)
    (R : DifferentialForm 𝓘(ℝ, E) M 2) (hR : FrameLaw h R) :
    R = nativeCurvature h hh qE qF := by
  apply ContMDiffSection.ext
  intro x
  exact frameLaw_local_formula h R hR qE qF x
    ⟨mem_linearChart_source qE x, mem_baseSet_trivializationAt F V x⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- The complete canonical conclusion on compatible native real scalar structures. -/
theorem canonical_contract_restricted :
    HermitianLineCurvatureOriginal.CanonicalContract (E := E) (F := F) (V := V) := by
  intro hdim h hh
  let qE := modelIso E
  let qF : F ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  exact ⟨nativeCurvature h hh qE qF, nativeCurvature_law h hh qE qF,
    fun R hR => nativeCurvature_unique h hh qE qF R hR⟩

end HermitianCurvatureCandidates
