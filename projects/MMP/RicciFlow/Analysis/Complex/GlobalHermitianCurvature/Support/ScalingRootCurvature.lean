/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.PowerCurvature
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureLocalFormula

/-! Curvature of all genuine tensor powers, including degree zero. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
namespace HermitianCurvatureCandidates
universe uE uM uV uW
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := HermitianCurvatureGeometry.compatibleRealIsManifold
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

/-- A positive smooth scaling changes curvature by minus the actual canonical ddC. -/
theorem scaled_curvature (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (c : M → ℝ) (hc : ∀ x, 0 < c x)
    (hcs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c) :
    ∃ hlog : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ c),
    ∃ Rh Rc : DifferentialForm 𝓘(ℝ, E) M 2,
      let h' := smoothScaledLineMetric c hc hcs h
      CurvatureLaw h Rh ∧ CurvatureLaw h' Rc ∧ IsHermitian h' ∧
      (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
      Rc = Rh - DifferentialForm.exteriorDerivative (compatibleDC ⟨Real.log ∘ c, hlog⟩) := by
  have hlog : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ c) := by
    intro x
    exact (Real.contDiffAt_log.mpr (hc x).ne').comp_contMDiffAt (hcs x)
  let h' := smoothScaledLineMetric c hc hcs h
  have hh' : IsHermitian h' := by
    intro x v w
    change c x * h.inner x (Complex.I • v) (Complex.I • w) = c x * h.inner x v w
    rw [hh]
  obtain ⟨Rh, hRh, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := V)
    (by simp) h hh
  obtain ⟨Rc, hRc, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := V)
    (by simp) h' hh'
  refine ⟨hlog, Rh, Rc, hRh, hRc, hh', fun _ _ _ => rfl, ?_⟩
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro t
  have ht : t = ![t 0, t 1] := by ext i; fin_cases i <;> rfl
  rw [ht]
  let e := trivializationAt ℂ V x
  let s := chartFrame (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ℂ V x
  have hs := chartFrame_contMDiffOn (E := E) (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have hsn : ∀ y ∈ e.baseSet, s y ≠ 0 := fun y hy => chartFrame_ne_zero _ x y hy
  have hr := curvature_localDdc_of_frame h Rh hRh.1 e.open_baseSet s hs hsn hx (t 0) (t 1)
  have hrc := curvature_localDdc_of_frame h' Rc hRc.1 e.open_baseSet s hs hsn hx (t 0) (t 1)
  have he : (fun y => -Real.log (h'.inner y (s y) (s y))) =ᶠ[𝓝 x]
      (fun y => -Real.log (h.inner y (s y) (s y)) - (Real.log ∘ c) y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change -Real.log (c y * h.inner y (s y) (s y)) = _
    rw [Real.log_mul (hc y).ne' (h.pos y _ (hsn y hy)).ne']
    simp only [Function.comp_apply]
    ring
  have hw := frameLogWeight_contMDiffOn h (ContinuousLinearEquiv.refl ℂ ℂ) x
  rw [hrc, localDdc_congr he, localDdc_sub e.open_baseSet hw hlog.contMDiffOn hx,
    ← hr]
  change _ = Rh x ![t 0, t 1] + (-1 : ℝ) *
    DifferentialForm.exteriorDerivative (compatibleDC ⟨Real.log ∘ c, hlog⟩) x ![t 0, t 1]
  have hd := compatibleDdc_local (E := E) (M := M) ⟨Real.log ∘ c, hlog⟩ x (t 0) (t 1)
  calc
    _ = Rh x ![t 0, t 1] + (-1 : ℝ) * localDdc (Real.log ∘ c) x (t 0) (t 1) := by ring
    _ = _ := congrArg (fun r : ℝ => Rh x ![t 0, t 1] + (-1 : ℝ) * r) hd.symm

/-- The genuine prescribed Hermitian power root carries the produced scaled curvature. -/
theorem scaling_root_contract_restricted :
    HermitianLineCurvatureOriginal.ScalingRootContract (E := E) (V := V) := by
  refine ⟨scaled_curvature, ?_⟩
  intro m hm
  let G := sharedPowerGeometry (E := E) (V := V) m
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  dsimp only
  intro h hh target hJ
  obtain ⟨r, c, h', _hr, hc, hpos, hh', hi, _hp, hLaw⟩ :=
    prescribed_power_root (E := E) (V := V) m hm G (sharedPowerGeometry_atlas m)
      h hh target hJ
  obtain ⟨Rh, hRh, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := V)
    (by simp) h' hh'
  have heq := canonicalPowerMetric_unique m h' hh' target hJ hLaw.1
  refine ⟨c, h', Rh, (m : ℝ) • Rh, hc, fun x => (hpos x).2.1, hh', hi, hLaw,
    hRh, ?_, rfl⟩
  rw [heq]
  exact canonicalPowerMetric_curvature m h' hh' Rh hRh
end HermitianCurvatureCandidates
