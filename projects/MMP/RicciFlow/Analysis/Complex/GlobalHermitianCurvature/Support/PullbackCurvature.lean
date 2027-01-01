/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.PulledMetric

/-! Local scalar expressions for the actual native curvature. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof

namespace HermitianCurvatureCandidates
universe uE uM uF uV uE₂ uN
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The compatible real smooth structure of the original complex manifold. -/
local instance pullbackCurvatureTargetRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  compatibleRealIsManifold


variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
  {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E₂ N]
  [IsManifold 𝓘(ℂ, E₂) ∞ N]
/-- The compatible real smooth structure of the original complex manifold. -/
local instance pullbackCurvatureSourceRealManifold : IsManifold 𝓘(ℝ, E₂) ∞ N :=
  compatibleRealIsManifold
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ E₂] [FiniteDimensional ℂ F]

/-- The actual pullback metric has the pullback curvature, even at ramification points. -/
theorem pullback_contract_restricted :
    HermitianLineCurvatureOriginal.PullbackContract (E := E) (F := F) (V := V)
      (E' := E₂) (N := N) := by
  intro hdim p h hh
  let (y : N) : AddCommGroup ((p *ᵖ V) y) := inferInstanceAs (AddCommGroup (V (p y)))
  let (y : N) : IsScalarTower ℝ ℂ ((p *ᵖ V) y) :=
    inferInstanceAs (IsScalarTower ℝ ℂ (V (p y)))
  let (y : N) : IsTopologicalAddGroup ((p *ᵖ V) y) :=
    inferInstanceAs (IsTopologicalAddGroup (V (p y)))
  let (y : N) : ContinuousSMul ℂ ((p *ᵖ V) y) :=
    inferInstanceAs (ContinuousSMul ℂ (V (p y)))
  let (y : N) : ContinuousConstSMul ℝ ((p *ᵖ V) y) :=
    inferInstanceAs (ContinuousConstSMul ℝ (V (p y)))
  let : VectorBundle ℝ F (p *ᵖ V) := native_vectorBundle_real (p *ᵖ V)
  let : ContMDiffVectorBundle ∞ F (p *ᵖ V) 𝓘(ℝ, E₂) :=
    native_contMDiffVectorBundle_real (p *ᵖ V)
  let hp := pulledNativeMetric p h
  have hhp : Hermitian hp := fun y v w => hh (p y) v w
  obtain ⟨R, hR, _⟩ := canonical_contract_restricted (E := E) (F := F) (V := V) hdim h hh
  obtain ⟨Rp, hRp, _⟩ := canonical_contract_restricted (E := E₂) (F := F) (V := p *ᵖ V)
    hdim hp hhp
  refine ⟨hp, R, Rp, hhp, fun _ _ _ => rfl, hR, hRp, ?_⟩
  intro y v w
  let qE := modelIso E₂
  let qF : F ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  let e := linearChart qE y
  let b := trivializationAt F (p *ᵖ V) y
  let U := e.target ∩ e.symm ⁻¹' b.baseSet
  let s := chartFrame (V := p *ᵖ V) qF y
  have hU : IsOpen U := e.isOpen_inter_preimage_symm b.open_baseSet
  have hy := mem_linearChart_source qE y
  have hz : e y ∈ U := ⟨e.map_source hy, by
    simpa only [mem_preimage, e.left_inv hy] using mem_baseSet_trivializationAt F (p *ᵖ V) y⟩
  have ha := (linearChart_symm_complex qE y).mono (inter_subset_left : U ⊆ e.target)
  have hs0 := chartFrame_contMDiffOn (E := E₂) (V := p *ᵖ V) qF y
  have hs := hs0.comp ha (fun z hz => hz.2)
  have hn : ∀ z ∈ U, s (e.symm z) ≠ 0 := fun z hz => chartFrame_ne_zero qF y _ hz.2
  have hleft := hRp.1 _ U hU e.symm ha (fun z => s (e.symm z)) hs hn (e y) hz
  have hcomp := p.contMDiff.comp_contMDiffOn ha
  have hright := hR.1 _ U hU (fun z => p (e.symm z)) hcomp
    (fun z => s (e.symm z)) (pulledSection_into_original p ha hs) hn (e y) hz
  have heq0 := hleft.trans hright.symm
  have har : ContMDiffOn 𝓘(ℝ, Model (Module.finrank ℂ E₂)) 𝓘(ℝ, E₂) ∞ e.symm U :=
    contMDiffOn_restrict_scalars ha
  have hpr : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E) ∞ p := fun z =>
    (contMDiffOn_restrict_scalars p.contMDiff.contMDiffOn).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ z))
  have hdcomp := mfderiv_comp (e y) (hpr.contMDiffAt.mdifferentiableAt (by simp))
    ((har.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
  have heq := heq0.trans (congrArg
    (fun A => (R (p (e.symm (e y)))).compContinuousLinearMap A) hdcomp)
  rw [e.left_inv hy] at heq
  have hd : e.MDifferentiable 𝓘(ℝ, E₂) 𝓘(ℝ, Model (Module.finrank ℂ E₂)) :=
    ⟨(isStandardChartFor_linearChart qE y).1.mdifferentiableOn (by simp),
      (isStandardChartFor_linearChart qE y).2.1.mdifferentiableOn (by simp)⟩
  have hinv := hd.symm_comp_deriv hy
  let t : Fin 2 → TangentSpace 𝓘(ℝ, E₂) y := ![v, w]
  have hval := congrArg (fun T : RealForm (Module.finrank ℂ E₂) 2 =>
    T (fun i => mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, Model (Module.finrank ℂ E₂)) e y (t i))) heq
  have hv : (fun i => mfderiv 𝓘(ℝ, Model (Module.finrank ℂ E₂)) 𝓘(ℝ, E₂) e.symm (e y)
      (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, Model (Module.finrank ℂ E₂)) e y (t i))) = t := by
    funext i
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, E₂) y →L[ℝ] TangentSpace 𝓘(ℝ, E₂) y => A (t i)) hinv
  have hpv := congrArg (fun u : Fin 2 → TangentSpace 𝓘(ℝ, E₂) y =>
    fun i => mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) p y (u i)) hv
  have hptuple : (fun i => mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) p y (t i)) =
      ![mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) p y v, mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) p y w] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg (Rp y) hv).symm.trans
    (hval.trans (congrArg (R (p y)) (hpv.trans hptuple)))
end HermitianCurvatureCandidates
