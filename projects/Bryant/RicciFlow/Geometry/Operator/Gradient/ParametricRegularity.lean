/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import DifferentialGeometry.Bundle.PartialMfderiv.Parameter
/-! # Joint gradient regularity with manifold parameters

A varying metric and scalar field yield actual smooth squared gradient norms.
The parameter may itself contain spatial variables, as needed when integrating
source-gradient information over heat-kernel samples.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators Matrix
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Geometry.Metric.Parameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
variable (g : P → SmoothRiemannianMetric I M)

/-- Joint smoothness of the determinant of the actual chart metric. -/
private theorem chartGramDet_jointContMDiffOn {J : Set P} (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : P × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : P × M => (chartGramMatrix (I := I) (g p.1) x₀ p.2).det)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  have hexp : (fun p : P × M => (chartGramMatrix (I := I) (g p.1) x₀ p.2).det) =
      (fun p : P × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k, chartGramMatrix (I := I) (g p.1) x₀ p.2 (σ k) k) := by
    funext p
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum (fun σ _ => ?_)
  refine ContMDiffOn.mul (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))) ?_
  exact contMDiffOn_finsetProd (fun k _ => hgram (σ k) k)

/-- Joint smoothness of the adjugate of the actual chart metric. -/
private theorem chartGramAdj_jointContMDiffOn {J : Set P} (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : P × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : P × M => (chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  have hexp : (fun p : P × M => (chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate i j) =
      (fun p : P × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k, (chartGramMatrix (I := I) (g p.1) x₀ p.2).updateRow j
              (Pi.single i (1 : ℝ)) (σ k) k) := by
    funext p
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum (fun σ _ => ?_)
  refine ContMDiffOn.mul (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))) ?_
  refine contMDiffOn_finsetProd (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq : (fun p : P × M => (chartGramMatrix (I := I) (g p.1) x₀ p.2).updateRow j
        (Pi.single i (1 : ℝ)) (σ k) k) =
        (fun _ : P × M => (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i
          (1 : ℝ)) k) := by
      funext p
      rw [hσk, Matrix.updateRow_self]
    rw [heq]
    exact contMDiffOn_const
  · have heq : (fun p : P × M => (chartGramMatrix (I := I) (g p.1) x₀ p.2).updateRow j
        (Pi.single i (1 : ℝ)) (σ k) k) =
        (fun p : P × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 (σ k) k) := by
      funext p
      rw [Matrix.updateRow_ne hσk]
    rw [heq]
    exact hgram (σ k) k

/-- Joint smoothness of the inverse chart metric on an arbitrary parameter set. -/
theorem chartInvGram_jointContMDiffOn {J : Set P} (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : P × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : P × M => chartInvGramMatrix (I := I) (g p.1) x₀ p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  have hcongr : ∀ p ∈ J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet,
      chartInvGramMatrix (I := I) (g p.1) x₀ p.2 i j =
        ((chartGramMatrix (I := I) (g p.1) x₀ p.2).det)⁻¹ *
          (chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate i j := by
    rintro p ⟨-, hp⟩
    unfold chartInvGramMatrix
    rw [Matrix.inv_def]
    change (Ring.inverse (chartGramMatrix (I := I) (g p.1) x₀ p.2).det •
            (chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate) i j = _
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContMDiffOn.congr ?_ hcongr
  refine ContMDiffOn.mul ?_ (chartGramAdj_jointContMDiffOn (I := I) g x₀ hgram i j)
  have hdet := chartGramDet_jointContMDiffOn (I := I) g x₀ hgram
  rintro p ⟨hpJ, hp⟩
  have hdet_ne : (chartGramMatrix (I := I) (g p.1) x₀ p.2).det ≠ 0 :=
    ne_of_gt (chartGramMatrix_det_pos (I := I) (g p.1) x₀ hp)
  exact (contDiffAt_inv _ hdet_ne).contMDiffAt.comp_contMDiffWithinAt p (hdet p ⟨hpJ, hp⟩)


variable [IsManifold IP ∞ P]
omit g [FiniteDimensional ℝ E] in
/-- Evaluating the spatial derivative of a jointly smooth scalar function on a
smooth spatial vector field preserves smoothness in every parameter. -/
theorem contMDiffAt_partial_mvfderiv_apply
    {f : P → M → ℝ} {X : (x : M) → TangentSpace I x} {p : P × M}
    (hf : ContMDiffAt (IP.prod I) 𝓘(ℝ) ∞ (Function.uncurry f) p)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) p.2) :
    ContMDiffAt (IP.prod I) 𝓘(ℝ) ∞
      (fun q : P × M => mvfderiv I (f q.1) q.2 (X q.2)) p := by
  have hh := hf.partial_mfderiv_apply (hX.comp p contMDiffAt_snd) (m := ∞) (by simp)
  rw [Bundle.contMDiffAt_totalSpace] at hh
  simp only [trivializationAt_model_space_apply] at hh
  convert hh.2 using 2
  rfl

variable [I.Boundaryless]
/-- Actual gradient norms are jointly smooth for an arbitrary manifold of
parameters and a jointly smooth varying metric. -/
theorem contMDiffOn_gradient_norm_sq
    {U : Set P} (hU : IsOpen U)
    (hg : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {f : P → M → ℝ}
    (hf : ContMDiffOn (IP.prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (U ×ˢ univ)) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ) ∞
      (fun p : P × M => (g p.1).inner p.2 (gradientFun (g p.1) (f p.1) p.2)
        (gradientFun (g p.1) (f p.1) p.2)) (U ×ˢ univ) := by
  intro p hp
  let α := p.2
  let V := (trivializationAt E (TangentSpace I) α).baseSet
  have hV : IsOpen V := (trivializationAt E (TangentSpace I) α).open_baseSet
  have hxV : p.2 ∈ V := FiberBundle.mem_baseSet_trivializationAt' α
  have hdi (i : Fin (Module.finrank ℝ E)) : ContMDiffAt (IP.prod I) 𝓘(ℝ) ∞
      (fun q : P × M => mvfderiv I (f q.1) q.2 (chartBasisVecFiber α i q.2)) p :=
    contMDiffAt_partial_mvfderiv_apply
      (hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp))
      ((chartBasisVec_contMDiffOn α i).contMDiffAt (hV.mem_nhds hxV))
  have hi (i j : Fin (Module.finrank ℝ E)) : ContMDiffAt (IP.prod I) 𝓘(ℝ) ∞
      (fun q : P × M => chartInvGramMatrix (g q.1) α q.2 i j) p :=
    (chartInvGram_jointContMDiffOn g α (chartGramMatrix_joint_contMDiffOn g U hg α) i j).contMDiffAt
      ((hU.prod hV).mem_nhds ⟨hp.1, hxV⟩)
  have hs : ContMDiffAt (IP.prod I) 𝓘(ℝ) ∞
      (fun q : P × M => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (g q.1) α q.2 i j *
          mvfderiv I (f q.1) q.2 (chartBasisVecFiber α i q.2) *
          mvfderiv I (f q.1) q.2 (chartBasisVecFiber α j q.2)) p :=
    contMDiffAt_finsetSum (fun i _ => contMDiffAt_finsetSum
      (fun j _ => ((hi i j).mul (hdi i)).mul (hdi j)))
  apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hU.prod hV).mem_nhds ⟨hp.1, hxV⟩] with q hq
  have hqx : q.2 ∈ (chartAt H α).source := by
    simpa only [V,trivializationAt_baseSet_eq_chartAt_source] using hq.2
  have hqi : extChartAt I α q.2 ∈ interior (extChartAt I α).target := by
    rw [(isOpen_extChartAt_target α).interior_eq]
    exact (extChartAt I α).map_source (by simpa only [extChartAt_source] using hqx)
  have hfs : MDifferentiableAt I 𝓘(ℝ) (f q.1) q.2 :=
    ((hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ q.2⟩)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  change (g q.1).inner q.2 (gradFun (g q.1) (f q.1) q.2)
    (gradFun (g q.1) (f q.1) q.2) = _
  rw [inner_gradFun_eq_chartInvGram_sum (g q.1) α (f q.1) (f q.1) hq.2 hqi]
  simp only [← mfderiv_chartBasisVecFiber_of_mdifferentiableAt α hfs hqx hqi]
  rfl

end RicciFlow.Geometry.Metric.Parameter
