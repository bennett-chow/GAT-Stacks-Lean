/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeLimit
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashConstantJets

/-! # Global ordinary mixed jets of the actual native blowup limit -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Analysis.Parabolic.Euclidean
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- All ordinary mixed jets are bounded on every closed positive-age band.
The actual constant-matrix PDE and scalar slab bound supply this estimate;
no derivative or coefficient bound is a new input. -/
theorem RegularNativeKernelBlowupLimit.exists_ordinary_mixed_jet_bound
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc a b, ∀ x : φ.Coord,
      ‖iteratedFDeriv ℝ m
        (fun y => iteratedDeriv k (fun τ => B.kernelLimit τ y) σ) x‖ ≤ C := by
  let A := (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹
  let e := EuclideanSpace.basisFun
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ
  let J : Set ℝ := Icc (a/2) (b+1)
  have hgtime (σ : ℝ) (hσ : 0 < σ) (x : φ.Coord) :
      ContDiffAt ℝ ∞ (fun τ => B.kernelLimit τ x) σ := by
    have hpoint : (σ,x) ∈ (Ioi 0 : Set ℝ) ×ˢ (univ : Set φ.Coord) := ⟨hσ,mem_univ x⟩
    have hj : ContDiffAt ℝ ∞ (Function.uncurry B.kernelLimit) (σ,x) :=
      B.smooth.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hpoint)
    simpa only [Function.comp_def,Function.uncurry,id_eq] using
      hj.comp σ (contDiffAt_id.prodMk contDiffAt_const)
  have hao : 0 < a/2 := by linarith
  have hgap : a/2 < b+1 := by linarith
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry B.kernelLimit) (J ×ˢ univ) := by
    apply B.smooth.mono
    intro q hq
    exact ⟨hao.trans_le hq.1.1,hq.2⟩
  have hheat : ∀ σ ∈ J, ∀ x : φ.Coord,
      cylinderOperator (a/2) (b+1) e (fun _ _ => A) (fun _ _ => (0 : φ.Coord))
        B.kernelLimit σ x = 0 := by
    intro σ hσ x
    have hσpos : 0 < σ := hao.trans_le hσ.1
    have hd := (hgtime σ hσpos x).differentiableAt (by simp)
    have hdw := hd.derivWithin ((uniqueDiffOn_Icc hgap) σ hσ)
    have hb := cylinderOperator_eq_time_sub_euclidean_terms (a/2) (b+1)
      (fun _ _ => A) (fun _ _ _ => (0 : ℝ)) B.kernelLimit (parabolicPoint σ x)
    simp only [parabolicPoint_time,parabolicPoint_space,zero_smul,Finset.sum_const_zero,
      parabolicDriftTerm,sub_zero] at hb
    rw [hdw] at hb
    rw [show e = EuclideanSpace.basisFun
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ from rfl,hb]
    simpa only [A,parabolicNondivergenceOperator,parabolicVariableMatrixOperator,
      parabolicLowerOrderTerm,parabolicPotentialTerm,parabolicDriftTerm,
      parabolicTimeDerivative,deriv,parabolicPoint_time,parabolicPoint_space,
      Pi.sub_apply,Pi.add_apply,zero_smul,Finset.sum_const_zero,zero_mul,add_zero,sub_zero]
      using B.equation σ hσpos x
  obtain ⟨M,hM⟩ := B.slab_bound (a := a/2) (b := b+1) hao hgap
  obtain ⟨C,hC,hjets⟩ := global_constant_diffusion_mixed_jet_bound_of_scalar_bound
    e A (regularNativeGramMatrix_posDef φ p t).inv B.kernelLimit
    (a := a/2) (a₁ := a) (b := b+1) (M := M)
    (by linarith) (by linarith) M.coe_nonneg hsmooth hheat hM k m
  refine ⟨C,hC,?_⟩
  intro σ hσ x
  have houter : σ ∈ J := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have heq : (fun y : φ.Coord => iteratedDerivWithin k
      (fun τ => B.kernelLimit τ y) J σ) =
      (fun y : φ.Coord => iteratedDeriv k (fun τ => B.kernelLimit τ y) σ) := by
    funext y
    apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hgap)
      ((hgtime σ (ha.trans_le hσ.1) y).of_le (by exact_mod_cast le_top)) houter
  have hjet := hjets σ ⟨hσ.1,by linarith [hσ.2]⟩ x
  change ‖iteratedFDeriv ℝ m
    (fun y => iteratedDerivWithin k (fun τ => B.kernelLimit τ y) J σ) x‖ ≤ C at hjet
  rw [heq] at hjet
  exact hjet

end RicciFlow.VolumeDichotomy.Closing
