/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarL2
import RicciFlow.Analysis.Manifold.ContinuousMapFamily
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Jointly smooth scalar families in every nonnegative integer Sobolev norm. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ V] in
private theorem family_zero (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => smoothScalarToHs g 0 (f p)) U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let cf : V → C(M, ℝ) := fun p => ⟨f p, (f p).contMDiff.continuous⟩
  let j := (scalarH0EquivLp g).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousMap.toLp 2 μ ℝ)
  have hcf : ContDiffOn ℝ ∞ cf U :=
    ContinuousMap.contDiffOn_of_joint_contMDiff hU cf hf
  apply (j.contDiff.comp_contDiffOn hcf).congr
  intro p _
  apply (scalarH0EquivLp g).injective
  change scalarH0EquivLp g (smoothScalarToHs g 0 (f p)) =
    scalarH0EquivLp g ((scalarH0EquivLp g).symm (ContinuousMap.toLp 2 μ ℝ (cf p)))
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have hs := scalarH0EquivLp_ccTensorToHs g (scalarCc g (f p))
  rw [scalar0_scalarCc] at hs
  exact hs.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (cf p)).symm

private theorem family_even (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (n : ℕ) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => smoothScalarToHs g (2 * (n : ℝ)) (f p)) U := by
  induction n generalizing f with
  | zero =>
    have hc : (0 : ℝ) = 2 * ((0 : ℕ) : ℝ) := by norm_num
    let e := (TensorHs.castEquiv (g := g) (r := 0) (s := 0) hc).toContinuousLinearEquiv
    apply (e.contDiff.comp_contDiffOn (family_zero g hU f hf)).congr
    intro p _
    exact (castEquiv_smoothScalarToHs g hc (f p)).symm
  | succ n ih =>
    let F : V → C^∞⟮I, M; ℝ⟯ := fun p => f p - ⟨ΔG g (f p), Δ_g_contMDiff g (f p)⟩
    have hL := contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := 𝓘(ℝ, V)) g
      (f := fun p y => f p y) (hU.prod isOpen_univ) hf
    have hF : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : V × M => F z.1 z.2) (U ×ˢ univ) := by
      apply (hf.sub hL).congr
      intro z _
      change f z.1 z.2 - ΔG g (f z.1) z.2 =
        f z.1 z.2 - laplacian (Connection.LeviCivita g) g (f z.1) z.2
      rw [laplacian_levi_eq g (f z.1).contMDiff]
      have heq : (⟨(f z.1 : M → ℝ), (f z.1).contMDiff⟩ : C^∞⟮I, M; ℝ⟯) = f z.1 := by
        ext y
        rfl
      rw [heq]
    let e := tensorOneSubLaplacianEquiv g 0 0 (2 * (n : ℝ))
    have he : ContDiffOn ℝ ∞
        (fun p => e.symm (smoothScalarToHs g (2 * (n : ℝ)) (F p))) U :=
      e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn (ih F hF)
    have hc : 2 * (n : ℝ) + 2 = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    let c := (TensorHs.castEquiv (g := g) (r := 0) (s := 0) hc).toContinuousLinearEquiv
    apply (c.contDiff.comp_contDiffOn he).congr
    intro p _
    have hi : e.symm (smoothScalarToHs g (2 * (n : ℝ)) (F p)) =
        smoothScalarToHs g (2 * (n : ℝ) + 2) (f p) := by
      apply e.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (tensorOneSubLaplacianEquiv_smoothScalarToHs g (2 * (n : ℝ)) (f p)).symm
    change smoothScalarToHs g (2 * ((n + 1 : ℕ) : ℝ)) (f p) =
      TensorHs.castEquiv hc (e.symm (smoothScalarToHs g (2 * (n : ℝ)) (F p)))
    rw [hi, castEquiv_smoothScalarToHs]

/-- A jointly smooth family on a compact manifold is smooth in every integer
Sobolev norm for a fixed smooth metric. The represented function is unchanged. -/
theorem contDiffOn_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p => smoothScalarToHs g (k : ℝ) (f p)) U := by
  have hk : (k : ℝ) ≤ 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  apply ((tensorHsInclusion (g := g) (r := 0) (s := 0) hk).contDiff.comp_contDiffOn
    (family_even g hU k f hf)).congr
  intro p _
  exact (tensorHsInclusion_smoothScalarToHs g hk (f p)).symm

omit [FiniteDimensional ℝ V] in
/-- Weighted integration varies smoothly in the norm of bounded functionals
on any fixed nonnegative Sobolev space. -/
theorem contDiffOn_scalarHsMean (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (ρ : V → C^∞⟮I, M; ℝ⟯)
    (hρ : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => ρ z.1 z.2) (U ×ˢ univ))
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ContDiffOn ℝ ∞ (fun p => scalarHsMean g (ρ p) hσ) U := by
  have hL := (scalarHsToLp g (le_refl (0 : ℝ))).contDiff.comp_contDiffOn
    (family_zero g hU ρ hρ)
  have hi := (innerSL ℝ).contDiff.comp_contDiffOn hL
  apply (hi.clm_comp (contDiffOn_const (c := scalarHsToLp g hσ))).congr
  intro p _
  simp only [Function.comp_apply, scalarHsToLp_smoothScalarToHs]
  rfl

end RicciFlow.Analysis
