/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralCoefficientMultiplier
import RicciFlow.Analysis.Elliptic.WeightedSpectralInverse

/-! Operator-norm parameter regularity of the actual normalized weighted
Laplacian and its bounded inverse on a fixed metric's entire integer scale. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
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

/-- The coefficients and averaging term of `L_f + Pi_f` vary smoothly in
the operator norm from `H^(k+2)` to `H^k`, for each integer `k`. -/
theorem contDiffOn_weightedPoissonHsOperator (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p => weightedPoissonHsOperator g (f p) k) U := by
  let a : V → C^∞⟮I, M; ℝ⟯ := fun p => weightedGroundState (f p)
  let b : V → C^∞⟮I, M; ℝ⟯ := fun p => weightedGroundState (-f p)
  have ha : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => a z.1 z.2) (U ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (hf.neg.div_const 2)
  have hb : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => b z.1 z.2) (U ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (hf.neg.neg.div_const 2)
  have hL := contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := 𝓘(ℝ, V)) g
    (f := fun p y => a p y) (hU.prod isOpen_univ) ha
  let c : V → C^∞⟮I, M; ℝ⟯ := fun p =>
    b p * ⟨ΔG g (a p), Δ_g_contMDiff g (a p)⟩ - 1
  have hc : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => c z.1 z.2) (U ×ˢ univ) := by
    apply ((hb.mul hL).sub (contMDiffOn_const (c := (1 : ℝ)))).congr
    intro z _
    change b z.1 z.2 * ΔG g (a z.1) z.2 - 1 =
      b z.1 z.2 * laplacian (Connection.LeviCivita g) g (a z.1) z.2 - 1
    rw [laplacian_levi_eq g (a z.1).contMDiff]
    have heq : (⟨(a z.1 : M → ℝ), (a z.1).contMDiff⟩ : C^∞⟮I, M; ℝ⟯) = a z.1 := by
      ext y
      rfl
    rw [heq]
  have hρ : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => expNegDensity (f z.1) z.2) (U ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn hf.neg
  let shift : TensorHs g 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
    (tensorOneSubLaplacianEquiv g 0 0 (k : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (TensorHs.castEquiv (by push_cast; ring : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2)
        ).toContinuousLinearEquiv.toContinuousLinearMap
  have hprincipal := (contDiffOn_appHs_scalarCc g hU b hb k).clm_comp
    ((contDiffOn_const (c := shift)).clm_comp (contDiffOn_appHs_scalarCc g hU a ha (k + 2)))
  have hmean := contDiffOn_scalarHsMean g hU (fun p => expNegDensity (f p)) hρ
    (by positivity : (0 : ℝ) ≤ (k : ℝ))
  have havg := ((ContinuousLinearMap.smulRightL ℝ (TensorHs g 0 0 (k : ℝ))
    (TensorHs g 0 0 (k : ℝ))).contDiff.comp_contDiffOn hmean).clm_apply
      (contDiffOn_const (c := smoothScalarToHs g (k : ℝ) 1))
  have hlower := (contDiffOn_appHs_scalarCc g hU c hc k).add havg
  let J : TensorHs g 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
    tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2)
  apply (hprincipal.add (hlower.clm_comp (contDiffOn_const (c := J)))).congr
  intro p _
  ext u : 1
  rfl

/-- Positivity, normalization and the weighted Poincaré inequality imply
smooth dependence of the actual inverse at every integer Sobolev order.
Neither inverse existence nor its parameter regularity is assumed. -/
theorem contDiffOn_weightedPoissonHsOperator_inverse [Nonempty M]
    (g : SmoothRiemannianMetric I M)
    {U : Set V} (hU : IsOpen U) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ))
    (hmass : ∀ p ∈ U, (∫ x, expNegDensity (f p) x ∂riemannianVolumeMeasure I M g) = 1)
    (hP : ∀ p ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Compl g,
      weightedMean g (expNegDensity (f p)) u = 0 →
        weightedL2Form g (expNegDensity (f p)) u u ≤
          C * weightedDirichletForm g (expNegDensity (f p)) u u) (k : ℕ) :
    ContDiffOn ℝ ∞
      (fun p => ContinuousLinearMap.inverse (weightedPoissonHsOperator g (f p) k)) U := by
  have hA := contDiffOn_weightedPoissonHsOperator g hU f hf k
  intro p hp
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (expNegDensity (f p)).contMDiff.continuous.continuousOn
  obtain ⟨C, hC, hCP⟩ := hP p hp
  have hpos : 0 < expNegDensity (f p) x := Real.exp_pos _
  let e := weightedPoissonHsEquiv g (f p) k (hmass p hp) hpos
    (fun y => hx (mem_univ y)) hC hCP
  have he : e.toContinuousLinearMap = weightedPoissonHsOperator g (f p) k := rfl
  have hi := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at hi
  exact hi.comp_contDiffWithinAt p (hA p hp)

end RicciFlow.Analysis
