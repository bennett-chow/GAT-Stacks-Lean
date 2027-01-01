/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointL2Identity

/-! Classical backward adjoint heat is uniquely determined by its terminal
data. The proof uses actual geometric duality and dense smooth test data. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Restrict an actual backward adjoint solution to a closed subinterval. -/
theorem IsOneFormAdjointHeatSolution.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {s t a b : ℝ}
    {beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (hb : IsOneFormAdjointHeatSolution g s t beta) (hsa : s ≤ a) (hbt : b ≤ t) :
    IsOneFormAdjointHeatSolution g a b beta := by
  refine ⟨hb.smooth.mono ?_, ?_⟩
  · intro z hz
    exact ⟨⟨hsa.trans hz.1.1, hz.1.2.trans hbt⟩, hz.2⟩
  · intro r hr
    exact hb.equation r ⟨hsa.trans_lt hr.1, hr.2.trans_le hbt⟩

variable [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- Two classical backward adjoint heat solutions with equal terminal data
agree at every time in the full closed flow interval. -/
theorem IsOneFormAdjointHeatSolution.eqOn_of_terminal_eq
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    {alpha beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormAdjointHeatSolution g s t alpha)
    (hb : IsOneFormAdjointHeatSolution g s t beta) (hterm : alpha t = beta t) :
    EqOn alpha beta (Icc s t) := by
  intro r hr
  rcases hr.2.eq_or_lt with he | hrt
  · simpa only [he] using hterm
  have hsub : Icc r t ⊆ Icc s t := fun _ hz => ⟨hr.1.trans hz.1, hz.2⟩
  have hg' := hg.mono (prod_mono Subset.rfl hsub)
  have hf' : ∀ u ∈ Icc r t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g u) x v w) (Icc r t) u :=
    fun u hu x v w => (hflow u (hsub hu) x v w).mono hsub
  have hA := (ha.restrict hr.1 le_rfl).toL2_initial_eq_adjoint g hrt hg' hf'
  have hB := (hb.restrict hr.1 le_rfl).toL2_initial_eq_adjoint g hrt hg' hf'
  rw [hterm] at hA
  have he := hA.trans hB.symm
  have hc := SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq _ _ he
  have h := congrArg (compactTensorToCovariant (g r)) hc
  simpa only [compactTensorToCovariant_compactCovariantTensor] using h

end RicciFlow.Analysis.Heat.Evolving
