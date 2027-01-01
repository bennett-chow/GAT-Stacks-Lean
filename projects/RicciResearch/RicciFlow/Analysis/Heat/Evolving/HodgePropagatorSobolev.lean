/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgePropagator
import RicciFlow.Analysis.Heat.Evolving.SobolevOneFormSolution

/-! The constructed classical propagator has the all-order Sobolev
regularity and differential equation of the strong evolution used to build it. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- In any fixed reference metric the actual smooth-data Hodge evolution
is smooth in every integer Sobolev norm and satisfies the actual Hodge
operator equation through both endpoints, with relative derivatives. -/
theorem oneFormHeatEvolution_sobolev
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    (q : SmoothRiemannianMetric I M) (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    let F := fun r => compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η r)
    (∀ n : ℕ, ContDiffOn ℝ ∞ (fun r => ccTensorToHs q 1 (n : ℝ) (F r)) (Icc 0 b)) ∧
      ∀ (n : ℕ) r, r ∈ Icc 0 b →
        HasDerivWithinAt (fun z => ccTensorToHs q 1 (n : ℝ) (F z))
          (hodgeOneFormHs q (g r) n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F r)))
          (Icc 0 b) r := by
  intro F
  obtain ⟨G, hG0, _, hs, _, hd⟩ := exists_smooth_sobolev_hodge_evolution
    g hb hg hflow q (compactCovariantTensor q η)
  have hsol := isOneFormHeatSolution_of_sobolev g q G hs hd
  have he := oneFormHeatEvolution_unique g hb hg hflow η hsol
    (by rw [hG0, compactTensorToCovariant_compactCovariantTensor])
  have hFG (r : ℝ) (hr : r ∈ Icc 0 b) : F r = G r := by
    dsimp only [F]
    rw [← he hr, compactCovariantTensor_compactTensorToCovariant]
  constructor
  · intro n
    exact (hs n).congr (fun r hr => congrArg (ccTensorToHs q 1 (n : ℝ)) (hFG r hr))
  · intro n r hr
    rw [hFG r hr]
    exact (hd n r hr).congr
      (fun z hz => congrArg (ccTensorToHs q 1 (n : ℝ)) (hFG z hz))
      (congrArg (ccTensorToHs q 1 (n : ℝ)) (hFG r hr))

end RicciFlow.Analysis.Heat.Evolving
