/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution
import RicciFlow.Analysis.Heat.Evolving.ClassicalComparison

/-! Uniqueness from the Ricci-flow norm cancellation and the compact scalar
maximum principle. No scalar or bundle heat kernel is required. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Classical one-form heat solutions with the same initial data agree on
the whole closed interval. Joint metric smoothness and the Ricci equation
suffice; no heat kernel, positive dimension or curvature sign is assumed. -/
theorem IsOneFormHeatSolution.eqOn_of_initial_eq_of_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ univ))
    {alpha beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hb : IsOneFormHeatSolution g s t beta)
    (hflow : ∀ r ∈ Ioo s t, ∀ x (v w : TangentSpace I x),
      HasDerivAt (fun q => (g q).inner x v w) (-2 * ricciTensor (g r) x v w) r)
    (hinit : alpha s = beta s) : EqOn alpha beta (Icc s t) := by
  let delta := fun r => alpha r - beta r
  have hd : IsOneFormHeatSolution g s t delta := ha.sub hb
  let N := fun r x => normSq0S (g r) x 1 (delta r x)
  have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry N) (Icc s t ×ˢ univ) :=
    normSq_covariant_family_contMDiffOn g (fun r x => delta r x) hg hd.smooth
  have hNd (r : ℝ) (hr : r ∈ Ioo s t) (x : M) :=
    oneForm_heat_norm_evolution g delta (hflow r hr x) (hd.equation r hr x)
  have hbound : ∀ r ∈ Icc s t, ∀ x, N r x ≤ (0 : ℝ) := by
    apply heat_subsolution_le_solution (g := g) (v := fun _ _ => 0)
      hN.continuousOn continuous_const.continuousOn
      (fun r _ => (normSq0S_smooth (g r) (delta r)).of_le (by simp))
      (fun _ _ => contMDiff_const) (fun r hr x => (hNd r hr x).differentiableAt)
    · intro r _ x
      simpa only [sliceLaplacian, laplacian_const] using! hasDerivAt_const r (0 : ℝ)
    · intro r hr x
      rw [(hNd r hr x).deriv]
      rw [← laplacian_levi_eq (g r) (normSq0S_smooth (g r) (delta r)) x]
      exact sub_le_self _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (normSq0S_nonneg (g r) x 2 _))
    · intro x
      have hz : delta s = 0 := by simp only [delta, hinit, sub_self]
      dsimp only [N]
      rw [hz]
      change normSq0S (g s) x 1 0 ≤ 0
      exact ((normSq0S_eq_zero_iff (g s) x 1 0).mpr rfl).le
  intro r hr
  apply ContMDiffSection.ext
  intro x
  have hz := (normSq0S_eq_zero_iff (g r) x 1 (delta r x)).mp
    (le_antisymm (hbound r hr x) (normSq0S_nonneg (g r) x 1 (delta r x)))
  exact sub_eq_zero.mp hz

end RicciFlow.Analysis.Heat.Evolving
