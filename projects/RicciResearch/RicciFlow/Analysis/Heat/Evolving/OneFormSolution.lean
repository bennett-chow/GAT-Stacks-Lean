/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormComparison
import RicciFlow.Geometry.Manifold.BundleOperations

/-!
# Smooth one-form heat solutions and uniqueness

The solution predicate contains the actual rough-minus-Ricci equation and
joint regularity, without assuming any conclusion about its evolution.
Identifying this differential operator with the exterior Hodge Laplacian,
and constructing solutions, remain separate tasks.
-/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A classical solution of the one-form rough-minus-Ricci equation on a
closed time slab. The differential equation is required in its interior. -/
structure IsOneFormHeatSolution (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ)
    (alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
    (fun p : ℝ × M => (⟨p.2, alpha p.1 p.2⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
      (fun x => Tensor0SSpace 1 I x))) (Icc s t ×ˢ (univ : Set M))
  equation : ∀ r ∈ Ioo s t, ∀ (x : M) (v : TangentSpace I x),
    HasDerivAt (fun q => alpha q x (fun _ : Fin 1 => v))
      ((roughLap0SField (g r) (alpha r) x -
        covariantEndomorphismAction0S (alpha r x) (ricciSharp (g r) x))
          (fun _ : Fin 1 => v)) r

/-- The difference of two classical solutions is again a solution. -/
theorem IsOneFormHeatSolution.sub
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    {alpha beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hb : IsOneFormHeatSolution g s t beta) :
    IsOneFormHeatSolution g s t (fun r => alpha r - beta r) := by
  refine ⟨ha.smooth.sub_bundle hb.smooth, ?_⟩
  intro r hr x v
  have hl : roughLap0SField (g r) (alpha r - beta r) =
      roughLap0SField (g r) (alpha r) - roughLap0SField (g r) (beta r) := by
    rw [roughLap0SField, roughLap0SField, roughLap0SField, metricNabla0S_sub,
      covDiv0SField_sub]
  convert (ha.equation r hr x v).sub (hb.equation r hr x v) using 1
  · rfl
  · rw [hl]
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
      covariantEndomorphismAction0S_apply, Fin.sum_univ_one]
    ring

variable [CompactSpace M]

/-- Two smooth one-form heat solutions on a compact Ricci flow with the same
initial data agree on the whole closed time slab. -/
theorem IsOneFormHeatSolution.eqOn_of_initial_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b)
    {alpha beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hb : IsOneFormHeatSolution g s t beta)
    (hflow : ∀ r ∈ Ioo s t, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun q => (g q).inner x v w) (-2 * ricciTensor (g r) x v w) r)
    (hinit : alpha s = beta s) : EqOn alpha beta (Icc s t) := by
  have hd := ha.sub hb
  intro r hr
  rcases hr.1.eq_or_lt with he | hsr
  · simpa only [← he] using hinit
  apply ContMDiffSection.ext
  intro x
  have hc := oneForm_heat_norm_le_kernelEvolution hK hg has hsr (hr.2.trans htb)
    (fun q => alpha q - beta q)
    (hd.smooth.mono (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hr.2⟩, hp.2⟩))
    (fun q hq => hflow q ⟨hq.1, hq.2.trans_le hr.2⟩)
    (fun q hq => hd.equation q ⟨hq.1, hq.2.trans_le hr.2⟩) x
  have hzero : (fun y => Real.sqrt (normSq0S (g s) y 1 ((alpha s - beta s) y))) =
      fun _ => (0 : ℝ) := by
    funext y
    rw [hinit, sub_self]
    change Real.sqrt (normSq0S (g s) y 1 0) = 0
    rw [(normSq0S_eq_zero_iff (g s) y 1 0).mpr rfl, Real.sqrt_zero]
  rw [hzero] at hc
  have hk0 : kernelEvolution g K s (fun _ => 0) r x = 0 := by
    simp [kernelEvolution]
  rw [hk0] at hc
  have hz := (Real.sqrt_eq_zero
    (normSq0S_nonneg (g r) x 1 ((alpha r - beta r) x))).mp
      (le_antisymm hc (Real.sqrt_nonneg _))
  have hf := (normSq0S_eq_zero_iff (g r) x 1 ((alpha r - beta r) x)).mp hz
  exact sub_eq_zero.mp hf

end RicciFlow.Analysis.Heat.Evolving
