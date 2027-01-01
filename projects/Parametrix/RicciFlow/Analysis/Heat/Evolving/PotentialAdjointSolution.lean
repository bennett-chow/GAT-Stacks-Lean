/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr

/-!
# The finite classical adjoint solution class and its uniqueness

The class uses the actual canonical spatial operator and original within-volume
rate. It requires only continuous terminal data and interior C2 regularity.
Reversing time gives the existing finite potential-forward solution class.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual finite-regularity terminal-value solutions of the moving-volume
adjoint equation. The volume rate is always that of the original slab. -/
structure IsPotentialAdjointSolution (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (a b T : ℝ) (φ : M → ℝ) (u : ℝ → M → ℝ) : Prop where
  /-- Joint continuity through the two original terminal-problem faces. -/
  continuous : ContinuousOn (Function.uncurry u) (Icc a T ×ˢ univ)
  /-- Interior spatial regularity is only C2. -/
  spatialC2 : ∀ s ∈ Ioo a T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u s)
  /-- The actual canonical adjoint time derivative at interior times. -/
  equation : ∀ s ∈ Ioo a T, ∀ x, HasDerivAt (fun r => u r x)
    (-sliceLaplacian g s (u s) x - volumeRateWithin g a b s x * u s x + Q s x * u s x) s
  /-- The exact original terminal datum. -/
  terminal : ∀ x, u T x = φ x

/-- Genuine finite adjoint solutions reverse into the existing classical
potential-forward class, with the exact original potential minus volume rate. -/
theorem IsPotentialAdjointSolution.reverse
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b T : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialAdjointSolution g Q a b T φ u) :
    IsPotentialHeatSolution (fun r => g (-r))
      (fun r x => Q (-r) x - volumeRateWithin g a b (-r) x) (-T) (-a) φ
      (fun r x => u (-r) x) where
  continuous := hu.continuous.comp
    (show Continuous (fun p : ℝ × M => (-p.1, p.2)) from
      continuous_fst.neg.prodMk continuous_snd).continuousOn
    (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
  spatialC2 := fun r hr => hu.spatialC2 (-r)
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  equation := fun r hr x => by
    have hd := (hu.equation (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ x).comp r
      (hasDerivAt_neg r)
    apply hd.congr_deriv
    dsimp only [laplacianSubPotential, sliceLaplacian]
    ring
  initial := fun x => by simpa only [neg_neg] using hu.terminal x

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Finite adjoint solutions with the same continuous terminal datum agree
on the entire closed terminal interval. Smooth terminal data are not assumed. -/
theorem IsPotentialAdjointSolution.unique
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b T : ℝ}
    {φ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsPotentialAdjointSolution g Q a b T φ u)
    (hv : IsPotentialAdjointSolution g Q a b T φ v)
    (hQ : ContinuousOn (fun p : ℝ × M => Q p.1 p.2 - volumeRateWithin g a b p.1 p.2)
      (Icc a T ×ˢ univ)) :
    ∀ s ∈ Icc a T, ∀ x, u s x = v s x := by
  have hR := hQ.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    (show MapsTo (fun p : ℝ × M => (-p.1, p.2)) (Icc (-T) (-a) ×ˢ univ)
      (Icc a T ×ˢ univ) from fun p hp =>
        ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
  intro s hs x
  have h := hu.reverse.unique hv.reverse hR (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩ x
  simpa only [neg_neg] using h

end RicciFlow.Analysis.Heat.Evolving
