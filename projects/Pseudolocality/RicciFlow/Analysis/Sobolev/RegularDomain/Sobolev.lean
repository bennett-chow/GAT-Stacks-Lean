/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.RegularDomain.Energy
import RicciFlow.Analysis.Sobolev.RegularDomain.Power

/-! # Exact transfer of a Sobolev bound from the retained Dirichlet domain -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {m : ℕ} {H M : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (SublevelSpace f a) :=
  borel (SublevelSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

/-- The original Sobolev inequality is equivalent to the same inequality for the
same test on the regular domain, with exactly the same two coefficients. The
exponent dimension is independent of the manifold dimension. -/
theorem regular_sublevel_sobolev_iff (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ {x | f x ≤ a}) {ν : ℝ} (hν : 2 < ν) (A B : ℝ) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    letI := manifoldSublevelEuclidean_isManifold I f a hf hr
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    let μ := riemannianVolumeMeasure I M g
    let gs := sublevelMetric I g f a hf hr
    let μs := riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
      (SublevelSpace f a) gs
    ((∫ x : SublevelSpace f a, |ψ x.val| ^ (2 * ν / (ν - 2)) ∂μs) ^ ((ν - 2) / ν) ≤
      A * ((∫ x, normGradSqFun gs (fun y => ψ y.val) x ∂μs) +
        B * ∫ x : SublevelSpace f a, |ψ x.val| ^ (2 : ℝ) ∂μs)) ↔
    ((∫ x, |ψ x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      A * ((∫ x, normGradSqFun g ψ x ∂μ) + B * ∫ x, |ψ x| ^ (2 : ℝ) ∂μ)) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  let := manifoldSublevelEuclidean_isManifold I f a hf hr
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  have hp : 0 < 2 * ν / (ν - 2) :=
    div_pos (mul_pos (by norm_num) (lt_trans (by norm_num) hν)) (sub_pos.mpr hν)
  have hcrit := (integrable_power_regular_sublevel I g f a hf hr ψ hψ.continuous hcψ hsψ hp).2.2
  have hmass := (integrable_power_regular_sublevel I g f a hf hr ψ hψ.continuous hcψ hsψ
    (show (0 : ℝ) < 2 by norm_num)).2.2
  have henergy := (integrable_energy_regular_sublevel I g f a hf hr ψ hψ hcψ hsψ).2.2
  dsimp only
  rw [hcrit, hmass, henergy]
end RicciFlow.Analysis.Sobolev
