/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGramCeiling
import OriginalDiscDelayedTensorSources

/-! # An upper metric bound from the physical density and a lower metric bound -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open Matrix

/-- A pointwise comparison in the original physical normalization.
The volume density is the square root of the real Gram ratio. -/
def nativeDiscMetricCeilingContract (h g : SmoothRiemannianMetric II M) : Prop :=
  ∀ (x : M) (c C : ℝ), 0 < c → 0 < C →
    (∀ v : TangentSpace II x, c * h.inner x v v ≤ g.inner x v v) →
    riemannianVolumeDensity h g x ≤ C →
    ∀ v : TangentSpace II x, g.inner x v v ≤
      ((Module.finrank ℝ E : ℝ) * C ^ 2 / c ^ (Module.finrank ℝ E - 1)) * h.inner x v v

open private diagonal_ceiling from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceCeiling
open private ortho_repr from RicciFlow.Geometry.Operator.KahlerDirichletHessian

/-- Pass the lower comparison to the Gram matrix and recover
the determinant using the volume ratio in precisely this frame. -/
theorem native_disc_metric_ceiling (h g : SmoothRiemannianMetric II M) :
    nativeDiscMetricCeilingContract h g := by
  intro x c C hc _ hl hd u
  let e := smoothOrthoFrameBasis h x
  have ho : ∀ i j, h.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal h x i j
  have hh : MixedTrace.metricGram h x e = 1 := by
    ext i j
    exact (ho i j).trans Matrix.one_apply.symm
  let G := MixedTrace.metricGram g x e
  have hG := MixedTrace.metricGram_posDef g x e
  have hform (m : SmoothRiemannianMetric II M) (v : Fin (Module.finrank ℝ E) → ℝ) :
      v ⬝ᵥ (MixedTrace.metricGram m x e *ᵥ v) =
        m.inner x (e.equivFun.symm v) (e.equivFun.symm v) := by
    have he : MixedTrace.metricGram m x e =
        LinearMap.BilinForm.toMatrix e (m.inner x).toLinearMap₁₂ := by
      ext i j
      simp [MixedTrace.metricGram, LinearMap.BilinForm.toMatrix_apply]
    rw [he, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    rfl
  have ht := native_disc_gram_ceiling G c hG hc (by
    intro v
    have h' := hform h v
    rw [hh, Matrix.one_mulVec] at h'
    rw [h', hform g v]
    exact hl _)
  rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g x e, hh, Matrix.det_one,
    div_one] at hd
  have hdet : G.det ≤ C ^ 2 := (Real.sqrt_le_iff.mp hd).2
  have hb := (le_div_iff₀' (pow_pos hc (Module.finrank ℝ E - 1))).mpr
    (ht.trans (mul_le_mul_of_nonneg_left hdet (Nat.cast_nonneg _)))
  by_cases hu : u = 0
  · simp [hu]
  have hp := h.pos x u hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hp.le)
  refine diagonal_ceiling e (g.inner x).toLinearMap₁₂ ?_ u _ hp ?_
  · intro v
    by_cases hv : v = 0
    · simp [hv]
    exact (g.pos x v hv).le
  have he := congrArg (fun w => h.inner x w u) (e.sum_repr u)
  simpa only [_root_.map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, pow_two, ortho_repr h x e ho] using he

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_metric_ceiling))

end DifferentialGeometry.PDE.RicciFlow
end
