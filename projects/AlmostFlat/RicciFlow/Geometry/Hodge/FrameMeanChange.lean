/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameChange
import RicciFlow.Geometry.Hodge.FrameProjectionCoefficients
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction
import RicciFlow.Geometry.Hodge.FrameSmoothProjectedSolution

/-! # Constant changes of orthonormal frame preserve the actual mean

The genuine Hilbert projection is unchanged when two actual full orthonormal
frames are related by constant coefficients. No connectedness is required.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (Y : κ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hXframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (hXorth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
  (A : κ → ι → ℝ) (hY : ∀ i x, Y i x = ∑ j, A i j • X j x)

/-- Smooth coefficient mean zero is exactly vanishing of the actual Hilbert
projection represented as a smooth form. -/
theorem mem_smoothMeanZeroFrameForms_iff_projection_eq_zero {k : ℕ}
    (α : DifferentialForm I M k) :
    α ∈ smoothMeanZeroFrameForms g X hXframe hXorth k ↔
      frameMeanProjection g X hXframe hXorth k (toFormL2 g k α) = 0 := by
  rw [mem_smoothMeanZeroFrameForms_iff,
    ← coefficientIntegralsL2_smooth_eq_zero_iff g X hXframe hXorth α,
    ← frameMeanProjectionL2_eq_zero_iff]
  rw [← toFormL2_frameMeanProjection, ← map_zero (toFormL2 g k)]
  exact (toFormL2_injective g k).eq_iff

include hY in
/-- The actual smooth representative of the Hilbert mean projection is
independent of a constant change between full orthonormal frames. -/
theorem frameMeanProjection_change_frame {k : ℕ} (α : DifferentialForm I M k) :
    frameMeanProjection g X hXframe hXorth k (toFormL2 g k α) =
      frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α) := by
  have he (v : Fin k → κ) :
      formCoefficient Y (frameMeanProjection g X hXframe hXorth k (toFormL2 g k α)) v =
        formCoefficient Y (frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α)) v := by
    ext x
    rw [formCoefficient_frameMeanProjection_smooth,
      formCoefficient_change_fields X Y A hY,
      formCoefficient_change_fields X Y A hY α v, map_sum]
    change (ContMDiffMap.coeFnAddMonoidHom
      (∑ w : Fin k → ι, (∏ a, A (v a) (w a)) •
        formCoefficient X (frameMeanProjection g X hXframe hXorth k (toFormL2 g k α)) w)) x = _
    rw [map_sum, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (∏ a, A (v a) (w a)) *
      formCoefficient X (frameMeanProjection g X hXframe hXorth k (toFormL2 g k α)) w x = _
    rw [formCoefficient_frameMeanProjection_smooth, map_smul]
    simp only [smul_eq_mul]
    ring
  calc
    _ = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → κ,
        scalarMultiply
          (formCoefficient Y (frameMeanProjection g X hXframe hXorth k (toFormL2 g k α)) v)
          (coefficientRepresenter g Y k v) :=
      (sum_coefficients_coframe g Y hYframe hYorth _).symm
    _ = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → κ,
        scalarMultiply
          (formCoefficient Y (frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α)) v)
          (coefficientRepresenter g Y k v) := by simp only [he]
    _ = _ := sum_coefficients_coframe g Y hYframe hYorth _

include hY in
/-- The genuine smooth complementary projection is also unchanged. -/
theorem frameMeanComplement_change_frame {k : ℕ} (α : DifferentialForm I M k) :
    frameMeanComplement g X hXframe hXorth k α =
      frameMeanComplement g Y hYframe hYorth k α := by
  change α - frameMeanProjection g X hXframe hXorth k (toFormL2 g k α) =
    α - frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α)
  rw [frameMeanProjection_change_frame g X Y hXframe hXorth hYframe hYorth A hY]

include hY in
/-- The actual smooth mean-zero subspace has the same frame independence. -/
theorem mem_smoothMeanZeroFrameForms_change_frame {k : ℕ} (α : DifferentialForm I M k) :
    α ∈ smoothMeanZeroFrameForms g X hXframe hXorth k ↔
      α ∈ smoothMeanZeroFrameForms g Y hYframe hYorth k := by
  rw [mem_smoothMeanZeroFrameForms_iff_projection_eq_zero,
    mem_smoothMeanZeroFrameForms_iff_projection_eq_zero,
    frameMeanProjection_change_frame g X Y hXframe hXorth hYframe hYorth A hY]

end DifferentialGeometry.Geometry.Hodge.Frame
