/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import BallInputCutoff
import ScalarKahler
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates

/-! # The comparison pole gives cutoffs at every fixed outgoing time

The lower metric bound can deteriorate as the time tends to zero.
It controls only the logarithm used to construct the cutoffs.
-/

open Set Filter Manifold MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

open private scalar_laplacian_sum from ScalarKahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

/-- Reuse the logarithmic pole and the proper-time lower bound in the volume
comparison. The function used on this slice is d / (1 + C) times the pole. -/
theorem outgoing_cutoffs_of_slab (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g)
    (hfin : IsFiniteMeasure (riemannianVolumeMeasure II M g))
    (H : DifferentialForm II M 2) (ℓ : M → ℝ) (hl : ContMDiff II 𝓘(ℝ) ∞ ℓ)
    (hn : ∀ x, ℓ x ≤ 0) (hk : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x})
    {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (hlog : ∀ x, SemiposAt (manifoldDdc JJ ℓ hl + C • H) x)
    (hlow : ∀ x, SemiposAt (canonicalFundamentalForm g - d • H) x) :
    let μ := riemannianVolumeMeasure II M g
    ∃ χ : ℕ → M → ℝ, (∀ k, ContMDiff II 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k)) ∧
      (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => χ k x) atTop (𝓝 1)) ∧
      Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x) ∂μ)
        atTop (𝓝 0) := by
  let a := d / (1 + C)
  have hp := add_pos_of_pos_of_nonneg one_pos hC
  let P : C^∞⟮II, M; ℝ⟯ := ⟨ℓ, hl⟩
  refine outgoing_cutoffs_of_pole g P (ContMDiffMap.const 0) a 0 (div_pos hd hp)
    hk hn (fun _ => (abs_zero).le) ?_ hfin
  intro x
  rw [Δ_g_const, sub_zero, scalar_laplacian_sum g hg, Finset.mul_sum]
  have he : -(Module.finrank ℝ E : ℝ) =
      ∑ _i : Fin (Module.finrank ℝ E), (-1 : ℝ) := by simp
  rw [he]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := smoothOrthoFrameBasis g x i
  have hnorm : g.inner x u u = 1 := by
    simpa only [u, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      (CurvedMapEnergy.frame_orthonormal g x i i).trans (ite_eq_left rfl)
  have h₁ := hlog x u
  have h₂ := hlow x u
  rw [form_add_apply, form_smul_apply] at h₁
  rw [form_sub_apply, form_smul_apply, canonicalFundamentalForm_apply g hg.1, hg.1, hnorm] at h₂
  change -1 ≤ a * manifoldDdc JJ ℓ hl x ![u, JJ x u]
  apply (mul_le_mul_iff_right₀ hp).mp
  have h₃ := congrArg (fun z : ℝ => z * manifoldDdc JJ ℓ hl x ![u, JJ x u])
    (show a * (1 + C) = d from div_mul_cancel₀ _ hp.ne')
  linarith only [mul_nonneg hd.le h₁, mul_nonneg hC h₂, h₃]

end MMPCheck.Projective
