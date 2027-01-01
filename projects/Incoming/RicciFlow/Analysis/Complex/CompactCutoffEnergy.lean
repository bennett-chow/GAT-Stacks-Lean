/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.CurrentLinear
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TopIntegralNonneg

/-!
# Global native cutoff energy from curvature and Stokes

All forms and integrals live on the original complex manifold. Compactness
supplies support for global Stokes. The curvature inequality gives the energy
upper bound; uniform cohomological mass and physical-energy identification are
separate geometric steps.
-/
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace ComplexManifold.CompactCutoffEnergy
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open PotentialCurrent

universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] in
private theorem derivative_dc_wedge {m : ℕ} (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (T : Form E M m) (hdT : exteriorDerivative T = 0) :
    castForm (by omega : 1 + m + 1 = 2 + m)
      (exteriorDerivative (wedge (manifoldDc J u u.contMDiff) T)) =
      wedge (manifoldDdc J u u.contMDiff) T := by
  have hz : wedge (manifoldDc J u u.contMDiff) (0 : Form E M (m + 1)) = 0 := by
    simpa only [zero_smul] using
      wedge_smul (0 : ℝ) (manifoldDc J u u.contMDiff) (0 : Form E M (m + 1))
  have h := exteriorDerivative_wedge (manifoldDc J u u.contMDiff) T
  rw [hdT, hz, smul_zero, add_zero] at h
  change castForm (Nat.add_assoc 1 m 1)
      (exteriorDerivative (wedge (manifoldDc J u u.contMDiff) T)) =
    castForm (by omega : 2 + m = 1 + (m + 1))
      (wedge (manifoldDdc J u u.contMDiff) T) at h
  have hh := congrArg (castForm (by omega : 1 + (m + 1) = 2 + m)) h
  simpa only [castForm_castForm, castForm_rfl] using hh

/-- Actual global Stokes for du wedge dcu against the original closed weight. -/
theorem cutoff_green {m N : ℕ} (hm : 2 + m = N)
    (b : Module.Basis (Fin N) ℝ E) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (T : Form E M m) (hdT : exteriorDerivative T = 0) :
    topIntegral b (castForm (by omega)
      (differentialWedge u (wedge (manifoldDc J u u.contMDiff) T))) =
      -topIntegral b (castForm hm (u • wedge (manifoldDdc J u u.contMDiff) T)) := by
  have h := topIntegral_castForm_smul_exteriorDerivative (by omega) b u
    (wedge (manifoldDc J u u.contMDiff) T) isCompact_univ
      (fun _ hx => (hx (mem_univ _)).elim)
  have he : castForm (by omega : 1 + m + 1 = N)
      (u • exteriorDerivative (wedge (manifoldDc J u u.contMDiff) T)) =
      castForm hm (u • wedge (manifoldDdc J u u.contMDiff) T) := by
    rw [← derivative_dc_wedge u T hdT, castForm_fun_smul, castForm_fun_smul,
      castForm_castForm]
  rw [he] at h
  linarith

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
private theorem weighted_curvature_nonneg (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) (B D : Form E M 2)
    (hB : IsSemipositive11 B) {a : ℝ} (ha : 0 ≤ a)
    (hD : IsSemipositive11 (D + a • B)) : IsSemipositive11 (u • D + a • B) := by
  constructor
  · intro x v w
    have h := hD.1 x v w
    change D x ![J x v, J x w] + a * B x ![J x v, J x w] =
      D x ![v, w] + a * B x ![v, w] at h
    rw [hB.1 x v w] at h
    change u x * D x ![J x v, J x w] + a * B x ![J x v, J x w] =
      u x * D x ![v, w] + a * B x ![v, w]
    rw [hB.1 x v w]
    congr 1
    congr 1
    linarith
  · intro x v
    have h := hD.2 x v
    change 0 ≤ D x ![v, J x v] + a * B x ![v, J x v] at h
    have h₁ := mul_nonneg (hu x).1 h
    have h₂ := mul_nonneg (sub_nonneg.mpr (hu x).2) (mul_nonneg ha (hB.2 x v))
    change 0 ≤ u x * D x ![v, J x v] + a * B x ![v, J x v]
    nlinarith

/-- The global cutoff energy upper bound uses only the original positive closed
weight, the curvature lower bound, and the scalar range [0,1]. -/
theorem cutoff_energy_le {n : ℕ} (b : Module.Basis (Fin ((n + 1) * 2)) ℝ E)
    (hb : IsComplexOriented b) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1)
    (B : Form E M 2) (hB : IsSemipositive11 B) {a : ℝ} (ha : 0 ≤ a)
    (hcurv : IsSemipositive11 (manifoldDdc J u u.contMDiff + a • B))
    (T : Form E M (2 * n)) (hdT : exteriorDerivative T = 0)
    (hT : IsStronglyPositive T) :
    topIntegral b (castForm (by omega)
      (differentialWedge u (wedge (manifoldDc J u u.contMDiff) T))) ≤
      a * topIntegral b (castForm (by omega) (wedge B T)) := by
  let D := manifoldDdc J u u.contMDiff
  have hp := weighted_curvature_nonneg u hu B D hB ha hcurv
  have hpos := PositiveIntegral.topIntegral_wedge_nonneg_of_isSemipositive11
    (by omega : 2 * n + 2 = (n + 1) * 2) b hb hp (by omega) (by
      simpa only [castForm_rfl] using hT)
  have he : wedge (u • D + a • B) T = u • wedge D T + a • wedge B T := by
    apply ContMDiffSection.ext
    intro x
    let Dx : E [⋀^Fin 2]→L[ℝ] ℝ := D x
    let Bx : E [⋀^Fin 2]→L[ℝ] ℝ := B x
    let Tx : E [⋀^Fin (2 * n)]→L[ℝ] ℝ := T x
    change ((u x • Dx + a • Bx) ∧[ℝ] Tx) =
      (u x • (Dx ∧[ℝ] Tx) + a • (Bx ∧[ℝ] Tx))
    rw [ContinuousAlternatingMap.add_wedge, ContinuousAlternatingMap.smul_wedge,
      ContinuousAlternatingMap.smul_wedge]
  rw [he, castForm_add, topIntegral_add b _ _ isCompact_univ isCompact_univ
    (fun _ hx => (hx (mem_univ _)).elim) (fun _ hx => (hx (mem_univ _)).elim),
    castForm_smul, topIntegral_smul] at hpos
  rw [cutoff_green (by omega) b u T hdT]
  change -topIntegral b (castForm (by omega) (u • wedge D T)) ≤ _
  linarith

end ComplexManifold.CompactCutoffEnergy
