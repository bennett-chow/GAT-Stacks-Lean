/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelHarnack
import RicciFlow.Analysis.Calculus.Deriv.DiagonalSqrtBound

/-!
# The original diagonal lower bound for the actual Ricci kernel

The proved Harnack sign and exact potential equation give the differential
inequality for the square-root integrating factor. The original diagonal pole
law fixes its boundary value and gives the exact coefficient one third, for
arbitrary real scalar-curvature upper bounds and through the oldest time face.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open RicciFlow.Analysis.Calculus
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual potential obeys the exact pointwise differential inequality
needed along a fixed spatial point; no scalar-curvature sign is assumed. -/
theorem terminalPotential_diagonal_differential {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T ρ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hE : WeightedTerminalEntropyLaw S.base.metric K a b)
    (hT : T ∈ Ioc a b) (hρ : ρ ∈ Ioo 0 (T - a)) (p : M) :
    2 * ρ * deriv (fun r => terminalPotential (Module.finrank ℝ E) K p T r p) ρ +
      terminalPotential (Module.finrank ℝ E) K p T ρ p ≤ ρ * S.scalar (T - ρ) p := by
  have hv := terminalV_nonpos S hS hreg hg hK hE hT ⟨hρ.1, hρ.2.le⟩ p p
  rw [terminalV_eq_slicePerelmanV] at hv
  unfold slicePerelmanV at hv
  have hu := terminalDensity_pos hK hT.2 ⟨hρ.1, hρ.2.le⟩ p p
  have hbr := nonpos_of_mul_nonpos_left hv hu
  rw [(terminalPotential_hasDerivAt S hS hreg hK hT.2 hρ p p).deriv]
  have henergy := metric_inner_self_nonneg (S.base.metric (T - ρ)) p
    (gradientFun (S.base.metric (T - ρ)) (terminalPotential (Module.finrank ℝ E) K p T ρ) p)
  have hn : 2 * ρ * ((Module.finrank ℝ E : ℝ) / (2 * ρ)) = (Module.finrank ℝ E : ℝ) := by
    field_simp [hρ.1.ne']
  dsimp only [terminalPotential, sliceLaplacian, SolutionOn.scalar, SolutionFamily.scalar] at *
  nlinarith only [hbr, hn, mul_nonneg hρ.1.le henergy]

/-- The exact original diagonal potential and density bounds, including the
oldest face and any real curvature upper bound, follow for the same kernel. -/
theorem terminalDensity_diagonal_lower {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hE : WeightedTerminalEntropyLaw S.base.metric K a b)
    (hdiag : DiagonalBoundaryLaw (E := E) K a b)
    (hT : T ∈ Ioc a b) (hτ : τ ∈ Ioc 0 (T - a)) (p : M) (C : ℝ)
    (hC : ∀ ρ ∈ Ioc (0 : ℝ) τ, S.scalar (T - ρ) p ≤ C) :
    terminalPotential (Module.finrank ℝ E) K p T τ p ≤ C * τ / 3 ∧
    (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-C * τ / 3) ≤
      terminalDensity K p T τ p := by
  let f := fun r => terminalPotential (Module.finrank ℝ E) K p T r p
  have hf : ContinuousOn f (Ioc 0 τ) :=
    (terminalPotential_contMDiffOn hK hT.2 p (Module.finrank ℝ E)).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨⟨hr.1, hr.2.trans hτ.2⟩, mem_univ p⟩)
  have hdf (ρ : ℝ) (hρ : ρ ∈ Ioo 0 τ) : HasDerivAt f (deriv f ρ) ρ :=
    (terminalPotential_hasDerivAt S hS hreg hK hT.2
      ⟨hρ.1, hρ.2.trans_le hτ.2⟩ p p).differentiableAt.hasDerivAt
  have hineq (ρ : ℝ) (hρ : ρ ∈ Ioo 0 τ) : 2 * ρ * deriv f ρ + f ρ ≤ C * ρ := by
    have hh := terminalPotential_diagonal_differential S hS hreg hg hK hE hT
      ⟨hρ.1, hρ.2.trans_le hτ.2⟩ p
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left (hC ρ ⟨hρ.1, hρ.2.le⟩) hρ.1.le])
  have hzero := (hdiag T hT p).2
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hT.1)] at hzero
  have hbound := diagonal_sqrt_potential_bound f (deriv f) hf hdf hineq hzero τ ⟨hτ.1, le_rfl⟩
  refine ⟨hbound, ?_⟩
  have he := congrFun (density_potential (Module.finrank ℝ E) (terminalDensity K p T τ)
    hτ.1 (terminalDensity_pos hK hT.2 hτ p)) p
  change perelmanDensityPrefactor (Module.finrank ℝ E) τ * Real.exp (-f τ) =
    terminalDensity K p T τ p at he
  rw [← he]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [f] at hbound; linarith))
    (prefactor_pos (Module.finrank ℝ E) hτ.1).le

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
