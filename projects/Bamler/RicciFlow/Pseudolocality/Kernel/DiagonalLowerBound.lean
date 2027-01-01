/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Deriv.DiagonalSqrtBound
import RicciFlow.Pseudolocality.Kernel.PotentialConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.PerelmanV

/-! # The exact diagonal lower bound from the actual Perelman density -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Kernel
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual potential and Perelman density yield the precise diagonal
estimate. Only the individual square-root terminal condition and the scalar
bound at the chosen point are used; the bound C may be negative. -/
theorem perelman_diagonal_lower_bound
    {D : RealTimeInterval} {T C : ℝ}
    (hcarrier : D.carrier = Ioc 0 T) (hregular : D.regular = Ioo 0 T)
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (R u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G (fun t x => -R t x) u)
    (hpos : ∀ t ∈ Ioc 0 T, ∀ x, 0 < u t x) (p : M)
    (hv : ∀ t ∈ Ioo 0 T, perelmanV G R u t p ≤ 0)
    (hR : ∀ t ∈ Ioo 0 T, R t p ≤ C)
    (hzero : Tendsto
      (fun t => Real.sqrt t * perelmanPotential (Module.finrank ℝ E) t (u t) p)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioc 0 T,
      perelmanPotential (Module.finrank ℝ E) t (u t) p ≤ C * t / 3 ∧
      perelmanDensityPrefactor (Module.finrank ℝ E) t * Real.exp (-C * t / 3) ≤ u t p ∧
      0 < perelmanDensityPrefactor (Module.finrank ℝ E) t * Real.exp (-C * t / 3) := by
  let d := Module.finrank ℝ E
  let f := fun t => perelmanPotential d t (u t) p
  let fp := fun t =>
    laplacianAt G t (perelmanPotential d t (u t)) p -
      (G.metric t).inner p (gradientAt G t (perelmanPotential d t (u t)) p)
        (gradientAt G t (perelmanPotential d t (u t)) p) + R t p - (d : ℝ) / (2 * t)
  have huc : ContinuousOn (fun t => u t p) (Ioc 0 T) := by
    have hh := hu.jointCont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨by change t ∈ D.carrier; rw [hcarrier]; exact ht, mem_univ p⟩)
    exact hh
  have hfc : ContinuousOn f (Ioc 0 T) := by
    have hh := (contDiffOn_perelmanPotential_value d).continuousOn.comp
      (continuous_id.continuousOn.prodMk huc) (fun t ht => ⟨ht.1, hpos t ht p⟩)
    exact hh
  have hdf (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt f (fp t) t := by
    have hh := potential_pde D G (fun t x => -R t x) u d hu
      (by simpa only [hregular] using ht) ht.1 (hpos t ⟨ht.1, ht.2.le⟩) p
    simpa only [f, fp, gradientAt, neg_neg, sub_neg_eq_add] using hh
  have hineq (t : ℝ) (ht : t ∈ Ioo 0 T) : 2 * t * fp t + f t ≤ C * t := by
    have hsign := nonpos_of_mul_nonpos_left (hv t ht) (hpos t ⟨ht.1, ht.2.le⟩ p)
    have hgrad := metric_inner_self_nonneg (G.metric t) p
      (gradientAt G t (perelmanPotential d t (u t)) p)
    have hcancel : 2 * t * ((d : ℝ) / (2 * t)) = d := by
      field_simp [ne_of_gt ht.1]
    change t * (2 * laplacianAt G t (perelmanPotential d t (u t)) p -
      (G.metric t).inner p (gradientAt G t (perelmanPotential d t (u t)) p)
        (gradientAt G t (perelmanPotential d t (u t)) p) + R t p) + f t - d ≤ 0 at hsign
    dsimp only [fp]
    nlinarith [mul_nonneg ht.1.le hgrad, mul_le_mul_of_nonneg_left (hR t ht) ht.1.le]
  have hfbound := RicciFlow.Analysis.Calculus.diagonal_sqrt_potential_bound f fp
    hfc hdf hineq hzero
  intro t ht
  refine ⟨hfbound t ht, ?_, mul_pos (prefactor_pos d ht.1) (Real.exp_pos _)⟩
  have heq := congrFun (density_potential d (u t) ht.1 (hpos t ht)) p
  change perelmanDensityPrefactor d t * Real.exp (-perelmanPotential d t (u t) p) = u t p
    at heq
  rw [← heq]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [hfbound t ht])) (prefactor_pos d ht.1).le

/-- The scalar upper bound is needed only up to the requested time. The
individual terminal condition is reused unchanged on the restricted interval. -/
theorem perelman_diagonal_lower_bound_at
    {D : RealTimeInterval} {T τ C : ℝ}
    (hcarrier : D.carrier = Ioc 0 T) (hregular : D.regular = Ioo 0 T)
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (R u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G (fun t x => -R t x) u)
    (hpos : ∀ t ∈ Ioc 0 T, ∀ x, 0 < u t x) (p : M)
    (hv : ∀ t ∈ Ioo 0 T, perelmanV G R u t p ≤ 0)
    (hzero : Tendsto
      (fun t => Real.sqrt t * perelmanPotential (Module.finrank ℝ E) t (u t) p)
      (𝓝[>] 0) (𝓝 0))
    (hτ : τ ∈ Ioc 0 T) (hR : ∀ t ∈ Ioc 0 τ, R t p ≤ C) :
    perelmanPotential (Module.finrank ℝ E) τ (u τ) p ≤ C * τ / 3 ∧
      perelmanDensityPrefactor (Module.finrank ℝ E) τ * Real.exp (-C * τ / 3) ≤ u τ p ∧
      0 < perelmanDensityPrefactor (Module.finrank ℝ E) τ * Real.exp (-C * τ / 3) := by
  let Dr := RealTimeInterval.openClosed 0 τ τ ⟨hτ.1, le_rfl⟩
  have hsub : Ioc 0 τ ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl hτ.2
  have hsubreg : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hτ.2
  have hur : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr G
      (fun t x => -R t x) u := by
    refine ⟨hu.jointSmooth.mono ?_, hu.jointCont.mono ?_, ?_, ?_⟩
    · exact prod_mono (by change Ioo 0 τ ⊆ D.regular; rw [hregular]; exact hsubreg) Subset.rfl
    · exact prod_mono (by change Ioc 0 τ ⊆ D.carrier; rw [hcarrier]; exact hsub) Subset.rfl
    · intro t ht
      exact hu.sliceSmooth t (by rw [hcarrier]; exact hsub ht)
    · intro t ht
      exact hu.equation t (by rw [hregular]; exact hsubreg ht)
  exact perelman_diagonal_lower_bound rfl rfl G R u hur
    (fun t ht => hpos t (hsub ht)) p (fun t ht => hv t (hsubreg ht))
    (fun t ht => hR t ⟨ht.1, ht.2.le⟩) hzero τ ⟨hτ.1, le_rfl⟩

/-- The exact original diagonal estimate for the actual backward Ricci-flow
metric, scalar curvature, potential and Harnack density. The Ricci equation is
not needed for this scalar implication once the adjoint equation and sign hold. -/
theorem ricci_diagonal_lower_bound
    {D Dr : RealTimeInterval} {τMax τ C : ℝ}
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D) (B : ℝ)
    (hcarrier : Dr.carrier = Ioc 0 τMax) (hregular : Dr.regular = Ioo 0 τMax)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (DifferentialGeometry.PDE.RicciFlow.flowG S) B)
      (fun t x => -S.scalar (B - t) x) u)
    (hpos : ∀ t ∈ Ioc 0 τMax, ∀ x, 0 < u t x) (p : M)
    (hv : ∀ t ∈ Ioo 0 τMax,
      perelmanV (reverseFamily (DifferentialGeometry.PDE.RicciFlow.flowG S) B)
        (fun t x => S.scalar (B - t) x) u t p ≤ 0)
    (hzero : Tendsto
      (fun t => Real.sqrt t * perelmanPotential (Module.finrank ℝ E) t (u t) p)
      (𝓝[>] 0) (𝓝 0))
    (hτ : τ ∈ Ioc 0 τMax) (hR : ∀ t ∈ Ioc 0 τ, S.scalar (B - t) p ≤ C) :
    perelmanPotential (Module.finrank ℝ E) τ (u τ) p ≤ C * τ / 3 ∧
      (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-C * τ / 3) ≤
        u τ p ∧
      0 < (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-C * τ / 3) :=
  perelman_diagonal_lower_bound_at hcarrier hregular
    (reverseFamily (DifferentialGeometry.PDE.RicciFlow.flowG S) B)
    (fun t x => S.scalar (B - t) x) u hu hpos p hv hzero hτ hR

end RicciFlow.Pseudolocality.Kernel
