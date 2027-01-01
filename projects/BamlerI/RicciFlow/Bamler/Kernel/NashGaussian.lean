/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactGaussian
import RicciFlow.Bamler.Kernel.GaussianSeedTransfer
import RicciFlow.Bamler.Kernel.GaussianUniformOfSeed

/-!
# Entropy-normalized Gaussian bounds for the actual heat kernel

Compact smooth geometry produces a rough Gaussian estimate for the same kernel.
The Ricci-flow center-location and entropy-sign theorems transfer it to every
actual center. The uniform bootstrap removes both geometric seed constants.

This gives the first two inequalities of Bamler I, arXiv:2008.07093v3,
`Thm_HK_pointwise_Gaussian`, equations `eq_Gaussian_HK_bound_1` and
`eq_Gaussian_HK_bound_2`, with width `8 + ε` and the original entropy reference.
The extra-past entropy replacements in the final sentence remain separate.
The explicit setting is compact, preconnected, boundaryless, and positively
dimensional; this module does not reconcile other ambient source conventions.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- A dimension, signed scalar-time, and slack coefficient for both source
Gaussian inequalities. It contains no metric, kernel, or geometric seed. -/
def gaussianKernelBound (n : ℕ) (u ε : ℝ) : ℝ :=
  gaussianImprovementThreshold n ε (8 + ε) (max 0 (-u))

/-- The selected Gaussian coefficient obeys the source's large-constant
convention for every signed scalar parameter and every slack value. -/
theorem one_lt_gaussianKernelBound {n : ℕ} (hn : 0 < n) (u ε : ℝ) :
    1 < gaussianKernelBound n u ε :=
  one_lt_gaussianImprovementThreshold hn (le_max_left _ _)

theorem gaussianKernelBound_pos {n : ℕ} (hn : 0 < n) (u ε : ℝ) :
    0 < gaussianKernelBound n u ε :=
  zero_lt_one.trans (one_lt_gaussianKernelBound hn u ε)

/-- The coefficient is jointly continuous in the signed scalar-time parameter
and positive slack, including across zero scalar deficit. -/
theorem continuousOn_gaussianKernelBound {n : ℕ} (hn : 0 < n) :
    ContinuousOn (fun p : ℝ × ℝ => gaussianKernelBound n p.1 p.2) {p | 0 < p.2} := by
  let f : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2, 8 + p.2, max 0 (-p.1))
  have hf : Continuous f :=
    continuous_snd.prodMk
      ((continuous_const.add continuous_snd).prodMk (continuous_const.max continuous_fst.neg))
  have hmaps : MapsTo f {p | 0 < p.2}
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2} := by
    intro p hp
    change 0 < p.2 ∧ 0 < 8 + p.2 ∧ 0 ≤ max 0 (-p.1)
    exact ⟨hp, add_pos (by norm_num) (show 0 < p.2 from hp), le_max_left _ _⟩
  change ContinuousOn
    (fun p : ℝ × ℝ => gaussianImprovementThreshold n p.2 (8 + p.2) (max 0 (-p.1)))
    {p | 0 < p.2}
  exact (continuousOn_gaussianImprovementThreshold hn).comp
    (f := f) hf.continuousOn hmaps

end RicciFlow.Bamler.HeatKernelBootstrap

namespace RicciFlow.Bamler.Entropy

open RicciFlow.Bamler.HeatKernelBootstrap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The actual kernel satisfies both width `8 + ε` Gaussian inequalities with
the same dimension/scalar/slack coefficient. An initial-slice scalar lower
bound suffices. No Gaussian seed or other analytic estimate is supplied. -/
theorem kernel_gaussian_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (hε : 0 < ε) (x : M) :
    (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ y : M,
      K x t y s ≤ gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    (∀ y y' : M, K x t y s * K x t y' s ≤
      gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 /
          ((8 + ε) * (t - s)))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hab : a < b := (has.trans_lt hst).trans_le htb
  obtain ⟨A, hA, B, hB, hpole⟩ := hg.exists_uniform_gaussian_bound hab
  obtain ⟨C₀, hC₀, Q₀, hQ₀, hcenter⟩ :=
    exists_center_entropy_gaussian_seed_of_pole_gaussian_seed
      S hS hK hab hg hflow hcarrier ⟨A, hA, B, hB, hpole K hK⟩
  have hseed : ∃ Q : ℝ, 0 < Q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ r ∈ Ioc s t, ∀ v z : M, IsHnCenter S.family.metric K v r s z → ∀ w : M,
        K v r w s ≤ C * (r - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy S.family.metric K s r v) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 /
            (Q * (r - s))) :=
    ⟨Q₀, hQ₀, C₀, hC₀, fun r hr v z hz w =>
      hcenter s r has hr.1 (hr.2.trans htb) v z hz w⟩
  have hdeficit : -Rmin * (t - s) ≤ max 0 (-(Rmin * (t - s))) := by
    simpa only [neg_mul] using le_max_right (0 : ℝ) (-(Rmin * (t - s)))
  exact kernel_gaussian_bounds_of_uniform_seed S hS hK hg hflow hcarrier
    has hst htb hn Rmin hR hε (le_max_left _ _) hdeficit hseed t ⟨hst, le_rfl⟩ x

/-- The first two inequalities of `Thm_HK_pointwise_Gaussian`, with the printed
scalar lower bound on the whole closed interval. The entropy reference,
source-time distances, width, and shared coefficient are unchanged. -/
theorem kernel_gaussian_bounds_of_scalar_lower_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric q) y)
    (hε : 0 < ε) (x : M) :
    (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ y : M,
      K x t y s ≤ gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    (∀ y y' : M, K x t y s * K x t y' s ≤
      gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 /
          ((8 + ε) * (t - s)))) :=
  kernel_gaussian_bounds S hS hK hg hflow hcarrier has hst htb hn Rmin
    (hR s ⟨le_rfl, hst.le⟩) hε x

end RicciFlow.Bamler.Entropy
