/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WeightedTimeEnergy
import RicciFlow.Bamler.Entropy.PointedCurvatureEnergy
import RicciFlow.Bamler.Structure.WeightedBoundaryEnergy

/-!
# Logarithmic weighted curvature integral for the actual kernel

This proves Bamler III `eq_nab2f_Ric_ealphf` on the slightly enlarged
inner band. The only geometric bound assumed is the outer Nash lower bound.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A dimension/entropy constant for the integrated weighted curvature. -/
def weightedCurvatureTimeConstant (n : ℕ) (Y : ℝ) : ℝ :=
  136 * (8 * weightedEnergySourceConstant n Y +
    weightedEnergyBoundaryConstant n Y / (2 * (200 * ((n : ℝ) + 2))) +
    512 * (200 * ((n : ℝ) + 2)) * weightedEnergyBoundaryConstant n Y)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted Hessian/Ricci integral grows at most logarithmically
as the terminal cutoff approaches the pole. Radius and base time are arbitrary. -/
theorem integral_exp_kernelPotential_curvature_le_log
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r θ α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (2560 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    (∫ t in (T - (11 / 10) * r ^ 2)..(T - θ * r ^ 2), (T - t) *
      ∫ x, Real.exp (α * kernelPotential S.base.metric K t T p x) *
        (normSq0S (S.base.metric t) x 2
          (hessTensorAt (S.base.metric t) (kernelPotential S.base.metric K t T p) x) +
          normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      weightedCurvatureTimeConstant (Module.finrank ℝ E) Y * |Real.log θ| := by
  let n : ℝ := Module.finrank ℝ E
  let s := T - (19 / 10 : ℝ) * r ^ 2
  let d := T - θ * r ^ 2 / 2
  let f := fun t => kernelPotential S.base.metric K t T p
  let w := fun t => perelmanDifferentialBracket (S.base.metric t) (T - t) (f t)
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let F := fun t => ∫ x, (w t x + (T - t) * metricScalarAt (S.base.metric t) x) *
    Real.exp (α * f t x) ∂ν t
  let G := fun t => ∫ x, Real.exp (α * f t x) *
    (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) ∂ν t
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have has : a < s := by dsimp only [s]; linarith only [ha, hr2]
  have hdT : d < T := by dsimp only [d]; nlinarith only [mul_pos hθ.1 hr2]
  have hsd : s < d := by
    have hθr := mul_le_mul_of_nonneg_right hθ.2 hr2.le
    dsimp only [s, d]
    nlinarith only [hθr, hr2]
  have htime (t : ℝ) (ht : t ∈ Icc s d) : t ∈ Ioo a T :=
    ⟨has.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hinner (t : ℝ) (ht : t ∈ Icc s d) : t ∈ Ico s T :=
    ⟨ht.1, (htime t ht).2⟩
  have hFd (t : ℝ) (ht : t ∈ Icc s d) : DifferentiableAt ℝ F t :=
    (integral_exp_kernelPotential_energy_hasDerivAt S hS hflow hg hK
      (htime t ht) hTb p α).differentiableAt
  have hFc : ContinuousOn F (Icc s d) :=
    fun t ht => (hFd t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc s d) :=
    integral_exp_kernelPotential_curvature_continuousOn S hS hK hg has.le hsd hdT hTb
      (fun t ht => hcarrier ⟨(htime t ht).1.le, (htime t ht).2.le⟩) p α
  have hGpos (t : ℝ) (_ht : t ∈ Icc s d) : 0 ≤ G t :=
    integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (normSq0S_nonneg _ _ _ _) (normSq0S_nonneg _ _ _ _)))
  have haα : 0 ≤ α := hα.1
  have hsmall : α * (2560 * (n + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hα.2
  have hquarter : α ≤ 1 / 4 := by nlinarith only [hsmall, mul_nonneg hn haα]
  have hsrc : 0 ≤ weightedEnergySourceConstant (Module.finrank ℝ E) Y := by
    unfold weightedEnergySourceConstant
    positivity
  have hbnd : 0 ≤ weightedEnergyBoundaryConstant (Module.finrank ℝ E) Y := by
    unfold weightedEnergyBoundaryConstant
    positivity
  have hs (t : ℝ) (ht : t ∈ Ioo s d) :
      -deriv F t ≤ weightedEnergySourceConstant (Module.finrank ℝ E) Y / (T - t) -
        (T - t) * G t / 8 := by
    have hh := neg_deriv_weighted_energy_le_on_inner_slab S hS hflow hcarrier hg hK
      ha hr hTb (hinner t (Ioo_subset_Icc_self ht)) p hα hN
    change -deriv F t ≤ _ - ((T - t) / 8) * G t at hh
    simpa only [div_mul_eq_mul_div] using hh
  have hb (t : ℝ) (ht : t ∈ Ioo s d) (β : ℝ) (hβ : 0 < β) :
      |F t| ≤ (200 * (n + 2)) * β * (T - t) ^ 2 * G t +
        weightedEnergyBoundaryConstant (Module.finrank ℝ E) Y * (β + 1 / β) :=
    abs_weighted_energy_le_on_inner_slab S hS hflow hcarrier hg hK ha hr hTb
      (hinner t (Ioo_subset_Icc_self ht)) p ⟨haα, hquarter⟩ hβ hN
  exact integral_inner_time_energy_le_log hr hθ (by positivity) hsrc hbnd hFc
    (fun t ht => hFd t (Ioo_subset_Icc_self ht)) hGc hGpos hs hb

end RicciFlow.Bamler.Structure
