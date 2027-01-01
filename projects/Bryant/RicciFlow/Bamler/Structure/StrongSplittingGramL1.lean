/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientPairing

/-! # Uniform time-slice L1 control of strong splitting Gram errors

Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`,
`eq_nabyinabyj_p` at p = 1 and alpha = 0. Averaging on an earlier
window and the two actual Hessian energies give a scale-invariant
bound on the entire closed epsilon band, without an entropy hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Each Gram entry has L1 error at most `9 * δ / ε` at every time
in the closed epsilon band, for arbitrary positive radius. -/
theorem IsStrongSplittingMap.gram_l1_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 4) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (i j : Fin k) :
    (∫ x, |(S.base.metric t).inner x
      (gradientFun (S.base.metric t) (y i t) x)
      (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)|
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ 9 * δ / ε := by
  have hεpos : 0 < ε := hε.1
  let θ := ε / 2
  let s := splittingStart T δ r
  let d := splittingEnd T δ r
  let c := splittingStart T θ r
  let e := splittingEnd T θ r
  let w := splittingStart T ε r
  let ν := fun q => conjugateKernelMeasure S.base.metric K T p q
  let P := fun q x => (S.base.metric q).inner x
    (gradientFun (S.base.metric q) (y i q) x)
    (gradientFun (S.base.metric q) (y j q) x) - (if i = j then 1 else 0)
  let F := fun q => ∫ x, |P q x| ∂ν q
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [hε.2]⟩
  have hδθ : δ ≤ θ := by dsimp [θ]; linarith only [hδε, hε.1]
  have hθe : θ ≤ ε := by dsimp [θ]; linarith only [hε.1]
  have hδ1 : δ < 1 := hδθ.trans_lt hθ.2
  have hsc : s ≤ c := sub_le_sub_left
    (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδθ) (sq_nonneg r)) T
  have hed : e ≤ d := sub_le_sub_left
    (mul_le_mul_of_nonneg_right hδθ (sq_nonneg r)) T
  have hte : t ≤ e := ht.2.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hθe (sq_nonneg r)) T)
  have hwindow : w - c = r ^ 2 / ε := by
    dsimp only [w, c, θ, splittingStart]
    field_simp [hε.1.ne']
    ring
  have hcw : c < w := sub_pos.mp (hwindow.symm ▸ div_pos (sq_pos_of_pos hr) hε.1)
  have hsub : Icc c e ⊆ Icc s d := Icc_subset_Icc hsc hed
  have hsubi : Ioo c e ⊆ Ioo s d := Ioo_subset_Ioo hsc hed
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  have hθord := splitting_time_order (T := T) hθ.1 hθ.2 hr
  have htime : Icc s d ⊆ Icc a T := fun q hq => ⟨ha.trans hq.1, hq.2.trans hord.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hP : ContinuousOn (Function.uncurry P) (Icc s d ×ˢ univ) :=
    ((gradient_pairing_contMDiffOn_family S.base.metric hmetric (y i) (y j)
      (hy.smooth i) (hy.smooth j)).sub contMDiffOn_const).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      (ha.trans_lt (hord.1.trans hord.2)) hTb p htime (fun q x => |P q x|) hP.abs
  have hpart : (∫ q in c..w, F q) ≤ δ * r ^ 2 := by
    have hm := intervalIntegral.integral_mono_interval (μ := volume) hsc hcw.le
      (ht.1.trans (hte.trans hed))
      (Filter.Eventually.of_forall (fun q => integral_nonneg (fun x => abs_nonneg (P q x))))
      (hFc.intervalIntegrable_of_Icc hord.1.le)
    exact hm.trans ((hy.isWeakSplittingMap hδ hδ1 hr).gram_integral_le
      hK hg ha hTb hδ hδ1 hr i j)
  have havg : (∫ q in c..w, F q) / (w - c) ≤ δ * ε := by
    rw [hwindow]
    calc
      _ ≤ δ * r ^ 2 / (r ^ 2 / ε) :=
        div_le_div_of_nonneg_right hpart (by positivity)
      _ = δ * ε := by field_simp [hε.1.ne', hr.ne']
  have hb := conjugate_gradient_pairing_abs_le_average_add_hessian S hS hK hg
    (ha.trans hsc) hθord.2 hTb (hsubi.trans hflow) (hsub.trans hcarrier) p (y i) (y j)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl))
    (fun q hq x => (hy.heat i q (hsub (Ioo_subset_Icc_self hq)) x).hasDerivAt
      (Icc_mem_nhds (hsubi hq).1 (hsubi hq).2))
    (fun q hq x => (hy.heat j q (hsub (Ioo_subset_Icc_self hq)) x).hasDerivAt
      (Icc_mem_nhds (hsubi hq).1 (hsubi hq).2))
    le_rfl hcw ht.1 hte (if i = j then 1 else 0)
  have hδhalf : δ ≤ θ / 2 := by dsimp [θ]; linarith only [hδε]
  have hi := hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hθ hδhalf hr i
  have hj := hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hθ hδhalf hr j
  have heq : 2 * δ / θ = 4 * δ / ε := by dsimp [θ]; ring
  rw [heq] at hi hj
  have hδε' : δ * ε ≤ δ / ε := by
    apply (le_div_iff₀ hε.1).mpr
    have he2 : ε * ε ≤ 1 := by nlinarith [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
    nlinarith only [mul_le_mul_of_nonneg_left he2 hδ.le]
  change F t ≤ _
  change F t ≤ (∫ q in c..w, F q) / (w - c) + _ + _ at hb
  have hall := (add_le_add (add_le_add havg hi) hj)
  have hbound : F t ≤ δ * ε + 4 * δ / ε + 4 * δ / ε := hb.trans hall
  calc
    F t ≤ δ * ε + 4 * δ / ε + 4 * δ / ε := hbound
    _ ≤ δ / ε + 4 * δ / ε + 4 * δ / ε := by gcongr
    _ = 9 * δ / ε := by ring

/-- The literal p=1, alpha=0 Gram clause of the splitting proposition,
with an explicit dimension-free tolerance and no entropy requirement. -/
theorem IsStrongSplittingMap.gram_l1_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hδε : δ ≤ min (ε / 4) (ε ^ 2 / 9)) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (i j : Fin k) :
    (∫ x, |(S.base.metric t).inner x
      (gradientFun (S.base.metric t) (y i t) x)
      (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)|
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε := by
  apply (hy.gram_l1_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hε (hδε.trans (min_le_left _ _)) hr ht i j).trans
  apply (div_le_iff₀ hε.1).mpr
  nlinarith only [hδε.trans (min_le_right _ _)]

end RicciFlow.Bamler.Structure
