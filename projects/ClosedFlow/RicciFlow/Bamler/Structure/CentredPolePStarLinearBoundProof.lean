/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreForwardC1bcProof
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled
import RicciFlow.Bamler.Structure.ExponentialPotential
import RicciFlow.Bamler.Structure.StrongSplittingSecondMoment
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Analysis.Heat.Evolving.ConservedMean

/-! # The linear `P*` bound of the centred coordinates (C1b, pole child)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(line 6454, proof l.6476–6489), with `Prop_inheriting_bounds` (l.2586), `Prop_int_ealphaf`
(l.2192) and the second-moment clause of `Prop_properties_splitting_map` (l.3824).

`centredPolePStarLinearBound` proves `CentredPolePStarLinearBoundStatement`. For
`(x₁, t₁) ∈ P*(p, T; Λ, 1/8, 1/8)` put `r = T - 1/8`, `τ = κ (1 + Λ)²` and `s = r - τ`. Then
* `Y(x₁, t₁) = ∫ Y dν_{x₁, t₁; s}` (the heat equation of `y` on `[T - δ⁻¹, T + 1]`);
* `dν_{x₁, t₁; s} ≤ C_w e^{f₀/4} dν_{p, T; s}` (`weighted_kernel_measure_comparison_bound`,
  the proved `Prop_inheriting_bounds` with `α₀ = 1/4`, `α₁ = 0`, `D = L₀ = 1`, `L₁ = 1/(4κ)`;
  the `W₁` hypothesis is `W₁ < Λ ≤ √τ`, the scalar bound `R(s) ≥ -n/(2τ)` comes from the
  backward slab of length `≥ τ`, the entropy bound from Nash monotonicity);
* `2 e^{f₀/4} |Y| ≤ Y²/m + m e^{f₀/2}` with `m = 1 + Λ`, `∫ Y² dν_{p,T;s} ≤ 4 (T - s)`
  (`IsStrongSplittingMap.second_moment_bounds` at tolerance `2δ`) and
  `∫ e^{f₀/2} dν_{p,T;s} ≤ e^n` (`integral_exp_kernelPotential_le`, `Prop_int_ealphaf`).
Since `T - s ≤ (1/8 + κ) m²`, `|Y(x₁, t₁)| ≤ C_w (4 (1/8 + κ) + e^n)/2 · m`; the constant is
independent of `Λ₀`, which only enters through the threshold `δ ≤ (2 (κ (1 + Λ₀)² + 2))⁻¹`.

The supplied kernel is restricted to `[T - δ⁻¹, T + 100]`
(`ClosedUnitRicciSource.isKernel_restrict`): the regular set is open, which gives a smooth
collar below `T - δ⁻¹` unless the kernel already starts there, in which case only the upper
end is cut (`volumeRateWithin_eq_of_upperCut`, no smoothness needed).

No child is posited. No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or
`WorkingAssumptionStatement` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

/-! ## Generic restriction of a kernel slab -/

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- Cutting only the upper end of a slab does not change the volume rate before the new end:
near `s < d` both slabs coincide with `[a, d)`. No smoothness is needed. -/
theorem volumeRateWithin_eq_of_upperCut {g : ℝ → SmoothRiemannianMetric I M} {a b d s : ℝ}
    (hdb : d ≤ b) (hsd : s < d) (x : M) :
    volumeRateWithin g a d s x = volumeRateWithin g a b s x := by
  have key (f : ℝ → ℝ) : derivWithin f (Icc a d) s = derivWithin f (Icc a b) s := by
    have hset : Icc a d ∩ Iio d = Icc a b ∩ Iio d := by
      ext r
      simp only [mem_inter_iff, mem_Icc, mem_Iio]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨⟨h1, by linarith⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨⟨h1, h3.le⟩, h3⟩
    rw [← derivWithin_inter (Iio_mem_nhds hsd) (s := Icc a d), hset,
      derivWithin_inter (Iio_mem_nhds hsd)]
  unfold volumeRateWithin
  simp only [key]

/-- At `s ∈ [c, d)` the volume rate of `[c, d]` is that of `[a, b]`, given local smoothness on
a collar `[c', d]` with `a ≤ c' < c`. -/
theorem volumeRateWithin_eq_of_lowerCollar
    {g : ℝ → SmoothRiemannianMetric I M} {a b c' c d s : ℝ}
    (hg : MetricFamilyLocallySmoothOn g c' d) (hac' : a ≤ c') (hc'c : c' < c)
    (hcd : c < d) (hdb : d ≤ b) (hs : s ∈ Ico c d) (x : M) :
    volumeRateWithin g c d s x = volumeRateWithin g a b s x := by
  rw [volumeRateWithin_restrict hg hc'c.le hcd le_rfl ⟨hs.1, hs.2.le⟩ x,
    volumeRateWithin_eq_half_traceTimeDerivMetric g ⟨hc'c.trans_le hs.1, hs.2⟩ x,
    volumeRateWithin_eq_half_traceTimeDerivMetric g
      ⟨hac'.trans_lt (hc'c.trans_le hs.1), hs.2.trans_le hdb⟩ x]

variable [I.Boundaryless] {K : KernelFunction M}

/-- **Restriction of the kernel contract under equal volume rates.** If `K` satisfies the
contract on `[a, b]` and the volume rates of `[c, d] ⊆ [a, b]` agree with those of `[a, b]` on
`[c, d)`, then `K` satisfies the contract on `[c, d]`. -/
theorem IsEvolvingHeatKernel.restrict_of_volumeRateWithin
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hac : a ≤ c) (hdb : d ≤ b)
    (hv : ∀ s ∈ Ico c d, ∀ x, volumeRateWithin g c d s x = volumeRateWithin g a b s x) :
    IsEvolvingHeatKernel g c d K := by
  have hsol : ∀ s ∈ Ico c d, ∀ φ : M → ℝ, Continuous φ →
      IsHeatSolution g s d φ (kernelEvolution g K s φ) := by
    intro s hs φ hφ
    exact (hK.solvesContinuousData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).restrict_terminal
      hdb
  refine ⟨hK.smooth.mono hac hdb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hcs hst htd
    exact hK.positive s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd x y
    exact (hK.forward s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc le_rfl hdb)
  · intro s t hcs hst htd x y
    rw [hv s ⟨hcs, hst.trans_le htd⟩ y]
    exact (hK.adjoint s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc hac le_rfl)
  · intro s t hcs hst htd
    exact hK.integrableEarlier s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.integrableLater s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.mass s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s r t hcs hsr hrt htd
    exact hK.composition s r t (hac.trans hcs) hsr hrt (htd.trans hdb)
  · intro s hs φ hφ u hu
    exact ((isHeatSolution_iff_potential_zero g s d φ u).mp hu).unique
      ((isHeatSolution_iff_potential_zero g s d φ _).mp (hsol s hs φ hφ)) continuousOn_const
  · intro s hs φ hφ
    exact (hK.smoothPositiveTimeData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Ioc_subset_Ioc le_rfl hdb) Subset.rfl)
  · intro s hs φ hφ U hU
    exact Filter.Eventually.filter_mono (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))
      (hK.uniformInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ U hU)
  · intro s hs φ hφ
    exact (hK.smoothInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  · intro t ht x φ hφ
    exact (hK.weakEarlier t ⟨hac.trans_lt ht.1, ht.2.trans hdb⟩ x φ hφ).mono_left
      (nhdsWithin_mono t (Ico_subset_Ico hac le_rfl))
  · intro s hs y φ hφ
    exact (hK.weakLater s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ y φ hφ).mono_left
      (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))

end RicciFlow.Analysis.Heat.Evolving

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The constants -/

/-- The scalar lower bound coefficient: `R(s) ≥ pstarLinR n / τ`. -/
def pstarLinR (n : ℕ) : ℝ := -(n : ℝ) / 2

/-- The backward scale factor `κ`: the comparison time is `s = T - 1/8 - κ (1 + Λ)²`. -/
def pstarLinKappa (n : ℕ) : ℝ := 96 * (kernelProfileLipschitz n 1 (pstarLinR n) : ℝ) ^ 2 + 4

theorem four_le_pstarLinKappa (n : ℕ) : 4 ≤ pstarLinKappa n := by
  unfold pstarLinKappa
  nlinarith [sq_nonneg (kernelProfileLipschitz n 1 (pstarLinR n) : ℝ)]

/-- The later-gap ratio `L₁ = 1 / (4 κ)`. -/
def pstarLinL1 (n : ℕ) : ℝ≥0 :=
  ⟨1 / (4 * pstarLinKappa n), div_nonneg zero_le_one (by linarith [four_le_pstarLinKappa n])⟩

/-- The smallness condition of `weighted_kernel_measure_comparison_bound` at `α₀ = 1/4`,
`α₁ = 0`, `L₁ = 1 / (4 κ)`. -/
theorem pstarLin_small (n : ℕ) :
    32 * (((1 - 1 / 4) / (1 - 0)) / (1 - (1 - 1 / 4) / (1 - 0))) *
      (kernelProfileLipschitz n 1 (pstarLinR n) : ℝ) ^ 2 * (pstarLinL1 n : ℝ) ≤ 1 := by
  have hκ := four_le_pstarLinKappa n
  have e : ((1 - 1 / 4) / (1 - 0)) / (1 - (1 - 1 / 4) / (1 - 0)) = (3 : ℝ) := by norm_num
  rw [e]
  change 32 * 3 * (kernelProfileLipschitz n 1 (pstarLinR n) : ℝ) ^ 2 *
    (1 / (4 * pstarLinKappa n)) ≤ 1
  rw [mul_one_div, div_le_one (by linarith)]
  unfold pstarLinKappa
  nlinarith [sq_nonneg (kernelProfileLipschitz n 1 (pstarLinR n) : ℝ)]

/-- The measure-comparison constant `C_w` of `Prop_inheriting_bounds`. -/
def pstarLinCw (n : ℕ) (A : ℝ) : ℝ :=
  weightedKernelComparisonConstant n (1 / 4) 0 (pstarLinR n) A ((1 : ℝ≥0) : ℝ)
    ((1 : ℝ≥0) : ℝ) (pstarLinL1 n : ℝ)

/-- The final linear constant `C(A)`. -/
def pstarLinConstant (n : ℕ) (A : ℝ) : ℝ :=
  pstarLinCw n A * ((4 * (1 / 8 + pstarLinKappa n) + Real.exp n) / 2)

/-! ## The kernel on the splitting slab -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The supplied kernel restricts to any regular slab `[a, b]` with
`kernelStart ≤ a < b ≤ time`. -/
theorem ClosedUnitRicciSource.isKernel_restrict (X : ClosedUnitRicciSource.{u} E) {a b : ℝ}
    (hka : X.kernelStart ≤ a) (hab : a < b) (hb : b ≤ X.time)
    (hreg : Icc a b ⊆ X.domain.regular) :
    IsEvolvingHeatKernel X.data.S.base.metric a b X.kernel := by
  rcases hka.lt_or_eq with hlt | heq
  · obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp X.domain.regular_isOpen a (hreg ⟨le_rfl, hab.le⟩)
    have hc'a : max X.kernelStart (a - ε / 2) < a := max_lt hlt (by linarith)
    have hreg' : Icc (max X.kernelStart (a - ε / 2)) b ⊆ X.domain.regular := by
      intro t ht
      rcases le_or_gt t a with hta | hta
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, le_max_right X.kernelStart (a - ε / 2)]
      · exact hreg ⟨hta.le, ht.2⟩
    have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg'
    exact X.isKernel.restrict_of_volumeRateWithin hlt.le hb fun s hs x =>
      volumeRateWithin_eq_of_lowerCollar hg (le_max_left _ _) hc'a hab hb hs x
  · subst heq
    exact X.isKernel.restrict_of_volumeRateWithin le_rfl hb fun s hs x =>
      volumeRateWithin_eq_of_upperCut hb hs.2 x

/-! ## One row -/

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **`Lem_splitting_map_HE_control_beyond` on one row.** If `δ⁻¹ ≥ 2 (κ (1 + Λ)² + 2)`, the
centred coordinates are bounded by `C(A) (1 + Λ)` on `P*(p, T; Λ, 1/8, 1/8)`. -/
theorem ClosedUnitRicciSource.abs_centredCoord_le_pstarLinear [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) {A δ T : ℝ} {p : X.data.M}
    {y : Fin 2 → ℝ → X.data.M → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ≥0}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hδΛ : 2 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2 + 2) ≤ δ⁻¹)
    (hreg : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ splittingStart T δ 1) (htime : T + 100 ≤ X.time)
    (hsm : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart T δ 1) (T + 1) ×ˢ univ))
    (hheat : ∀ j, ∀ s ∈ Icc (splittingStart T δ 1) (T + 1), ∀ x,
      HasDerivWithinAt (fun s => y j s x)
        (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart T δ 1) (T + 1)) s)
    (hN : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart T δ 1) T p)
    (hY : IsStrongSplittingMap X.data.S.base.metric X.kernel T δ 1 p
      (splittingLinearAction B (poleShiftedCoordinates y T p)))
    (j : Fin 2) {w : X.data.M × ℝ}
    (hw : w ∈ kernelParabolicNeighborhood X.isKernel (p, T) Λ (1 / 8) (1 / 8)) :
    |splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1| ≤
      pstarLinConstant (Module.finrank ℝ E) A * (1 + Λ) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have : Nonempty X.data.M := ⟨p⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = 1 + (Λ : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = pstarLinKappa (Module.finrank ℝ E) * m ^ 2 := ⟨_, rfl⟩
  rw [← hm_def]
  rw [← hm_def, ← hτ_def] at hδΛ
  have hm1 : 1 ≤ m := by rw [hm_def]; linarith [Λ.coe_nonneg]
  have hm0 : 0 < m := by linarith
  have hmsq : 1 ≤ m ^ 2 := one_le_pow₀ hm1
  have hτm : m ^ 2 ≤ τ := by
    rw [hτ_def]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hτ4 : 4 ≤ τ := by
    have h := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ pstarLinKappa _) hmsq
    rw [hτ_def]; linarith
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hκne : pstarLinKappa (Module.finrank ℝ E) ≠ 0 := (lt_of_lt_of_le (by norm_num) hκ4).ne'
  -- the slab
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hab : splittingStart T δ 1 < T + 100 := by rw [hae]; linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (splittingStart T δ 1) (T + 100)
      X.kernel := X.isKernel_restrict hks hab htime hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (splittingStart T δ 1) (T + 100) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  -- the neighbourhood
  obtain ⟨hbase, hxb, hy1, hyb, hu1, hW⟩ := hw
  have e8 : ((1 / 8 : ℝ≥0) : ℝ) = 1 / 8 := by norm_num
  have hrT : T - ((1 / 8 : ℝ≥0) : ℝ) ≤ T := by rw [e8]; linarith
  have ht₁r : T - ((1 / 8 : ℝ≥0) : ℝ) ≤ w.2 := hy1
  have ht₁T : w.2 ≤ T + 1 / 8 := by
    have h : w.2 ≤ T + ((1 / 8 : ℝ≥0) : ℝ) := hu1
    rwa [e8] at h
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T - 1 / 8 - τ := ⟨_, rfl⟩
  have hsr : s < T - ((1 / 8 : ℝ≥0) : ℝ) := by rw [e8]; linarith
  have hrs : T - ((1 / 8 : ℝ≥0) : ℝ) - s = τ := by rw [e8]; linarith
  have has : splittingStart T δ 1 ≤ s := by rw [hae]; linarith
  have hsT : s < T := by linarith
  have hTb : T ≤ T + 100 := by linarith
  have ht₁b : w.2 ≤ T + 100 := by linarith
  have hst₁ : s < w.2 := by linarith
  have hsa : τ ≤ s - splittingStart T δ 1 := by rw [hae]; linarith
  -- scalar curvature at `s`
  have hR : ∀ z, pstarLinR (Module.finrank ℝ E) / τ ≤
      metricScalarAt (X.data.S.base.metric s) z := by
    intro z
    have hlt := scalar_lower_bound_from_earlier_slice X.data.S X.data.isSolution
      (by linarith : splittingStart T δ 1 < s)
      (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩) z
    have hτpos : 0 < τ := by linarith
    have hdiv : ((Module.finrank ℝ E : ℝ) / 2) / (s - splittingStart T δ 1) ≤
        ((Module.finrank ℝ E : ℝ) / 2) / τ :=
      div_le_div_of_nonneg_left (by positivity) hτpos hsa
    have e1 : -(Module.finrank ℝ E : ℝ) / (2 * (s - splittingStart T δ 1)) =
        -(((Module.finrank ℝ E : ℝ) / 2) / (s - splittingStart T δ 1)) := by
      rw [div_div, neg_div]
    have e2 : pstarLinR (Module.finrank ℝ E) / τ = -(((Module.finrank ℝ E : ℝ) / 2) / τ) := by
      unfold pstarLinR; ring
    have hsc : X.data.S.scalar s z = metricScalarAt (X.data.S.base.metric s) z := rfl
    rw [e1, hsc] at hlt
    rw [e2]
    linarith
  -- Nash entropy at `s`
  have hNs : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s T p := by
    have hanti := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg hTb
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩) hn p
    have h := hanti ⟨by linarith, by linarith⟩ ⟨by rw [hae]; linarith, le_rfl⟩
      (by linarith : T - s ≤ T - splittingStart T δ 1)
    have h' : pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart T δ 1) T p ≤
        pointedNashEntropy X.data.S.base.metric X.kernel s T p := by
      simp only [sub_sub_cancel] at h
      exact h
    linarith
  -- `Prop_inheriting_bounds`
  have hΛτ : (Λ : ℝ) ≤ ((1 : ℝ≥0) : ℝ) * Real.sqrt (T - ((1 / 8 : ℝ≥0) : ℝ) - s) := by
    rw [hrs, NNReal.coe_one, one_mul]
    have h1 : m ≤ Real.sqrt τ := by
      rw [← Real.sqrt_sq hm0.le]
      exact Real.sqrt_le_sqrt hτm
    linarith
  have hcomp := weighted_kernel_measure_comparison_bound (α₀ := 1 / 4) (α₁ := 0)
    (by norm_num) (by norm_num) (pstarLinR (Module.finrank ℝ E)) A 1 1
    (pstarLinL1 (Module.finrank ℝ E)) (pstarLin_small _) X.data.S X.data.isSolution hK hg
    hflow hcar has hsr hrT ht₁r hTb ht₁b p w.1
    (by rw [hrs]; exact hR)
    (by rw [hrs, NNReal.coe_one, one_mul, e8]; linarith)
    (by
      rw [hrs]
      change w.2 - (T - ((1 / 8 : ℝ≥0) : ℝ)) ≤ 1 / (4 * pstarLinKappa _) * τ
      rw [e8, hτ_def, show 1 / (4 * pstarLinKappa (Module.finrank ℝ E)) *
        (pstarLinKappa (Module.finrank ℝ E) * m ^ 2) = m ^ 2 / 4 by
          field_simp]
      linarith)
    (hW.le.trans hΛτ) (Or.inl hNs)
  -- probability measures
  have h1prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
    hK.isProbabilityMeasure_conjugate has hst₁.le ht₁b w.1
  have h0prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
    hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  -- continuity of the slices
  have hsmem : s ∈ Icc (splittingStart T δ 1) (T + 1) := ⟨has, by linarith⟩
  have hc (k : Fin 2) : Continuous (y k s) :=
    continuousOn_univ.mp ((hsm k).continuousOn.uncurry_left s hsmem)
  have hu : Continuous (splittingLinearAction B (poleShiftedCoordinates y T p) j s) := by
    change Continuous (fun z => ∑ k, B j k * (y k s z - y k T p))
    exact continuous_finsetSum _ fun k _ => continuous_const.mul ((hc k).sub continuous_const)
  have hf : Continuous (kernelPotential X.data.S.base.metric X.kernel s T p) :=
    (kernelPotential_contMDiff hK has hsT hTb p).continuous
  -- the reproduction formula
  have hrep : splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1 =
      ∫ z, splittingLinearAction B (poleShiftedCoordinates y T p) j s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
    have hsub : Icc s w.2 ⊆ Icc (splittingStart T δ 1) (T + 1) :=
      Icc_subset_Icc has (by linarith)
    have hi (k : Fin 2) : Integrable (y k s)
        (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
      (hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm (k : Fin 2) : (∫ z, y k s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) = y k w.2 w.1 := by
      have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hst₁ ht₁b
        (isHeatSolution_of_contMDiffOn X.data.S.base.metric s w.2 (y k)
          ((hsm k).mono (prod_mono hsub Subset.rfl))
          (fun t ht x => (hheat k t (hsub ht) x).mono hsub)) w.2 ⟨hst₁.le, le_rfl⟩ w.1
      rw [hK.kernelEvolution_eq_integral has hst₁.le ht₁b w.1 (y k s)] at hh
      exact hh.symm
    change (∑ k, B j k * (y k w.2 w.1 - y k T p)) =
      ∫ z, (∑ k, B j k * (y k s z - y k T p))
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s
    symm
    rw [integral_finsetSum Finset.univ
      (f := fun k z => B j k * (y k s z - y k T p))
      (fun k _ => ((hi k).sub (integrable_const (y k T p))).const_mul (B j k))]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_sub (hi k) (integrable_const (y k T p)), hm k]
    simp only [integral_const, probReal_univ, one_smul]
  -- the second moment at tolerance `2δ`
  have hs2 : splittingStart T (2 * δ) 1 = T - δ⁻¹ / 2 := by
    unfold splittingStart; rw [mul_inv]; ring
  have he2 : splittingEnd T (2 * δ) 1 = T - 2 * δ := by
    unfold splittingEnd; ring
  have hmom := (hY.mono hδ (by linarith : δ ≤ 2 * δ)).second_moment_bounds X.data.isSolution
    hK hg (by rw [hs2, hae]; linarith) hTb
    (fun t ht => hflow ⟨by rw [hae]; rw [hs2] at ht; linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hcar ⟨by rw [hae]; rw [hs2] at ht; linarith [ht.1],
      by rw [he2] at ht; linarith [ht.2]⟩)
    ⟨by linarith, by linarith⟩ one_pos
    (⟨by rw [hs2]; linarith, by rw [he2]; linarith⟩ :
      s ∈ Ioo (splittingStart T (2 * δ) 1) (splittingEnd T (2 * δ) 1)) j
  obtain ⟨-, hF⟩ := hmom
  have hF4 : (∫ z, splittingLinearAction B (poleShiftedCoordinates y T p) j s z ^ 2
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤ 4 * (T - s) := by
    have hq : 2 * δ * 1 ^ 2 / (s - splittingStart T (2 * δ) 1) ≤ 1 := by
      rw [div_le_one (by rw [hs2]; linarith), hs2]
      simp only [one_pow, mul_one]
      linarith
    refine hF.trans ?_
    linarith [mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 2 * (T - s))]
  -- `Prop_int_ealphaf`
  have hE : (∫ z, Real.exp (1 / 2 * kernelPotential X.data.S.base.metric X.kernel s T p z)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤
        Real.exp (Module.finrank ℝ E) := by
    refine (integral_exp_kernelPotential_le X.data.S X.data.isSolution
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩) hg hK has hsT hTb p
      (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR).trans ?_
    apply Real.exp_le_exp.mpr
    have hq : (T - s) / τ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have e : (T - s) * (pstarLinR (Module.finrank ℝ E) / τ) =
        -((Module.finrank ℝ E : ℝ) / 2) * ((T - s) / τ) := by unfold pstarLinR; ring
    rw [e]
    have hn0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hq hn0]
  -- the measure comparison without the trivial weight
  set u := splittingLinearAction B (poleShiftedCoordinates y T p) j s with hu_def
  set f := kernelPotential X.data.S.base.metric X.kernel s T p with hf_def
  set Cw := pstarLinCw (Module.finrank ℝ E) A with hCw_def
  have hCw : 0 < Cw := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hcomp' : conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s ≤
      ENNReal.ofReal Cw • (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s).withDensity
        (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z))) := by
    have h1 : (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s).withDensity
        (fun z => ENNReal.ofReal (Real.exp (0 *
          kernelPotential X.data.S.base.metric X.kernel s w.2 w.1 z))) =
        conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
      simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one
    rw [← h1]
    exact hcomp
  -- the pointwise Young inequality
  have hm0' : m ≠ 0 := hm0.ne'
  let G : X.data.M → ℝ := fun z => 1 / (2 * m) * u z ^ 2 + m / 2 * Real.exp (1 / 2 * f z)
  have hG0 : ∀ z, 0 ≤ G z := fun z => by positivity
  have hpt : ∀ z, ENNReal.ofReal (Real.exp (1 / 4 * f z)) * ENNReal.ofReal |u z| ≤
      ENNReal.ofReal (G z) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hsq : Real.exp (1 / 2 * f z) = Real.exp (1 / 4 * f z) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have key : G z - Real.exp (1 / 4 * f z) * |u z| =
        (|u z| - m * Real.exp (1 / 4 * f z)) ^ 2 / (2 * m) := by
      simp only [G]
      rw [hsq, ← sq_abs (u z)]
      field_simp
      ring
    have hnn : 0 ≤ (|u z| - m * Real.exp (1 / 4 * f z)) ^ 2 / (2 * m) := by positivity
    linarith
  have huint : Integrable u (conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have hGint : Integrable G (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∫⁻ z, ENNReal.ofReal |u z|
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s ≤
      ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (G z)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
    have hwm : Measurable fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z)) :=
      (Real.continuous_exp.comp (continuous_const.mul hf)).measurable.ennreal_ofReal
    have hum : Measurable fun z => ENNReal.ofReal |u z| :=
      hu.abs.measurable.ennreal_ofReal
    calc _ ≤ ∫⁻ z, ENNReal.ofReal |u z| ∂(ENNReal.ofReal Cw •
          (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s).withDensity
            (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z)))) :=
          lintegral_mono' hcomp' le_rfl
      _ = ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal |u z| ∂(conjugateKernelMeasure
          X.data.S.base.metric X.kernel T p s).withDensity
            (fun z => ENNReal.ofReal (Real.exp (1 / 4 * f z))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (Real.exp (1 / 4 * f z)) *
          ENNReal.ofReal |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hwm hum]
          rfl
      _ ≤ _ := by gcongr with z; exact hpt z
  have hA2 : (∫ z, |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s) ≤
      Cw * ∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
    rw [← ofReal_integral_eq_lintegral_ofReal huint.abs
        (Eventually.of_forall fun z => abs_nonneg (u z)),
      ← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hG0),
      ← ENNReal.ofReal_mul hCw.le] at hL
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCw.le (integral_nonneg hG0))).mp hL
  have hA3 : (∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) =
      1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s)
        + m / 2 * ∫ z, Real.exp (1 / 2 * f z)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := by
    have h2 : Integrable (fun z => u z ^ 2)
        (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
      (hu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun z => Real.exp (1 / 2 * f z))
        (conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) :=
      (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [G]
    rw [integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul]
  -- the final estimate
  have hTs : T - s = 1 / 8 + τ := by linarith
  have hB : 1 / (2 * m) * (4 * (T - s)) ≤ 2 * (1 / 8 + pstarLinKappa (Module.finrank ℝ E)) * m := by
    have e : 1 / (2 * m) * (4 * (T - s)) = 2 * (T - s) / m := by field_simp; ring
    rw [e, div_le_iff₀ hm0, hTs, hτ_def]
    have e2 : 2 * (1 / 8 + pstarLinKappa (Module.finrank ℝ E)) * m * m =
        2 * (1 / 8 + pstarLinKappa (Module.finrank ℝ E) * m ^ 2) + (m ^ 2 - 1) / 4 := by ring
    rw [e2]
    linarith only [hmsq]
  have hfin : 1 / (2 * m) * (∫ z, u z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric
      X.kernel T p s) + m / 2 * (∫ z, Real.exp (1 / 2 * f z)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s) ≤
      (4 * (1 / 8 + pstarLinKappa (Module.finrank ℝ E)) + Real.exp (Module.finrank ℝ E)) / 2 *
        m := by
    have h1 := mul_le_mul_of_nonneg_left hF4 (by positivity : (0 : ℝ) ≤ 1 / (2 * m))
    have h2 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ m / 2)
    have e3 : (4 * (1 / 8 + pstarLinKappa (Module.finrank ℝ E)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m = 2 * (1 / 8 + pstarLinKappa (Module.finrank ℝ E)) *
          m + m / 2 * Real.exp (Module.finrank ℝ E) := by ring
    rw [e3]
    linarith [h1, h2, hB]
  calc |splittingLinearAction B (poleShiftedCoordinates y T p) j w.2 w.1|
      ≤ ∫ z, |u z| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel w.2 w.1 s := by
        rw [hrep]; exact abs_integral_le_integral_abs
    _ ≤ Cw * ∫ z, G z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T p s := hA2
    _ ≤ Cw * ((4 * (1 / 8 + pstarLinKappa (Module.finrank ℝ E)) +
        Real.exp (Module.finrank ℝ E)) / 2 * m) := by
        rw [hA3]; exact mul_le_mul_of_nonneg_left hfin hCw.le
    _ = pstarLinConstant (Module.finrank ℝ E) A * m := by
        rw [hCw_def]; unfold pstarLinConstant; ring

/-! ## The statement -/

/-- **`CentredPolePStarLinearBoundStatement`** (`Lem_splitting_map_HE_control_beyond`, TeX
l.6454, with its linear radius dependence). The constant is `C(A) = pstarLinConstant 4 A`;
`Λ₀` only enters the threshold `δᵢ < (2 (κ (1 + Λ₀)² + 2))⁻¹`, which holds eventually. -/
theorem centredPolePStarLinearBound : CentredPolePStarLinearBoundStatement.{u} E := by
  intro hdim A X y T p B δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  refine ⟨pstarLinConstant (Module.finrank ℝ E) A, fun Λ₀ => ?_⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hc : 0 < 1 / (2 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ₀ : ℝ)) ^ 2 + 2)) := by
    have : 0 ≤ pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ₀ : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    exact div_pos one_pos (by linarith)
  filter_upwards [(tendsto_order.1 h2).2 _ hc] with i hi Λ hΛ j w hw
  have hinv := (inv_lt_inv₀ hc (h1 i)).2 hi
  rw [one_div, inv_inv] at hinv
  have hΛ' : (1 + (Λ : ℝ)) ^ 2 ≤ (1 + (Λ₀ : ℝ)) ^ 2 := by
    have : (Λ : ℝ) ≤ Λ₀ := NNReal.coe_le_coe.mpr hΛ
    have h0 : (0 : ℝ) ≤ 1 + Λ := by positivity
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hκΛ := mul_le_mul_of_nonneg_left hΛ' (by linarith : (0 : ℝ) ≤ pstarLinKappa _)
  exact (X i).abs_centredCoord_le_pstarLinear (h1 i) (h3 i) (by linarith) (h4 i) (h5 i) (h6 i)
    (h7 i) (h8 i) (h9 i) (h10 i) j hw

end RicciFlow.Bamler.Structure
