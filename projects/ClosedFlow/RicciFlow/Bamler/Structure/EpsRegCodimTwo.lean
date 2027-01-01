/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity

/-! # Codimension-two ε-regularity (Prop 16.1) and the working assumption at `Δ = 2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, §16: Proposition
`Prop_eps_reg_codim_2` (line 5862), its proof (lines 5876–5976), and the
Corollary after it (line 5873).

The statements live in the canonical frame of `CanonicalSplittingRegularity`
(the actual Ricci flow on the whole domain, the full kernel on the domain, and the
source requirement `[t₀ - ε⁻¹ r², t₀] ⊂ I` of `Def_strong_splitting_map`,
line 2049). That requirement is essential: without it the metric family before
the domain carries no Ricci flow law, and the conclusion fails.

* `CanonicalCodimTwoRegularity n`: Prop 16.1 at every scale.
* `canonicalSplittingRegularity_two_of_codimTwo`: Cor 16.2. Alternative (i)
  (`n + 1` strong coordinates) is excluded by the weak-splitting dimension bound,
  as in `canonicalSplittingRegularity_one`; alternative (ii) is Prop 16.1 with
  staticity discarded.
* `canonicalCodimTwoRegularity_of_children`: Prop 16.1 over three named children,
  one per step of the source proof: scale normalization, almost staticity
  (`Cl_eps_static`), and the cone/half-space contradiction. The counterexample
  sequence and the negative entropy gap (Bamler I, Theorem 10.2) are proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## Statements -/

/-- **Prop 16.1** (`Prop_eps_reg_codim_2`, line 5862), canonical frame, every
scale: for each entropy bound one tolerance `ε ∈ (0, 1)` is chosen before the
geometric data; a strongly `(n - 1, ε, r)`-split point with `𝒩(r²) ≥ -Y` and the
splitting window in the flow domain has `r_Rm ≥ ε r`. No staticity is assumed. -/
def CanonicalCodimTwoRegularity (n : ℕ) : Prop :=
  ∀ Y : ℝ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        IsStronglySplit S.base.metric K T ε r p ((n : ℤ) - 1) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-- Prop 16.1 at unit scale `r = 1` for one entropy bound `Y`. -/
def CanonicalCodimTwoUnitRegularity (n : ℕ) (Y : ℝ) : Prop :=
  ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T : ℝ),
        Icc (splittingStart T ε 1) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p →
        IsStronglySplit S.base.metric K T ε 1 p ((n : ℤ) - 1) →
        ENNReal.ofReal ε ≤ curvatureRadius S p T

/-- One bad row of the unit statement: an actual Ricci flow on a closed manifold
with its full kernel, a pole, a tolerance `ε ∈ (0, 1)`, the splitting window in
the domain, the entropy bound, `n - 1` strong coordinates, and `r_Rm < ε`. -/
structure CodimTwoBadRow (n : ℕ) (Y : ℝ) where
  /-- The closed manifold. -/
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [smooth : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [t2 : T2Space M]
  [compact : CompactSpace M]
  /-- The time domain. -/
  D : RealTimeInterval
  /-- The solution. -/
  S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D
  interval : OrdConnected D.carrier
  regular : interior D.carrier ⊆ D.regular
  flow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier
  /-- The full kernel on the domain. -/
  K : KernelFunction M
  kernel : IsEvolvingHeatKernelOn S.base.metric D.carrier K
  /-- The pole. -/
  p : M
  /-- The pole time. -/
  T : ℝ
  /-- The tolerance. -/
  tolerance : ℝ
  tolerance_mem : tolerance ∈ Ioo (0 : ℝ) 1
  window : Icc (splittingStart T tolerance 1) T ⊆ D.carrier
  entropy : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p
  split : IsStronglySplit S.base.metric K T tolerance 1 p ((n : ℤ) - 1)
  bad : curvatureRadius S p T < ENNReal.ofReal tolerance

attribute [instance] CodimTwoBadRow.topology CodimTwoBadRow.charted CodimTwoBadRow.smooth
  CodimTwoBadRow.t2 CodimTwoBadRow.compact

/-! ## Children -/

/-- **Child (scale normalization).** Proof of `Prop_eps_reg_codim_2`, first line
("Without loss of generality, we may assume that `t₀ = 0` and `r = 1`"): the unit
form at every budget gives the every-scale form. Parabolic rescaling by `r⁻²`
about the pole preserves the Ricci flow, the kernel, the splitting window, the
Nash entropy and strong splitting, and multiplies `r_Rm` by `r⁻¹`. -/
def CodimTwoScaleNormalizationStatement (n : ℕ) : Prop :=
  (∀ Y : ℝ, CanonicalCodimTwoUnitRegularity.{u} n Y) → CanonicalCodimTwoRegularity.{u} n

/-- **Child (almost staticity, `Cl_eps_static`, line 5900).** Along bad rows with
tolerances tending to zero, the poles are `(δᵢ, 1)`-static for some `δᵢ → 0`.
Source route: the `𝔽`-limit (`eq_F_convergence_codim_2`), whose regular part is
flat by `Thm_limit_from_strong_splitting` with `n - 1` coordinates;
`Prop_improved_L2` bounds `∫|Ric|²`, so `∫ R dν_{t*} → 0` at a good time `t*`;
the lower scalar bound on the long window and `d/dt ∫ R dν = -2 ∫ |Ric|² dν`
give the Ricci energy and the scalar means. The bad radius is not used. -/
def CodimTwoAlmostStaticStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p

/-- **Child (cone and half-space contradiction, lines 5915–5976).** Bad rows
with tolerances tending to zero, almost static at `δᵢ → 0`, and a uniform negative
entropy gap are contradictory. Source route: selfsimilar rescaling
(`Prop_NN_almost_constant_selfsimilar`); `Thm_limit_from_almost_cone` with
`k = n - 1`, `Δ = 1` (the working assumption at `Δ = 1` is
`canonicalSplittingRegularity_one`), so the regular part is `M'∞ × ℝ^{n-1}`
with `{q∞ > 0}` a cone over a `0`-dimensional link; `eq_vol_link` gives
`#N = 2 e^{W∞} < 2`, so the regular part is the half-space `ℝ^{n-1} × ℝ₊`; the
degree argument for `(y, q)` and the `L^{4n}`/`L²` gradient bounds then give
`0 < c ≤ |φ'ᵢ(V''ᵢ)| → 0`. -/
def CodimTwoStaticConeContradictionStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop,
      pointedNashEntropy (X i).S.base.metric (X i).K ((X i).T - 1) (X i).T (X i).p < -κ) →
    False

/-! ## Proved steps -/

/-- Failure of the unit statement gives bad rows at the tolerances `1/(i+2)`. -/
theorem exists_codimTwoBadRow_sequence {n : ℕ} {Y : ℝ}
    (hfail : ¬ CanonicalCodimTwoUnitRegularity.{u} n Y) :
    ∃ X : ℕ → CodimTwoBadRow.{u} n Y,
      Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) := by
  have hrow (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ∃ X : CodimTwoBadRow.{u} n Y, X.tolerance = ε := by
    by_contra hnone
    apply hfail
    refine ⟨ε, hε, ?_⟩
    intro M _ _ _ _ _ D S hi hreg hflow K hK p T hwindow hN hsplit
    by_contra hbad
    exact hnone ⟨⟨M, D, S, hi, hreg, hflow, K, hK, p, T, ε, hε, hwindow, hN, hsplit,
      lt_of_not_ge hbad⟩, rfl⟩
  have hmem (i : ℕ) : (1 / ((i : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  choose X hX using fun i => hrow _ (hmem i)
  refine ⟨X, ?_⟩
  simp only [hX]
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

/-- Bamler I, Theorem 10.2 (`HKThmEpsRegularity`), on bad rows with tolerances
tending to zero: the unit entropies have a uniform negative gap
(`W∞ < 0` in the source, line 5884). -/
theorem CodimTwoBadRow.exists_negative_entropy_gap {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRow.{u} n Y) (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop,
      pointedNashEntropy (X i).S.base.metric (X i).K ((X i).T - 1) (X i).T (X i).p < -κ := by
  obtain ⟨e, he, -, hreg⟩ := exists_canonical_entropy_regularity_scale_all_dimensions.{u} n
  refine ⟨e, he, ?_⟩
  filter_upwards [hlim.eventually_lt_const he] with i hi
  by_contra hn
  set Z := X i
  have hε := Z.tolerance_mem
  have hat : splittingStart Z.T Z.tolerance 1 < Z.T :=
    (splitting_time_order hε.1 hε.2 one_pos).1.trans (splitting_time_order hε.1 hε.2 one_pos).2
  have hKslab := Z.kernel _ _ hat Z.window
  let : PreconnectedSpace Z.M := hKslab.preconnectedSpace hat
  let : ConnectedSpace Z.M := ⟨⟨Z.p⟩⟩
  have hstart : splittingStart Z.T Z.tolerance 1 ≤ Z.T - 1 := by
    have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hwin : Icc (Z.T - 1 ^ 2) Z.T ⊆ Z.D.carrier := by
    rw [one_pow]
    exact (Icc_subset_Icc hstart le_rfl).trans Z.window
  have hN : -e ≤ pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p := by
    rw [one_pow]
    exact le_of_not_gt hn
  have hb := hreg Z.M Z.D Z.S Z.interval Z.regular Z.flow Z.K Z.kernel Z.p Z.T 1 one_pos
    hwin hN
  rw [mul_one] at hb
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hi.le).trans hb)) Z.bad

/-! ## Assembly -/

/-- **Prop 16.1 at unit scale over its children.** -/
theorem canonicalCodimTwoUnitRegularity_of_children {n : ℕ}
    (hStatic : CodimTwoAlmostStaticStatement.{u} n)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} n) (Y : ℝ) :
    CanonicalCodimTwoUnitRegularity.{u} n Y := by
  by_contra hfail
  obtain ⟨X, hlim⟩ := exists_codimTwoBadRow_sequence hfail
  obtain ⟨δ, hδ, hst⟩ := hStatic Y X hlim
  exact hCone Y X δ hlim hδ hst (CodimTwoBadRow.exists_negative_entropy_gap X hlim)

/-- **Prop 16.1 (`Prop_eps_reg_codim_2`) over its children.** -/
theorem canonicalCodimTwoRegularity_of_children {n : ℕ}
    (hScale : CodimTwoScaleNormalizationStatement.{u} n)
    (hStatic : CodimTwoAlmostStaticStatement.{u} n)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} n) :
    CanonicalCodimTwoRegularity.{u} n :=
  hScale (canonicalCodimTwoUnitRegularity_of_children hStatic hCone)

/-- **Cor 16.2** (line 5873): Prop 16.1 gives the working assumption at `Δ = 2`.
Alternative (i) asks for `n + 1` strong coordinates and is excluded by the
weak-splitting dimension bound; in alternative (ii) staticity is discarded. -/
theorem canonicalSplittingRegularity_two_of_codimTwo {n : ℕ}
    (h : CanonicalCodimTwoRegularity.{u} n) : CanonicalSplittingRegularity.{u} n 2 := by
  intro Y
  obtain ⟨σ, hσ, hh⟩ := h Y
  let ε := min σ (weakSplittingDimensionThreshold n)
  have he : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hσ.1 (weakSplittingDimensionThreshold_spec n).1,
      (min_le_right _ _).trans_lt (weakSplittingDimensionThreshold_spec n).2⟩
  have heσ : ε ≤ σ := min_le_left _ _
  refine ⟨ε, he, ?_⟩
  intro M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwindow hN halt
  have hat : splittingStart T ε r < T :=
    (splitting_time_order he.1 he.2 hr).1.trans (splitting_time_order he.1 he.2 hr).2
  rcases halt with hstrong | ⟨-, hstrong⟩
  · exfalso
    have hKslab := hK (splittingStart T ε r) T hat hwindow
    have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T ε r) T :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
    have hbound := (hstrong.isWeaklySplit he.1 he.2 hr).dimension_le_of_small_epsilon
      hKslab hg le_rfl le_rfl he.1 hr
      (by simpa only [finrank_euclideanSpace_fin] using
        (min_le_right σ (weakSplittingDimensionThreshold n)))
    simp only [finrank_euclideanSpace_fin] at hbound
    omega
  · have hstart : splittingStart T ε r ≤ splittingStart T σ r := by
      simp only [splittingStart]
      have := (inv_le_inv₀ hσ.1 he.1).mpr heσ
      nlinarith [sq_nonneg r]
    have hsplit : IsStronglySplit S.base.metric K T σ r p ((n : ℤ) - 1) :=
      (hstrong.mono_dimension (by omega)).mono he.1 heσ
    have hb := hh M D S hi hreg hflow K hK p T r hr
      ((Icc_subset_Icc hstart le_rfl).trans hwindow) hN hsplit
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right heσ hr.le)).trans hb

/-- **Cor 16.2 over the children of Prop 16.1.** -/
theorem canonicalSplittingRegularity_two_of_children {n : ℕ}
    (hScale : CodimTwoScaleNormalizationStatement.{u} n)
    (hStatic : CodimTwoAlmostStaticStatement.{u} n)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} n) :
    CanonicalSplittingRegularity.{u} n 2 :=
  canonicalSplittingRegularity_two_of_codimTwo
    (canonicalCodimTwoRegularity_of_children hScale hStatic hCone)

end RicciFlow.Bamler.Structure
