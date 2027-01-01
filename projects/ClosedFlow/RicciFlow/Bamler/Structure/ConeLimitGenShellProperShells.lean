/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenAlmostCone
import RicciFlow.Bamler.Structure.ConeLimitProperShells

/-! # Compact shells of the dimension-`n` almost-cone limit, closed over row children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source lines 5776–5826), in dimension `n`. The
mirror of `ConeLimitProperShells` over `SplitStaticLimitGen`, with `𝓡 4 → 𝓡 n` and
`finrank E = 4 → finrank E = n`. The dimension-generic row facts (`repoint`,
`kernelStart_lt_slice`, `rowPointSource`, `eventually_window`) are reused from
`ConeLimitProperShells`.

Working assumption at `Δ` with `k + Δ = n`: alternative (ii) at index `n + 1 - Δ = k + 1`.
The unit-link child takes `k < n` (in place of `k ≤ 3`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The shell `{x | q x ∈ [a, b], |yᵢ x| ≤ R}`. -/
def shell (L : SplitStaticLimitGen n k X y t) (a b R : ℝ) : Set L.Limit :=
  {x : L.Limit | L.radialPotential x ∈ Icc a b ∧ ∀ i, |L.coordinate i x| ≤ R}

end SplitStaticLimitGen

/-! ## The children -/

/-- **(ii) Propagation of almost staticity.** On late rows, the row source
re-pointed at the chart image of a shell point is scale-normalized almost static
at every small scale. (Bamler III: staticity at the pole at scale one with
tolerances `δ i → 0`, and the potential bound on the shell, which places the
row point in a fixed `P*`-neighbourhood of the pole.) -/
def RowStaticPropagationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (a b R : ℝ), 0 < a →
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ z ∈ L.shell a b R,
    ∀ᶠ i in atTop,
      IsScaleNormalizedAlmostStatic
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).data.S
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).kernel
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).time ε r
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).data.basepoint

/-- **(iii) Splitting from the almost radial function**
(`Prop_extending_splitting_maps_almost_radial`). On late rows, the row source
re-pointed at the chart image of a shell point with `q ≥ a > 0` is strongly
`(k + 1)`-split at every small scale. -/
def RowRadialSplittingStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (a b R : ℝ), 0 < a →
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ z ∈ L.shell a b R,
    ∀ᶠ i in atTop,
      IsStronglySplit
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).data.S.base.metric
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).kernel
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).time ε r
        (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).data.basepoint
        ((k : ℤ) + 1)

/-- **Entropy floor.** The pointed Nash entropies of the re-pointed row sources at
scales `r ≤ 1` are bounded below on late rows, uniformly on a shell. (Monotonicity
of the Nash entropy in the scale, and its comparison with the pole entropy under
the potential bound.) -/
def RowEntropyFloorStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (a b R : ℝ), 0 < a →
  ∃ Y : ℝ, ∀ z ∈ L.shell a b R, ∀ᶠ i in atTop, ∀ r ∈ Ioc (0 : ℝ) 1,
    -Y ≤ pointedNashEntropy
      (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).data.S.base.metric
      (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).kernel
      ((hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).time - r ^ 2)
      (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).time
      (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).data.basepoint

/-- **(iv) Limit-side compactness.** A closed set of a row-maximal limit, with
potential bounded above and a uniform eventual row curvature-radius floor at the
chart images of its points, is compact. -/
def RowShellCompactnessStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ), (∀ i, t i ∈ (X i).domain.carrier) →
  ∀ L : SplitStaticLimitGen n k X y t, L.IsRowMaximal → ∀ S : Set L.Limit, IsClosed S →
  (∃ C : ℝ, ∀ z ∈ S, L.potential z ≤ C) →
  (∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ S, ∀ᶠ i in atTop, ENNReal.ofReal ρ ≤
    curvatureRadius (X (L.subsequence i)).data.S (L.chart i z) (t (L.subsequence i))) →
  IsCompact S

/-- **The unit link.** A nonempty static split limit with `k < n`, the radial
identities and compact shells has a point with `q = 1` and `y = 0` (follow the
gradient flows of `q` and of the coordinates inside a compact shell). -/
def RowUnitLinkStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimitGen n k X y t), k < n → L.HasRadialIdentities →
  Nonempty L.Limit → (∀ a b R : ℝ, 0 < a → IsCompact (L.shell a b R)) →
  ∃ x : L.Limit, L.radialPotential x = 1 ∧ ∀ a, L.coordinate a x = 0


/-! ## Limit-side lemmas -/

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- Each chart is injective on its domain. -/
theorem chart_injOn (L : SplitStaticLimitGen n k X y t) (i : ℕ) :
    InjOn (L.chart i) (L.domain i) := by
  intro w hw z hz h
  let _ : MeasurableSpace L.Limit := borel L.Limit
  let _ : MeasurableSpace (X (L.subsequence i)).data.M := borel _
  have hinj := (L.chart_embedding i).injective
    (a₁ := ⟨w, hw⟩) (a₂ := ⟨z, hz⟩) h
  exact congrArg Subtype.val hinj

/-- Pointwise convergence of the row potentials at chart images. -/
theorem tendsto_rowPotential (L : SplitStaticLimitGen n k X y t) (z : L.Limit) :
    Tendsto (fun i => kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (L.chart i z)) atTop (𝓝 (L.potential z)) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) z
  have hzt : chartAt (EuclideanSpace ℝ (Fin n)) z z ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) z).target :=
    (chartAt (EuclideanSpace ℝ (Fin n)) z).map_source (mem_chart_source _ z)
  have hsymm : (chartAt (EuclideanSpace ℝ (Fin n)) z).symm
      (chartAt (EuclideanSpace ℝ (Fin n)) z z) = z :=
    (chartAt (EuclideanSpace ℝ (Fin n)) z).left_inv (mem_chart_source _ z)
  have hconv := L.potential_converges _ hc _ isCompact_singleton
    (singleton_subset_iff.mpr hzt) 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have h := hN i hi 0 le_rfl _ rfl
  simp only [mapDerivNorm, norm_iteratedFDeriv_zero, hsymm, Real.norm_eq_abs] at h
  rw [Real.dist_eq]
  linarith

/-- A row-maximal limit is nonempty: its Gaussian measure has mass one. -/
theorem nonempty_of_isRowMaximal (L : SplitStaticLimitGen n k X y t) (h : L.IsRowMaximal) :
    Nonempty L.Limit := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h1 := h.1
  rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
  exact zero_ne_one h1

/-- The almost radial potential is continuous. -/
theorem continuous_radialPotential (L : SplitStaticLimitGen n k X y t) :
    Continuous L.radialPotential := by
  have hp := L.potential_smooth.continuous
  have hc := fun a => (L.coordinate_smooth a).continuous
  have hc := fun a => (L.coordinate_smooth a).continuous
  exact (continuous_const.mul (hp.sub continuous_const)).sub
    (continuous_finsetSum _ fun a _ => (hc a).pow 2)

/-- Shells are closed. -/
theorem isClosed_shell (L : SplitStaticLimitGen n k X y t) (a b R : ℝ) :
    IsClosed (L.shell a b R) := by
  have hc := fun i => (L.coordinate_smooth i).continuous
  have hset : L.shell a b R =
      L.radialPotential ⁻¹' Icc a b ∩ ⋂ i, {x | |L.coordinate i x| ≤ R} := by
    ext x
    simp [shell]
  rw [hset]
  exact (isClosed_Icc.preimage L.continuous_radialPotential).inter
    (isClosed_iInter fun i => isClosed_le (hc i).abs continuous_const)

/-- The limit potential is bounded above on a shell. -/
theorem potential_le_of_mem_shell (L : SplitStaticLimitGen n k X y t) {a b R : ℝ} {z : L.Limit}
    (hz : z ∈ L.shell a b R) :
    L.potential z ≤ L.entropy + (b + k * R ^ 2) / (4 * L.age) := by
  have hage := L.age_pos
  have hsum : ∑ i : Fin k, L.coordinate i z ^ 2 ≤ k * R ^ 2 := by
    have h : ∑ i : Fin k, L.coordinate i z ^ 2 ≤ ∑ _i : Fin k, R ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        sq_le_sq' (abs_le.mp (hz.2 i)).1 (abs_le.mp (hz.2 i)).2
    simpa using h
  have hq := hz.1.2
  simp only [radialPotential] at hq
  have h4 : 4 * L.age * (L.potential z - L.entropy) ≤ b + k * R ^ 2 := by linarith
  have h5 : L.potential z - L.entropy ≤ (b + k * R ^ 2) / (4 * L.age) :=
    (le_div_iff₀' (by positivity)).mpr h4
  linarith

end SplitStaticLimitGen

/-- Finitely many positive extended radii have a common positive real floor. -/
private theorem exists_pos_ofReal_le {f : ℕ → ℝ≥0∞} (hf : ∀ i, 0 < f i) :
    ∀ N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ i < N, ENNReal.ofReal ρ ≤ f i
  | 0 => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | N + 1 => by
    obtain ⟨ρ, hρ, h⟩ := exists_pos_ofReal_le hf N
    obtain ⟨s, -, hs, hsf⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hf N)
    refine ⟨min ρ s, lt_min hρ (ENNReal.ofReal_pos.mp hs), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h i hi)
    · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hsf.le

/-- Finitely many reals have a common upper bound. -/
private theorem exists_upper_bound (g : ℕ → ℝ) :
    ∀ N : ℕ, ∃ G : ℝ, ∀ i < N, g i ≤ G
  | 0 => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | N + 1 => by
    obtain ⟨G, h⟩ := exists_upper_bound g N
    refine ⟨max G (g N), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (h i hi).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- **(iv) proved.** Limit-side compactness from row maximality. -/
theorem rowShellCompactnessGen {n k : ℕ} : RowShellCompactnessStatementGen.{u} E n k := by
  intro X y t ht L hmax S hS hCex hρex
  obtain ⟨C, hC⟩ := hCex
  obtain ⟨ρ, hρ, hfl⟩ := hρex
  have hgood : ∀ z ∈ S, ∀ᶠ i in atTop, z ∈ L.domain i ∧
      ENNReal.ofReal ρ ≤ curvatureRadius (X (L.subsequence i)).data.S (L.chart i z)
        (t (L.subsequence i)) ∧
      kernelPotential (X (L.subsequence i)).data.S.base.metric
        (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
        (X (L.subsequence i)).data.basepoint (L.chart i z) ≤ C + 1 := by
    intro z hz
    have hdom : ∀ᶠ i in atTop, z ∈ L.domain i :=
      (L.exhausts {z} isCompact_singleton).mono fun i hi => hi rfl
    have hpot := (L.tendsto_rowPotential z).eventually
      (gt_mem_nhds (by linarith [hC z hz] : L.potential z < C + 1))
    filter_upwards [hdom, hfl z hz, hpot] with i h1 h2 h3
    exact ⟨h1, h2, h3.le⟩
  have _ : LocallyCompactSpace L.Limit :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) L.Limit
  by_contra hnot
  have hesc : ∀ m, ∃ z ∈ S, z ∉ CompactExhaustion.choice L.Limit m := by
    intro m
    by_contra h
    refine hnot (((CompactExhaustion.choice L.Limit).isCompact m).of_isClosed_subset hS
      fun w hw => ?_)
    by_contra hwK
    exact h ⟨w, hw, hwK⟩
  choose z hzS hzK using hesc
  choose N hN using fun m => eventually_atTop.mp (hgood (z m) (hzS m))
  have hmi : ∀ i, N 0 ≤ i → N (Nat.findGreatest (fun m => N m ≤ i) i) ≤ i :=
    fun i hi => Nat.findGreatest_spec (P := fun m => N m ≤ i) (Nat.zero_le i) hi
  have hpos : ∀ i, 0 < curvatureRadius (X (L.subsequence i)).data.S
      (X (L.subsequence i)).data.basepoint (t (L.subsequence i)) :=
    fun i => curvatureRadius_pos _ (X (L.subsequence i)).data.isSolution (ht _) _
  obtain ⟨ρ', hρ', hρ'le⟩ := exists_pos_ofReal_le hpos (N 0)
  obtain ⟨G', hG'⟩ := exists_upper_bound (fun i => kernelPotential
    (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
    (t (L.subsequence i)) (X (L.subsequence i)).time
    (X (L.subsequence i)).data.basepoint (X (L.subsequence i)).data.basepoint) (N 0)
  let x : ∀ i, (X (L.subsequence i)).data.M := fun i =>
    if N 0 ≤ i then L.chart i (z (Nat.findGreatest (fun m => N m ≤ i) i))
    else (X (L.subsequence i)).data.basepoint
  have hxfl : ∀ i, ENNReal.ofReal (min ρ ρ') ≤
      curvatureRadius (X (L.subsequence i)).data.S (x i) (t (L.subsequence i)) := by
    intro i
    by_cases h : N 0 ≤ i
    · simp only [x, h, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hN _ i (hmi i h)).2.1
    · simp only [x, h, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (hρ'le i (by omega))
  have hxpot : ∀ i, kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (x i) ≤ max (C + 1) G' := by
    intro i
    by_cases h : N 0 ≤ i
    · simp only [x, h, ↓reduceIte]
      exact (hN _ i (hmi i h)).2.2.trans (le_max_left _ _)
    · simp only [x, h, ↓reduceIte]
      exact (hG' i (by omega)).trans (le_max_right _ _)
  obtain ⟨K, hK, hKev⟩ := hmax.2 (min ρ ρ') (lt_min hρ hρ') (max (C + 1) G') x hxfl hxpot
  obtain ⟨m₀, hm₀⟩ := (CompactExhaustion.choice L.Limit).exists_superset_of_isCompact hK
  obtain ⟨i, ⟨w, hwK, hwD, hwx⟩, hi⟩ :=
    (hKev.and (eventually_ge_atTop (max (max (N 0) (N m₀)) m₀))).exists
  have hi0 : N 0 ≤ i := by omega
  have hxi : x i = L.chart i (z (Nat.findGreatest (fun m => N m ≤ i) i)) := by
    simp only [x, hi0, ↓reduceIte]
  have hg := hN _ i (hmi i hi0)
  have hw : w = z (Nat.findGreatest (fun m => N m ≤ i) i) :=
    L.chart_injOn i hwD hg.1 (hwx.trans hxi)
  have hm : m₀ ≤ Nat.findGreatest (fun m => N m ≤ i) i :=
    Nat.le_findGreatest (P := fun m => N m ≤ i) (by omega) (by omega)
  exact hzK _ ((CompactExhaustion.choice L.Limit).subset hm (hm₀ (hw ▸ hwK)))

/-! ## The closure -/

/-- Compact shells from the row children and the working assumption. -/
theorem shell_isCompact_of_childrenGen {n k Δ : ℕ}
    (hstatic : RowStaticPropagationStatementGen.{u} E n k)
    (hsplit : RowRadialSplittingStatementGen.{u} E n k)
    (hent : RowEntropyFloorStatementGen.{u} E n k)
    (hcpt : RowShellCompactnessStatementGen.{u} E n k)
    (hdim : Module.finrank ℝ E = n) (hkΔ : k + Δ = n) (hk : k < n)
    (hWA : WorkingAssumptionStatement.{u} E Δ) {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (hmax : L.IsRowMaximal) {a b R : ℝ} (ha : 0 < a) :
    IsCompact (L.shell a b R) := by
  obtain ⟨Y, hY⟩ := hent hdim hk A X δ y hrows htime hself t hage L a b R ha
  obtain ⟨ε₀, hε₀, hW⟩ := hWA Y
  have hε : min ε₀ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨r₁, hr₁, hst⟩ := hstatic hdim hk A X δ y hrows htime hself t hage L a b R ha _ hε
  obtain ⟨r₂, hr₂, hsp⟩ := hsplit hdim hk A X δ y hrows htime hself t hage L a b R ha _ hε
  have hr : 0 < min (min r₁ r₂) 1 := lt_min (lt_min hr₁ hr₂) one_pos
  have hidx : ((Module.finrank ℝ E : ℤ) + 1 - (Δ : ℤ)) = (k : ℤ) + 1 := by
    rw [hdim]
    omega
  have hcar : ∀ i, t i ∈ (X i).domain.carrier := fun i =>
    (X i).domain.regular_subset (hrows.regular i
      ⟨(hrows.kernelStart_lt_slice hage i).le, by linarith [(hage i).1]⟩)
  refine hcpt X y t hcar L hmax _ (L.isClosed_shell a b R)
    ⟨_, fun z hz => L.potential_le_of_mem_shell hz⟩
    ⟨min ε₀ (1 / 2) * min (min r₁ r₂) 1, mul_pos hε.1 hr, fun z hz => ?_⟩
  filter_upwards [hst _ ⟨hr, (min_le_left _ _).trans (min_le_left _ _)⟩ z hz,
    hsp _ ⟨hr, (min_le_left _ _).trans (min_le_right _ _)⟩ z hz, hY z hz,
    hrows.eventually_window hage L.strictMono.tendsto_atTop hε.1 (min (min r₁ r₂) 1)]
    with i h1 h2 h3 h4
  have h2' := h2
  rw [← hidx] at h2'
  exact hW _ ⟨hε.1, min_le_left _ _⟩ (hrows.rowPointSource hage (L.subsequence i)
    (L.chart i z)) _ hr h4.1 h4.2 (h3 _ ⟨hr, min_le_right _ _⟩) (Or.inr ⟨h1, h2'⟩)

/-- **`rowProperShells` closed over its children.** -/
theorem rowProperShells_of_childrenGen {n k Δ : ℕ}
    (hstatic : RowStaticPropagationStatementGen.{u} E n k)
    (hsplit : RowRadialSplittingStatementGen.{u} E n k)
    (hent : RowEntropyFloorStatementGen.{u} E n k)
    (hcpt : RowShellCompactnessStatementGen.{u} E n k)
    (hlink : RowUnitLinkStatementGen.{u} E n k) :
    RowProperShellsStatementGen.{u} E n k Δ := by
  intro hdim hkΔ hk hWA A X δ y hrows htime hself t hage L hmax hrad
  have hshell : ∀ a b R : ℝ, 0 < a → IsCompact (L.shell a b R) := fun a b R ha =>
    shell_isCompact_of_childrenGen hstatic hsplit hent hcpt hdim hkΔ hk hWA hrows htime hself
      hage L hmax ha
  exact ⟨hlink X y t L hk hrad (L.nonempty_of_isRowMaximal hmax) hshell, hshell⟩

end RicciFlow.Bamler.Structure
