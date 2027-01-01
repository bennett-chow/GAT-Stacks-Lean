/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Compact shells of the almost-cone limit, closed over row children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source lines 5776–5826), with
`Aspt_working_ass` (line 4581) and `Prop_extending_splitting_maps_almost_radial`
(line 4198). For a shell `{q ∈ [a, b], |y| ≤ R}` of the limit with `a > 0`:

* a limit point `z` of the shell is read on late rows as `chart i z`, and the row
  source is re-pointed at `(chart i z, t i)` with the same kernel restricted to
  `[kernelStart, t i]` (`ClosedUnitRicciSource.repoint`, proved);
* the re-pointed row is almost static at small scales (`RowStaticPropagationStatement`),
  strongly `(k + 1)`-split at small scales by the almost radial function
  (`RowRadialSplittingStatement`), and has a uniform entropy floor
  (`RowEntropyFloorStatement`); the time windows are checked here;
* alternative (ii) of the working assumption at index `n + 1 - Δ = k + 1` (the
  source's "`(n+3-Δ)`-split" in the Claim is a typo for this alternative) gives
  a uniform row curvature-radius floor on the shell;
* row maximality and the injectivity of the charts put the shell inside one
  compact set (`RowShellCompactnessStatement`, proved);
* the gradient flows of `q` and of the coordinates give a point of the unit link
  (`RowUnitLinkStatement`).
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

/-! ## (i) Re-pointing a source at a row point -/

namespace ClosedUnitRicciSource

/-- The same flow and kernel, with pole `(x, s)` and the kernel slab restricted to
`[kernelStart, s]`. -/
def repoint (X : ClosedUnitRicciSource.{u} E) (x : X.data.M) (s : ℝ)
    (hs : X.kernelStart < s) (hsT : s ≤ X.time)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) : ClosedUnitRicciSource.{u} E where
  domain := X.domain
  data := { X.data with basepoint := x }
  compact := X.compact
  connected := X.connected
  interval := X.interval
  regular := X.regular
  kernel := X.kernel
  kernelStart := X.kernelStart
  time := s
  isKernel := X.isKernel.restrict
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg) le_rfl hs hsT

end ClosedUnitRicciSource

/-- The slices lie strictly inside the kernel slabs of split static rows. -/
theorem SplitStaticRows.kernelStart_lt_slice {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) :
    (X i).kernelStart < t i := by
  have hks := hrows.kernel_start i
  have hδ := hrows.tolerance_pos i
  have hle := hrows.tolerance_le i
  have hinv : (4 : ℝ) ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  simp only [splittingStart, one_pow, mul_one] at hks
  linarith [(hage i).2]

/-- The row source re-pointed at a point `x` of the slice `t n`. -/
def SplitStaticRows.rowPointSource {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ)
    (x : (X n).data.M) : ClosedUnitRicciSource.{u} E :=
  (X n).repoint x (t n) (hrows.kernelStart_lt_slice hage n)
    (by linarith [(hage n).1]) (hrows.regular n)

/-- The working-assumption time windows hold on late rows, at every point. -/
theorem SplitStaticRows.eventually_window {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∀ᶠ i in atTop, (X (φ i)).kernelStart ≤ splittingStart (t (φ i)) ε r ∧
      Icc (splittingStart (t (φ i)) ε r) (t (φ i)) ⊆ (X (φ i)).domain.carrier := by
  have hc : 0 ≤ ε⁻¹ * r ^ 2 := by positivity
  have hη : 0 < (2 + ε⁻¹ * r ^ 2)⁻¹ := by positivity
  have hev : ∀ᶠ n in atTop, δ n < (2 + ε⁻¹ * r ^ 2)⁻¹ :=
    hrows.tolerance_tendsto.eventually (gt_mem_nhds hη)
  filter_upwards [hφ.eventually hev] with i hi
  have hδ := hrows.tolerance_pos (φ i)
  have hinv : (2 + ε⁻¹ * r ^ 2) < (δ (φ i))⁻¹ := by
    have h := (inv_lt_inv₀ hη hδ).mpr hi
    rwa [inv_inv] at h
  have hks := hrows.kernel_start (φ i)
  have ha := hage (φ i)
  simp only [splittingStart, one_pow, mul_one] at hks ⊢
  refine ⟨by linarith [ha.2], fun s hs => ?_⟩
  exact (X (φ i)).domain.regular_subset
    (hrows.regular (φ i) ⟨by linarith [hs.1, ha.2], by linarith [hs.2, ha.1]⟩)

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The shell `{x | q x ∈ [a, b], |yᵢ x| ≤ R}`. -/
def shell (L : SplitStaticLimit k X y t) (a b R : ℝ) : Set L.Limit :=
  {x : L.Limit | L.radialPotential x ∈ Icc a b ∧ ∀ i, |L.coordinate i x| ≤ R}

end SplitStaticLimit

/-! ## The children -/

/-- **(ii) Propagation of almost staticity.** On late rows, the row source
re-pointed at the chart image of a shell point is scale-normalized almost static
at every small scale. (Bamler III: staticity at the pole at scale one with
tolerances `δ i → 0`, and the potential bound on the shell, which places the
row point in a fixed `P*`-neighbourhood of the pole.) -/
def RowStaticPropagationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimit k X y t) (a b R : ℝ), 0 < a →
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
def RowRadialSplittingStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimit k X y t) (a b R : ℝ), 0 < a →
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
def RowEntropyFloorStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimit k X y t) (a b R : ℝ), 0 < a →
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
def RowShellCompactnessStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ), (∀ i, t i ∈ (X i).domain.carrier) →
  ∀ L : SplitStaticLimit k X y t, L.IsRowMaximal → ∀ S : Set L.Limit, IsClosed S →
  (∃ C : ℝ, ∀ z ∈ S, L.potential z ≤ C) →
  (∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ S, ∀ᶠ i in atTop, ENNReal.ofReal ρ ≤
    curvatureRadius (X (L.subsequence i)).data.S (L.chart i z) (t (L.subsequence i))) →
  IsCompact S

/-- **The unit link.** A nonempty static split limit with `k ≤ 3`, the radial
identities and compact shells has a point with `q = 1` and `y = 0` (follow the
gradient flows of `q` and of the coordinates inside a compact shell). -/
def RowUnitLinkStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t), k ≤ 3 → L.HasRadialIdentities →
  Nonempty L.Limit → (∀ a b R : ℝ, 0 < a → IsCompact (L.shell a b R)) →
  ∃ x : L.Limit, L.radialPotential x = 1 ∧ ∀ a, L.coordinate a x = 0


/-! ## Limit-side lemmas -/

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- Each chart is injective on its domain. -/
theorem chart_injOn (L : SplitStaticLimit k X y t) (i : ℕ) :
    InjOn (L.chart i) (L.domain i) := by
  intro w hw z hz h
  let _ : MeasurableSpace L.Limit := borel L.Limit
  let _ : MeasurableSpace (X (L.subsequence i)).data.M := borel _
  have hinj := (L.chart_embedding i).injective
    (a₁ := ⟨w, hw⟩) (a₂ := ⟨z, hz⟩) h
  exact congrArg Subtype.val hinj

/-- Pointwise convergence of the row potentials at chart images. -/
theorem tendsto_rowPotential (L : SplitStaticLimit k X y t) (z : L.Limit) :
    Tendsto (fun i => kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (L.chart i z)) atTop (𝓝 (L.potential z)) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) z
  have hzt : chartAt (EuclideanSpace ℝ (Fin 4)) z z ∈
      (chartAt (EuclideanSpace ℝ (Fin 4)) z).target :=
    (chartAt (EuclideanSpace ℝ (Fin 4)) z).map_source (mem_chart_source _ z)
  have hsymm : (chartAt (EuclideanSpace ℝ (Fin 4)) z).symm
      (chartAt (EuclideanSpace ℝ (Fin 4)) z z) = z :=
    (chartAt (EuclideanSpace ℝ (Fin 4)) z).left_inv (mem_chart_source _ z)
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
theorem nonempty_of_isRowMaximal (L : SplitStaticLimit k X y t) (h : L.IsRowMaximal) :
    Nonempty L.Limit := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h1 := h.1
  rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
  exact zero_ne_one h1

/-- The almost radial potential is continuous. -/
theorem continuous_radialPotential (L : SplitStaticLimit k X y t) :
    Continuous L.radialPotential := by
  have hp := L.potential_smooth.continuous
  have hc := fun a => (L.coordinate_smooth a).continuous
  exact (continuous_const.mul (hp.sub continuous_const)).sub
    (continuous_finsetSum _ fun a _ => (hc a).pow 2)

/-- Shells are closed. -/
theorem isClosed_shell (L : SplitStaticLimit k X y t) (a b R : ℝ) :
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
theorem potential_le_of_mem_shell (L : SplitStaticLimit k X y t) {a b R : ℝ} {z : L.Limit}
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

end SplitStaticLimit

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
theorem rowShellCompactness {k : ℕ} : RowShellCompactnessStatement.{u} E k := by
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
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) L.Limit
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
theorem shell_isCompact_of_children {k Δ : ℕ}
    (hstatic : RowStaticPropagationStatement.{u} E k)
    (hsplit : RowRadialSplittingStatement.{u} E k)
    (hent : RowEntropyFloorStatement.{u} E k)
    (hcpt : RowShellCompactnessStatement.{u} E k)
    (hdim : Module.finrank ℝ E = 4) (hkΔ : k + Δ = 4)
    (hWA : WorkingAssumptionStatement.{u} E Δ) {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimit k X y t) (hmax : L.IsRowMaximal) {a b R : ℝ} (ha : 0 < a) :
    IsCompact (L.shell a b R) := by
  obtain ⟨Y, hY⟩ := hent hdim A X δ y hrows htime hself t hage L a b R ha
  obtain ⟨ε₀, hε₀, hW⟩ := hWA Y
  have hε : min ε₀ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨r₁, hr₁, hst⟩ := hstatic hdim A X δ y hrows htime hself t hage L a b R ha _ hε
  obtain ⟨r₂, hr₂, hsp⟩ := hsplit hdim A X δ y hrows htime hself t hage L a b R ha _ hε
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
theorem rowProperShells_of_children {k Δ : ℕ}
    (hstatic : RowStaticPropagationStatement.{u} E k)
    (hsplit : RowRadialSplittingStatement.{u} E k)
    (hent : RowEntropyFloorStatement.{u} E k)
    (hcpt : RowShellCompactnessStatement.{u} E k)
    (hlink : RowUnitLinkStatement.{u} E k) :
    RowProperShellsStatement.{u} E k Δ := by
  intro hdim hkΔ hk3 hWA A X δ y hrows htime hself t hage L hmax hrad
  have hshell : ∀ a b R : ℝ, 0 < a → IsCompact (L.shell a b R) := fun a b R ha =>
    shell_isCompact_of_children hstatic hsplit hent hcpt hdim hkΔ hWA hrows htime hself
      hage L hmax ha
  exact ⟨hlink X y t L hk3 hrad (L.nonempty_of_isRowMaximal hmax) hshell, hshell⟩

end RicciFlow.Bamler.Structure
