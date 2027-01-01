/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoRows
import RicciFlow.Bamler.Structure.ConeLimitEngineConePrime
import RicciFlow.Bamler.Structure.WorkingAssumption
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic
import RicciFlow.Bamler.Entropy.Signs

/-! # `Lem_weak_bckwds_pseudo` over its cone-limit children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma `Lem_weak_bckwds_pseudo`
(lines 7165–7181, proof lines 7183–7300). The source proof passes to an `𝔽`-limit, splits
its regular part as `(M'∞ × ℝ^{n-2}) × ℝ₋` with `M'∞` a flat cone over a link `N` with
`vol N = 2π e^{W∞}` (`Thm_limit_from_almost_cone`, lines 7194–7199), and then shows
`vol N ≥ 2π` from hypothesis (v) (Claims `Cl_x_p_i_existence`, `Cl_x_pp_no_expansion`
and the isometric embedding argument, lines 7206–7300).

Children (named hypotheses of `lemWeakBckwdsPseudo_of_children`):

* `WorkingAssumptionStatement E 2` (Bamler III `Cor_eps_reg_codim_2`, Cor 16.2): needed
  by `Thm_limit_from_almost_cone` at `k = n - 2`, `Δ = 2`. The source notes at line 7152
  that the working assumption holds for `Δ = 1, 2` at this stage.
* `SplitConeLimitStatementGen' E n (n - 2) 1 2` (`Thm_limit_from_almost_cone` on the
  compact-link diagonal `k + Δ = n`, existing statement, `ConeLimitEngineConePrime`): the
  cone limit with a `1`-dimensional link.
* `WeakBckwdsConeEntropyNonnegStatement E` (this file): the source's own argument,
  lines 7206–7300: under hypothesis (v), every such cone limit has `W∞ ≥ 0`.

Proved here: the rows `weakBckwdsRow` re-poled at `(pᵢ, Tᵢ)` with kernel slab
`[Tᵢ - (Dᵢ - 1), Tᵢ]` are `SplitStaticRows` at `δᵢ = max εᵢ (Dᵢ - 1)⁻¹`; `W∞ ≤ 0` from
`pointedNashEntropy_nonpos`; the subsequence principle and the shift to rows with
`Dᵢ ≥ 5`, `εᵢ ≤ 1/4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child: the link of the cone limit is not shorter than `S¹`** (Bamler III,
`Lem_weak_bckwds_pseudo`, proof lines 7206–7300). Rows with pole at their own
`(time, basepoint)`, regular kernel slabs containing backward windows of length
`D i → ∞`, and the hypotheses (i)–(v) of `Lem_weak_bckwds_pseudo` at `εᵢ → 0`. Then
every cone limit at slices of age in `[1, 2]` with `n - 2` split coordinates and a
`1`-dimensional link has `W∞ ≥ 0`.

*Why true.* The source: `vol N = 2π e^{W∞}` (line 7199); Claims `Cl_x_p_i_existence` and
`Cl_x_pp_no_expansion` find points `x'ᵢ` at bounded time-`Tᵢ` distance whose slice points
converge into the regular part; forward pseudolocality (Perelman) and (v) make the charts
`ψ_{i,t*}` converge, as maps into the time-`Tᵢ` slices, to an isometric embedding of a
component of `M'∞ × ℝ^{n-2}` into `ℝⁿ`, so `N` contains a circle of length `2π`.
It is also a consequence of `LemWeakBckwdsPseudoStatement` itself (with `T = time`,
`p = basepoint`), since `L.entropy` is the limit of the row entropies along
`L.subsequence`. -/
def WeakBckwdsConeEntropyNonnegStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  Tendsto D atTop atTop → (∀ i, 0 < ε i) → Tendsto ε atTop (𝓝 0) →
  (∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ (X i).time - D i) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc ((X i).time - D i) (X i).time ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc ((X i).time - D i) (X i).time, ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc ((X i).time - D i) (X i).time) s) →
  (∀ i, -Y ≤ (X i).entropy) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint (y i)) →
  EuclideanChartsConverge X n (fun i => (X i).time) (fun i => (X i).data.basepoint) U ψ →
  SplitCoordinatesConverge X n (fun i => (X i).time) ψ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, 0 ≤ L.entropy

/-- **The subsequence form, on rows with `Dᵢ ≥ 5` and `εᵢ ≤ 1/4`**, over the children. -/
theorem weakBckwds_subseq_of_children (hWA : WorkingAssumptionStatement.{u} E 2)
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hLink : WeakBckwdsConeEntropyNonnegStatement.{u} E)
    (n : ℕ) (hdim : Module.finrank ℝ E = n) (h2 : 2 ≤ n)
    (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (T D ε : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (hD : Tendsto D atTop atTop) (hεpos : ∀ i, 0 < ε i) (hε : Tendsto ε atTop (𝓝 0))
    (hreg : ∀ i, Icc (T i - D i) (T i) ⊆ (X i).domain.regular)
    (hks : ∀ i, (X i).kernelStart ≤ T i - D i) (hTt : ∀ i, T i ≤ (X i).time)
    (hysm : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (T i - D i) (T i) ×ˢ univ))
    (hyheat : ∀ i j, ∀ s ∈ Icc (T i - D i) (T i), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (T i - D i) (T i)) s)
    (hent : ∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (T i - 1) (T i)
      (p i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (T i) (ε i) 1 (p i))
    (hst : ∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (T i) (ε i) 1 (p i))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (T i) (ε i) 1
      (p i) (y i))
    (hv : EuclideanChartsConverge X n T p U ψ) (hsc : SplitCoordinatesConverge X n T ψ y)
    (h5 : ∀ i, 5 ≤ D i) (hq : ∀ i, ε i ≤ 1 / 4) :
    ∃ φ : ℕ → ℕ, Tendsto (fun i => pointedNashEntropy (X (φ i)).data.S.base.metric
      (X (φ i)).kernel (T (φ i) - 1) (T (φ i)) (p (φ i))) atTop (𝓝 0) := by
  let X' : ℕ → ClosedUnitRicciSource.{u} E := fun i =>
    (X i).weakBckwdsRow (p i) (T i) (D i) (hks i) (by linarith [h5 i]) (hTt i) (hreg i)
  let δ : ℕ → ℝ := fun i => max (ε i) (D i - 1)⁻¹
  have hD1 : ∀ i, 0 < D i - 1 := fun i => by linarith [h5 i]
  have hδpos : ∀ i, 0 < δ i := fun i => lt_max_of_lt_left (hεpos i)
  have hδε : ∀ i, ε i ≤ δ i := fun i => le_max_left _ _
  have hδD : ∀ i, (δ i)⁻¹ ≤ D i - 1 := fun i =>
    (inv_le_comm₀ (hD1 i) (hδpos i)).1 (le_max_right _ _)
  have hδq : ∀ i, δ i ≤ 1 / 4 := by
    intro i
    have h4 : (D i - 1)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [h5 i])
    exact max_le (hq i) (by linarith)
  have hδ1 : ∀ i, δ i < 1 := fun i => by linarith [hδq i]
  have hD' : Tendsto (fun i => D i - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hD
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := hε.max (tendsto_inv_atTop_zero.comp hD')
    rw [max_self] at h
    exact h
  have hsub : ∀ i, Icc (T i - (D i - 1)) (T i) ⊆ Icc (T i - D i) (T i) := fun i =>
    Icc_subset_Icc (by linarith) le_rfl
  have hrows : SplitStaticRows (n - 2) Y X' δ y :=
    { tolerance_pos := hδpos
      tolerance_tendsto := hδlim
      tolerance_le := hδq
      kernel_start := fun i => by
        change T i - (D i - 1) ≤ splittingStart (T i) (δ i) 1
        simp only [splittingStart, one_pow, mul_one]
        linarith [hδD i]
      regular := fun i => (hsub i).trans (hreg i)
      entropy := hent
      split := fun i => (hsplit i).restrict_radius (hεpos i) one_pos le_rfl
        (by simpa only [one_pow, mul_one] using hδε i)
      static := fun i => ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1 (hst i)).mono
        (hδε i) (hδ1 i) }
  have hss' : ∀ i, IsAlmostSelfsimilar (X' i).data.S (X' i).kernel (X' i).time (δ i) 1
      (X' i).data.basepoint := fun i => (hss i).mono (hδε i) (hδ1 i)
  let t : ℕ → ℝ := fun i => T i - 3 / 2
  have hage : ∀ i, (X' i).time - t i ∈ Icc (1 : ℝ) 2 := by
    intro i
    change T i - (T i - 3 / 2) ∈ Icc (1 : ℝ) 2
    constructor <;> linarith
  obtain ⟨L⟩ := hCone n (by omega) hdim (by omega) hWA Y X' δ y hrows hss' t hage
  have h0 : 0 ≤ L.entropy :=
    hLink n hdim h2 Y X' (fun i => D i - 1) δ y U ψ hD' hδpos hδlim hrows.regular
      (fun i => le_rfl)
      (fun i j => (hysm i j).mono (prod_mono (hsub i) subset_rfl))
      (fun i j s hs x => (hyheat i j s (hsub i hs) x).mono (hsub i))
      hent hss'
      (fun i => (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).2 (hrows.static i))
      hrows.split hv hsc t hage L
  have hnp : ∀ i, (X' i).entropy ≤ 0 := by
    intro i
    have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    have hJ : Icc (T i - (D i - 1)) (T i) ⊆ (X i).domain.regular := (hsub i).trans (hreg i)
    have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    exact pointedNashEntropy_nonpos (X i).data.S (X i).data.isSolution (X' i).isKernel hg
      le_rfl (Ioo_subset_Icc_self.trans hJ) (hJ.trans (X i).domain.regular_subset)
      (τ := 1)
      ⟨one_pos, by change (1 : ℝ) ≤ T i - (T i - (D i - 1)); linarith [h5 i]⟩ (p i)
  have hle : L.entropy ≤ 0 := le_of_tendsto' L.entropy_converges fun i => hnp _
  have hW : L.entropy = 0 := le_antisymm hle h0
  refine ⟨L.subsequence, ?_⟩
  have h := L.entropy_converges
  rw [hW] at h
  exact h

/-- **Bamler III, `Lem_weak_bckwds_pseudo`, over its children**: the working assumption at
`Δ = 2` (Cor 16.2), the cone-limit engine `Thm_limit_from_almost_cone` with `k = n - 2`
and a `1`-dimensional link, and the link child `WeakBckwdsConeEntropyNonnegStatement`. -/
theorem lemWeakBckwdsPseudo_of_children (hWA : WorkingAssumptionStatement.{u} E 2)
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hLink : WeakBckwdsConeEntropyNonnegStatement.{u} E) :
    LemWeakBckwdsPseudoStatement.{u} E := by
  intro n hdim h2 Y X T D ε p y U ψ hD hεpos hε hreg hks hTt hysm hyheat hent hss hst hsplit
    hv hsc
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hev : ∀ᶠ i in atTop, 5 ≤ D (ns i) ∧ ε (ns i) ≤ 1 / 4 :=
    hns.eventually ((hD.eventually_ge_atTop 5).and
      (hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let σ : ℕ → ℕ := fun i => ns (i + N)
  have hσ : Tendsto σ atTop atTop := hns.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ, hφ⟩ := weakBckwds_subseq_of_children hWA hCone hLink n hdim h2 Y
    (fun i => X (σ i)) (fun i => T (σ i)) (fun i => D (σ i)) (fun i => ε (σ i))
    (fun i => p (σ i)) (fun i => y (σ i)) (fun i => U (σ i)) (fun i => ψ (σ i))
    (hD.comp hσ) (fun i => hεpos _) (hε.comp hσ) (fun i => hreg _) (fun i => hks _)
    (fun i => hTt _) (fun i j => hysm _ j) (fun i j => hyheat _ j) (fun i => hent _)
    (fun i => hss _) (fun i => hst _) (fun i => hsplit _) (hv.comp hσ) (hsc.comp hσ)
    (fun i => (hN (i + N) (by omega)).1) (fun i => (hN (i + N) (by omega)).2)
  exact ⟨fun i => φ i + N, hφ⟩

end RicciFlow.Bamler.Structure
