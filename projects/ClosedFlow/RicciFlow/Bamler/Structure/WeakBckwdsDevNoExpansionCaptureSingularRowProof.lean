/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCaptureProof

/-! # The singular-row child (bJ) of the capture step: a time-domain junk case

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, line 7290.
Truth check of `WeakBckwdsDevNoExpansionCaptureSingularRowStatement`
(`WeakBckwdsDevNoExpansionCaptureProof.lean`).

**Verdict.** The singular-row hypothesis holds only at a slice outside the source's time
domain. A closed source has positive curvature radius at every time of its domain
(`curvatureRadius_pos`), so a row whose slice has radius `0` everywhere has
`tᵢ ∉ (X i).domain.carrier` (`weakBckwdsCapture_slice_not_mem_of_singular`). This is the
junk convention of `curvatureRadius`: its time window is intersected with the carrier, so
at an open lower end `tᵢ` where `|Rm|` blows up near every point, no radius is admissible.
`WeakBckwdsRowHyps` does not exclude this for early rows. Its windows reach only
`[Tᵢ - Dᵢ, Tᵢ]` (`regular`, `kernel_start`) and `[Tᵢ - εᵢ⁻¹, Tᵢ]` (`selfsimilar`, `static`),
and `tᵢ ∈ [Tᵢ - 2, Tᵢ - 1]` lies in them only when `Dᵢ ≥ 2` or `εᵢ ≤ 1/2`.

From `Dᵢ ≥ 2` along `L`'s rows the slices lie in the domain
(`WeakBckwdsRowHyps.slice_mem_carrier`). Under the time-domain hypothesis the singular case
is empty (`weakBckwdsDevNoExpansionCaptureSingularRow'`), and capture follows from (b1)
alone (`weakBckwdsDevNoExpansionCapture'_of_bounds`). The frozen (bJ) without that
hypothesis asks for capture with the second clause of `IsRowMaximal` vacuous. That is the
analytic content of the source argument and is not closed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The singular case is a time-domain junk case -/

/-- **A slice of zero curvature radius everywhere lies outside the time domain.** At a time
of the carrier the curvature radius of a closed source is positive at the pole. -/
theorem weakBckwdsCapture_slice_not_mem_of_singular {X : ClosedUnitRicciSource.{u} E}
    {s : ℝ} (h : ∀ x : X.data.M, curvatureRadius X.data.S x s = 0) :
    s ∉ X.domain.carrier := fun hs =>
  (curvatureRadius_pos _ X.data.isSolution hs X.data.basepoint).ne' (h _)

/-- **Rows with window at least `2` have their slices in the time domain.** -/
theorem WeakBckwdsRowHyps.slice_mem_carrier {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {i : ℕ} (hD : 2 ≤ D i) :
    t i ∈ (X i).domain.carrier := by
  have h1 := (ht i).1
  have h2 := (ht i).2
  have h3 := h.kernel_start i
  exact (X i).domain.regular_subset (h.regular i ⟨by linarith, by linarith⟩)

/-! ## The add-only siblings with the time-domain hypothesis -/

/-- **(bJ) with the slices of `L`'s rows in their time domains** (Bamler III, line 7290).
`WeakBckwdsDevNoExpansionCaptureSingularRowStatement` plus
`∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier`. The singular case is then
empty (`weakBckwdsCapture_slice_not_mem_of_singular`). -/
def WeakBckwdsDevNoExpansionCaptureSingularRowStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  (∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier) →
  (∃ i, ∀ x : (X (L.subsequence i)).data.M,
    curvatureRadius (X (L.subsequence i)).data.S x (t (L.subsequence i)) = 0) →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ K : Set L.Limit, IsCompact K ∧
      ∀ᶠ i in atTop, ∃ z ∈ K, z ∈ L.domain i ∧ L.chart i z = x' (L.subsequence i)

/-- **(bJ′) holds: its singular case is empty.** -/
theorem weakBckwdsDevNoExpansionCaptureSingularRow' :
    WeakBckwdsDevNoExpansionCaptureSingularRowStatement'.{u} E := by
  intro n _ _ Y X D ε y U ψ _ t _ L _ hdom hsing
  obtain ⟨i, hi⟩ := hsing
  exact absurd (hdom i) (weakBckwdsCapture_slice_not_mem_of_singular hi)

/-- **Capture with the slices of `L`'s rows in their time domains** (Bamler III, line 7290).
`WeakBckwdsDevNoExpansionCaptureStatement` plus
`∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier`. The producer's subsequence
lies past the rows with `Dᵢ < 5`, so it supplies this by `WeakBckwdsRowHyps.slice_mem_carrier`. -/
def WeakBckwdsDevNoExpansionCaptureStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  (∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier) →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ K : Set L.Limit, IsCompact K ∧
      ∀ᶠ i in atTop, ∃ z ∈ K, z ∈ L.domain i ∧ L.chart i z = x' (L.subsequence i)

/-- **Capture′ over (b1) alone.** In the time domain every row has a point of positive
radius (its pole), so the padding of `weakBckwdsDevNoExpansionCapture_of_children` applies. -/
theorem weakBckwdsDevNoExpansionCapture'_of_bounds
    (hb : WeakBckwdsDevNoExpansionCaptureBoundsStatement.{u} E) :
    WeakBckwdsDevNoExpansionCaptureStatement'.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL hdom
  have hpos : ∀ i, ∃ x : (X (L.subsequence i)).data.M,
      0 < curvatureRadius (X (L.subsequence i)).data.S x (t (L.subsequence i)) := fun i =>
    ⟨_, curvatureRadius_pos _ (X (L.subsequence i)).data.isSolution (hdom i)
      (X (L.subsequence i)).data.basepoint⟩
  obtain ⟨A₀, hA₀⟩ := hb n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  obtain ⟨ρ, hρ, G, hev⟩ := hA₀ A hA R x' hx'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  choose xg hxg using hpos
  obtain ⟨ρ', hρ', hρ'le⟩ := weakBckwdsCapture_exists_pos_ofReal_le hxg N
  obtain ⟨G', hG'⟩ := weakBckwdsCapture_exists_upper_bound (fun i => kernelPotential
    (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
    (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
    (xg i)) N
  classical
  let x : ∀ i, (X (L.subsequence i)).data.M := fun i =>
    if N ≤ i then x' (L.subsequence i) else xg i
  have hxfl : ∀ i, ENNReal.ofReal (min ρ ρ') ≤
      curvatureRadius (X (L.subsequence i)).data.S (x i) (t (L.subsequence i)) := by
    intro i
    by_cases h : N ≤ i
    · simp only [x, h, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hN i h).1
    · simp only [x, h, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (hρ'le i (by omega))
  have hxpot : ∀ i, kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (x i) ≤ max G G' := by
    intro i
    by_cases h : N ≤ i
    · simp only [x, h, ↓reduceIte]
      exact (hN i h).2.trans (le_max_left _ _)
    · simp only [x, h, ↓reduceIte]
      exact (hG' i (by omega)).trans (le_max_right _ _)
  obtain ⟨K, hK, hKev⟩ := hL.2 (min ρ ρ') (lt_min hρ hρ') (max G G') x hxfl hxpot
  refine ⟨K, hK, ?_⟩
  filter_upwards [hKev, eventually_ge_atTop N] with i hi hNi
  simpa only [x, hNi, ↓reduceIte] using hi

end RicciFlow.Bamler.Structure
