/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionChildren

/-! # Child (b) of `Cl_x_pp_no_expansion`: capture through row maximality

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
line 7290 ("`(x'ᵢ, t*)` converge to a point `x''∞ ∈ ℛ_{t*}`"). The target is
`WeakBckwdsDevNoExpansionCaptureStatement` (`WeakBckwdsDevNoExpansionChildren.lean`).

**Route.** `IsRowMaximal` captures row points with a curvature-radius floor and a potential
bound *at every index* of `L`. The source supplies such bounds at the far points only
eventually. The early indices are filled with any point of positive curvature radius at the
slice, which exists in every row whose slice is not singular everywhere.

**Refute note (a junk-row case).** `WeakBckwdsRowHyps` constrains only the window
`[Tᵢ - Dᵢ, Tᵢ]`, and `Dᵢ → ∞` leaves finitely many rows with `Dᵢ < 2`, whose slice `tᵢ` may lie
outside the time domain at an open end where `|Rm|` blows up everywhere (an expanding
hyperbolic row born at `tᵢ`). Then `curvatureRadius = 0` at every point of that slice, the
second clause of `IsRowMaximal` is vacuous for an `L` whose subsequence meets that row, and
row maximality alone captures nothing. We did not construct such rows in full (the
almost-selfsimilar, static and splitting predicates at a large tolerance were not checked),
so this case is split off as a child rather than claimed as a counterexample. The producer
`weakBckwdsDevPointedLimit'` shifts its subsequence past the early rows, so its `L` is never
in this case.

* `WeakBckwdsDevNoExpansionCaptureBoundsStatement`: eventual floor and potential bound at
  `(x'ᵢ, tᵢ)` along `L`'s indices (the analytic content).
* `WeakBckwdsDevNoExpansionCaptureSingularRowStatement`: the target when some row of `L`
  has a slice of zero curvature radius everywhere.
* `weakBckwdsDevNoExpansionCapture_of_children`: the target over the two.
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

/-! ## Finitely many indices -/

/-- Finitely many positive extended reals have a common positive real lower bound. -/
theorem weakBckwdsCapture_exists_pos_ofReal_le {f : ℕ → ℝ≥0∞} (hf : ∀ i, 0 < f i) :
    ∀ N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ i < N, ENNReal.ofReal ρ ≤ f i
  | 0 => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | N + 1 => by
    obtain ⟨ρ, hρ, h⟩ := weakBckwdsCapture_exists_pos_ofReal_le hf N
    obtain ⟨s, -, hs, hsf⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hf N)
    refine ⟨min ρ s, lt_min hρ (ENNReal.ofReal_pos.mp hs), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h i hi)
    · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hsf.le

/-- Finitely many reals have a common upper bound. -/
theorem weakBckwdsCapture_exists_upper_bound (g : ℕ → ℝ) :
    ∀ N : ℕ, ∃ G : ℝ, ∀ i < N, g i ≤ G
  | 0 => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | N + 1 => by
    obtain ⟨G, h⟩ := weakBckwdsCapture_exists_upper_bound g N
    refine ⟨max G (g N), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (h i hi).trans (le_max_left _ _)
    · exact le_max_right _ _

/-! ## The children -/

/-- **Child (b1): a curvature-radius floor and a potential bound at the far points**
(Bamler III, lines 7258–7290). For a row-maximal cone limit `L` there is `A₀` such that for
`A ≥ A₀`, `R` and far points `x'ᵢ` as in child (1) of the development, eventually along `L`'s
indices `r_Rm(x'ᵢ, tᵢ) ≥ ρ` and `fᵢ(x'ᵢ, tᵢ) ≤ G` (`fᵢ` the potential of `ν_{xᵢ,Tᵢ}`).

*Why true.* The floor: by the pseudolocality of child (a)
(`WeakBckwdsDevNoExpansionCurvStatement`), `|Rm| ≤ η` on `B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ]`;
for small `η` the distances `d_s`, `s ∈ [Tᵢ - 3, Tᵢ]`, are comparable on that ball, so
`B(x'ᵢ, tᵢ, 1) × [tᵢ - 1, tᵢ + 1] ⊆` that region and `r_Rm(x'ᵢ, tᵢ) ≥ 1`. The potential: the
source's `(x'ᵢ, tᵢ) → x''∞ ∈ ℛ_{t*}` along subsequences, with `f∞(x''∞) - W∞ = d(x''∞, o)²/4τ∞`
and `d(x''∞, o) ≤ R + C(n)` (the `W₁` distance of `ν_{xᵢ}`, `ν_{x'ᵢ}` is at most `d_{Tᵢ}(xᵢ, x'ᵢ)`,
and `ν_{x'ᵢ; tᵢ}` is `C`-concentrated at `x'ᵢ` under the curvature bound), so
`G = W∞ + (R + C)² / 4 + 1` works along all indices by the subsequence argument.

*Refute notes.* Static flat rows: `r_Rm = ∞`, `fᵢ(x') = Wᵢ + |x' - xᵢ|²/4τᵢ ≤ Wᵢ + R²/4`. Only
`∀ᶠ` is asked; `ρ` and `G` may depend on `A` and `R`, not on `i`. -/
def WeakBckwdsDevNoExpansionCaptureBoundsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (L.subsequence i)).data.S (x' (L.subsequence i))
        (t (L.subsequence i)) ∧
      kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
        (x' (L.subsequence i)) ≤ G

/-- **Child (bJ): capture when a row of `L` has a singular slice** (Bamler III, line 7290).
`WeakBckwdsDevNoExpansionCaptureStatement` for those `L` some row of whose subsequence has
curvature radius `0` at every point of its slice `tᵢ`.

*Why believed true (sketch, not checked in detail).* Capture concerns the far points only,
which by the source converge to points `x''∞` with `r(x''∞) ≥ A/2 - C`; in the cone image
(contained in `L.Limit`) the set
`{r ∈ [A/4, R + C], |y| ≤ C}` is compact, and the Gaussian mass one of `L` (the first clause of
`IsRowMaximal`, still in force) forces the charts of `L` to cover the row regions of
positive `ν`-mass about `x'ᵢ`.

*Refute note.* In this case the second clause of `IsRowMaximal` is vacuous, so the proof
cannot go through it; a limit punctured at an axis point satisfies the remaining clauses,
which is why only the far points (off the axis) are asked to be captured. The case is
excluded for every `L` built by `weakBckwdsDevPointedLimit'` (subsequence past the rows with
`Dᵢ < 5`, whose slices are regular). -/
def WeakBckwdsDevNoExpansionCaptureSingularRowStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  (∃ i, ∀ x : (X (L.subsequence i)).data.M,
    curvatureRadius (X (L.subsequence i)).data.S x (t (L.subsequence i)) = 0) →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ K : Set L.Limit, IsCompact K ∧
      ∀ᶠ i in atTop, ∃ z ∈ K, z ∈ L.domain i ∧ L.chart i z = x' (L.subsequence i)

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionCaptureStatement` over (b1) and (bJ).** If some row of `L` has
a slice of zero radius everywhere, (bJ). Otherwise pick at each early row a point of positive
radius; with the floor and bound of (b1) after index `N`, the second clause of `IsRowMaximal`
applies to the far points padded by these, and from `N` on they are the far points. -/
theorem weakBckwdsDevNoExpansionCapture_of_children
    (hb : WeakBckwdsDevNoExpansionCaptureBoundsStatement.{u} E)
    (hJ : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E) :
    WeakBckwdsDevNoExpansionCaptureStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  by_cases hpos : ∀ i, ∃ x : (X (L.subsequence i)).data.M,
      0 < curvatureRadius (X (L.subsequence i)).data.S x (t (L.subsequence i))
  · obtain ⟨A₀, hA₀⟩ := hb n hdim h2n Y X D ε y U ψ hrows t ht L hL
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
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    exact hJ n hdim h2n Y X D ε y U ψ hrows t ht L hL
      ⟨i₀, fun x => nonpos_iff_eq_zero.mp (hi₀ x)⟩

end RicciFlow.Bamler.Structure
