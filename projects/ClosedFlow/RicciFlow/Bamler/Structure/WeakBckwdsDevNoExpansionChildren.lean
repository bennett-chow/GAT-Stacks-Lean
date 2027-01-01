/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChildren

/-! # Claim `Cl_x_pp_no_expansion`: frozen top-down split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7290. The parent is `WeakBckwdsDevNoExpansionStatement`
(`WeakBckwdsDevChildren.lean`, child (2) of the flat development).

**Refute verdict.** Not refuted. The quantifier order (`L` and its row-maximality, then
`A₀`, then `A ≥ A₀`, `R` and `x'`) is weaker than the source's (`A₀` universal), and the
conclusion is only along a subsequence of `L`'s indices. Two points need more than the
source's text:

* `WeakBckwdsDevCurvSmall` asks for `|Rm| ≤ η` on `B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ]`
  (Bamler's `P(x, t; 10)` with `s ≤ t`). Pseudolocality from the slice `tᵢ ≥ Tᵢ - 2` only
  controls `[tᵢ, Tᵢ]`; the earlier times need a flat ball at an earlier slice of the static
  limit (the flow of `∂_t` is an isometry), which `L`, being a limit at the slices `tᵢ` with a
  time window `[-η, η]`, does not supply. Child (a) carries this.
* Sector membership of `x''∞` needs the cone image to be dense in `L.Limit`. The fields of
  `SplitConeLimitGen` give it Gaussian mass `vol(N) e^{-W}/(2π)`, not `1`; density
  (equivalently the source's `vol(N) = 2π e^{W∞}`) is child (c).

**The children.**

* (a) `WeakBckwdsDevNoExpansionCurvStatement`: `|Rm| → 0` on `P(x'ᵢ, Tᵢ; 10)` along `L`.
* (b) `WeakBckwdsDevNoExpansionCaptureStatement`: the `x'ᵢ` are eventually chart images of
  one compact set of `L.Limit`.
* (c) `WeakBckwdsDevNoExpansionConeDenseStatement`: the cone image is dense.
* (d) `WeakBckwdsDevNoExpansionFarLimitStatement`: every limit point `x₀` of chart
  preimages of the `x'ᵢ` satisfies `Σₐ yₐ(x₀)² < 4τ∞ (f∞(x₀) - W∞)`, i.e. "radius > 0".
* (e) proved here: `SplitConeLimitGen.exists_cone_eq_of_mem_closure`, a point of the closure
  of the cone image with `Σₐ yₐ² < 4τ (f - W)` is in the cone image off the vertex.

`weakBckwdsDevNoExpansion_of_children` closes the parent over (a)–(d).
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

/-! ## The children -/

/-- **Child (a): no curvature on `P(x'ᵢ, Tᵢ; 10)`** (Bamler III, lines 7258–7290). For a
row-maximal cone limit `L` there is `A₀` such that, for `A ≥ A₀` and points `x'ᵢ` as in
child (1) of the development, `|Rm| ≤ η` eventually on `P(x'ᵢ, Tᵢ; 10) ∩ {s ≤ Tᵢ}` along
`L`'s indices, for every `η > 0`.

*Why true.* The source: `ν_{x'ᵢ, Tᵢ}` subconverges to a conjugate heat flow `μ` with
`Var(μ_{t*}) ≤ 2Hₙ` and `d_{W₁}(ν_{x∞; t*}, μ_{t*}) ≥ A`; with `∫ y∞² dμ ≤ 4` (Poincaré)
this gives `z'∞` at `W₁`-distance `≥ A/2` from `ν_{x∞}` with bounded coordinates, hence at
distance `≳ A` from the axis of the cone, so `B(z'∞, A')` is Euclidean for `A ≥ A(A')`. The
limit is static, so the same holds at every earlier slice; curvature-volume pseudolocality
(`closed_solution_curvature_volume`, `fixed_ball_bound_of_curvatureVolumeEstimate`) applied
on the closed rows from a slice `≤ Tᵢ - 101` gives `|Rm| ≤ C/A'²` on a parabolic region that
contains `P(x'ᵢ, Tᵢ; 10)` by the `P*`-neighbourhood containment of the source. Along all of
`L`'s indices (not just a subsequence) by the subsequence-of-subsequence argument.

*Refute note.* The window `[Tᵢ - 100, Tᵢ]` reaches before the slice `tᵢ`, so a proof from
`L` alone (window `[-η, η]` about `tᵢ`) does not suffice; see the module docstring.
*Estimate.* The largest child, about 500 lines; split it into an initial-curvature-volume
adapter from smooth convergence to a flat ball, and a pseudolocality-on-rows wrapper. -/
def WeakBckwdsDevNoExpansionCurvStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      WeakBckwdsDevCurvSmall (X (L.subsequence i)) (x' (L.subsequence i)) η

/-- **Child (b): the far points are captured by a compact set of the limit** (Bamler III,
line 7290, "`(x'ᵢ, t*)` converge to a point `x''∞ ∈ ℛ_{t*}`"). For `A ≥ A₀`, the points
`x'ᵢ` (read at the slices `tᵢ`) are eventually chart images of points of one compact
`K ⊆ L.Limit`.

*Why true.* The pseudolocality bound of child (a) gives a uniform curvature-radius floor at
`(x'ᵢ, tᵢ)`, and `d_{tᵢ}`-closeness of `x'ᵢ` to the centre `z'ᵢ` of the flat ball, at
bounded `W₁`-distance from `ν_{xᵢ; tᵢ}`, gives a potential bound; row-maximality of `L`
(Theorem 9.31 of Paper II) captures such sequences.

*Refute note.* Stated for the given `x'`, not as an eventual form of `IsRowMaximal`: the
latter needs bounds at every index, and an early row may have a singular slice. *Estimate.*
About 250 lines over child (a)'s analysis. -/
def WeakBckwdsDevNoExpansionCaptureStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ K : Set L.Limit, IsCompact K ∧
      ∀ᶠ i in atTop, ∃ z ∈ K, z ∈ L.domain i ∧ L.chart i z = x' (L.subsequence i)

/-- **Child (c): the cone image is dense** (Bamler III, lines 7196–7204: `ℛ_{t*}` is
`M'∞ × ℝ^{n-2}`, with `M'∞` the flat cone possibly minus its vertex). For a row-maximal cone
limit of rows with (i)–(v), the image of `{r > 0}` under the cone map is dense in `L.Limit`.

*Why true.* The regular slice of the source's `𝔽`-limit is `C(N) × ℝ^{n-2}`, possibly minus
the axis, and every limit `L` of the rows maps into it by a local isometry; the axis is
nowhere dense. Equivalently, the Gaussian mass of the cone image, `vol(N) e^{-W}/(2π)` by
`cone_measure`, is `1` (the source's `vol(N, g^N) = 2π e^{W∞}`), so its complement, a closed
set of zero Gaussian (hence Riemannian) measure, has empty interior.

*Refute note.* Not a consequence of the fields of `SplitConeLimitGen` and `IsRowMaximal`
alone: they leave the mass of the cone image free. *Estimate.* About 300 lines via the mass
route, given the Nash entropy identity for the cone (`W∞ = log(vol(N)/2π)`). -/
def WeakBckwdsDevNoExpansionConeDenseStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  Dense (L.cone '' {p | 0 < p.2.1})

/-- **Child (d): limit points of the far points are off the axis** (Bamler III, lines
7270–7280, "the ball `B(z'∞, A')` is relatively compact and Euclidean"). For `A ≥ A₀`, every
limit `x₀` of chart preimages `zⱼ` of `x'_{ξ j}` has `Σₐ yₐ(x₀)² < 4τ∞ (f∞(x₀) - W∞)`; on the
cone image this says `r > 0`.

*Why true.* By `potential_converges` and `coordinate_converges`, `f∞(x₀)` and `y∞(x₀)` are
limits of `f_{xᵢ}(x'ᵢ, tᵢ)` and `yᵢ(x'ᵢ, tᵢ)`. The source's bounds (variance `≤ 2Hₙ`,
`∫ y² ≤ 4`, `d_{W₁} ≥ A`) place `x''∞` at distance `≥ A/2 - C` from the `H_n`-centre
of `ν_{x∞; t*}` with `|y∞(x''∞)| ≤ C`, and `f∞ - W∞ = (r² + |y|²)/(4τ∞)` grows like the
squared distance; so `r(x''∞)² ≥ (A/2 - C)² - C > 0` for `A ≥ A₀`.

*Estimate.* About 300 lines (Gaussian concentration of `ν_{x∞}` in the limit, the
`W₁`-to-distance step, and the passage of row values to the limit). -/
def WeakBckwdsDevNoExpansionFarLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (z : ℕ → L.Limit) (x₀ : L.Limit),
      Tendsto z atTop (𝓝 x₀) →
      (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
        L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
      ∑ a, L.coordinate a x₀ ^ 2 < 4 * L.age * (L.potential x₀ - L.entropy)

/-! ## Child (e): off-axis points of the closure of the cone image -/

/-- **A point of the closure of the cone image off the axis is in the cone image.** If
`x₀` is a limit of cone points `cone(θⱼ, rⱼ, yⱼ)`, `rⱼ > 0`, and
`Σₐ yₐ(x₀)² < 4τ (f(x₀) - W)`, then `rⱼ² = 4τ (f - W) - |yⱼ|²` has a positive limit, the
link is compact, and continuity of the cone map off the vertex gives `x₀ = cone p` with
`r(p) > 0`. -/
theorem SplitConeLimitGen.exists_cone_eq_of_mem_closure {n k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitConeLimitGen n k 1 X y t) {x₀ : L.Limit}
    (hx : x₀ ∈ closure (L.cone '' {p | 0 < p.2.1}))
    (hpot : ∑ a, L.coordinate a x₀ ^ 2 < 4 * L.age * (L.potential x₀ - L.entropy)) :
    ∃ p : L.Link × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.2.1 ∧ L.cone p = x₀ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) L.Link
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hx
  choose p hp hpu using hu
  have hp' : ∀ j, 0 < (p j).2.1 := hp
  have hcoord : ∀ a, Tendsto (fun j => L.coordinate a (u j)) atTop
      (𝓝 (L.coordinate a x₀)) := fun a =>
    ((L.coordinate_smooth a).continuous.tendsto x₀).comp hulim
  have hpotl : Tendsto (fun j => L.potential (u j)) atTop (𝓝 (L.potential x₀)) :=
    (L.potential_smooth.continuous.tendsto x₀).comp hulim
  let Y₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun a => L.coordinate a x₀
  have hyeq : ∀ j, (p j).2.2 = WithLp.toLp 2 fun a => L.coordinate a (u j) := by
    intro j
    ext a
    change (p j).2.2 a = L.coordinate a (u j)
    rw [← hpu j, L.cone_coordinate _ (hp' j)]
  have hy : Tendsto (fun j => (p j).2.2) atTop (𝓝 Y₀) := by
    simp only [hyeq]
    exact (PiLp.continuous_toLp 2 _).tendsto _ |>.comp (tendsto_pi_nhds.mpr hcoord)
  have hnorm : ‖Y₀‖ ^ 2 = ∑ a, L.coordinate a x₀ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  set s : ℝ := 4 * L.age * (L.potential x₀ - L.entropy) - ‖Y₀‖ ^ 2 with hs
  have hs0 : 0 < s := by rw [hs, hnorm]; linarith
  have hage := L.age_pos
  have hrsq : ∀ j, (p j).2.1 ^ 2 =
      4 * L.age * (L.potential (u j) - L.entropy) - ‖(p j).2.2‖ ^ 2 := by
    intro j
    rw [← hpu j, L.cone_potential _ (hp' j)]
    field_simp
    ring
  have hr2 : Tendsto (fun j => (p j).2.1 ^ 2) atTop (𝓝 s) := by
    simp only [hrsq]
    exact ((hpotl.sub_const _).const_mul _).sub (hy.norm.pow 2)
  have hr : Tendsto (fun j => (p j).2.1) atTop (𝓝 (Real.sqrt s)) := by
    have h := hr2.sqrt
    simpa only [Real.sqrt_sq (hp' _).le] using h
  obtain ⟨θ, -, φ, hφ, hθ⟩ := (isCompact_univ (X := L.Link)).tendsto_subseq
    (x := fun j => (p j).1) fun _ => mem_univ _
  set q : L.Link × ℝ × EuclideanSpace ℝ (Fin k) := (θ, Real.sqrt s, Y₀)
  have hq : 0 < q.2.1 := Real.sqrt_pos.mpr hs0
  have hpq : Tendsto (p ∘ φ) atTop (𝓝 q) :=
    hθ.prodMk_nhds ((hr.comp hφ.tendsto_atTop).prodMk_nhds (hy.comp hφ.tendsto_atTop))
  have hopen : IsOpen {p : L.Link × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hcont : ContinuousAt L.cone q :=
    L.cone_continuousOn.continuousAt (hopen.mem_nhds hq)
  have h1 : Tendsto (L.cone ∘ p ∘ φ) atTop (𝓝 (L.cone q)) := hcont.tendsto.comp hpq
  have h2 : Tendsto (L.cone ∘ p ∘ φ) atTop (𝓝 x₀) := by
    have : L.cone ∘ p ∘ φ = u ∘ φ := by
      funext j
      exact hpu (φ j)
    rw [this]
    exact hulim.comp hφ.tendsto_atTop
  exact ⟨q, hq, tendsto_nhds_unique h1 h2⟩

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionStatement` over children (a)–(d).** Take `A₀` the largest of
the thresholds of (a), (b) and (d). Capture the far points in a compact `K` (b), extract a
convergent subsequence of their chart preimages, place the limit `x₀` in the cone image off
the axis by density (c), the far-limit bound (d) and (e), and take the link component of its
link coordinate; the curvature bound passes to the subsequence (a). -/
theorem weakBckwdsDevNoExpansion_of_children
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement.{u} E)
    (hc : WeakBckwdsDevNoExpansionConeDenseStatement.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E) :
    WeakBckwdsDevNoExpansionStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, h₁⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hb n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₃, h₃⟩ := hd n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hdense := hc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ (max A₂ A₃), fun A hA R x' hx' => ?_⟩
  have hA₁ : A₁ ≤ A := (le_max_left _ _).trans hA
  have hA₂ : A₂ ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA₃ : A₃ ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
  obtain ⟨K, hKc, hKev⟩ := h₂ A hA₂ R x' hx'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hKev
  choose w hwK hw using fun i : ℕ => hN (i + N) (Nat.le_add_left N i)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
  obtain ⟨x₀, -, φ, hφ, hφlim⟩ := hKc.tendsto_subseq hwK
  let ξ : ℕ → ℕ := fun j => φ j + N
  have hξ : StrictMono ξ := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  have hch : ∀ᶠ j in atTop, (w ∘ φ) j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) ((w ∘ φ) j) = x' (L.subsequence (ξ j)) :=
    Eventually.of_forall fun j => hw (φ j)
  obtain ⟨p, hp, hpx⟩ := L.exists_cone_eq_of_mem_closure (hdense x₀)
    (h₃ A hA₃ R x' hx' ξ hξ (w ∘ φ) x₀ hφlim hch)
  refine ⟨ξ, hξ, p.1, x₀, w ∘ φ, ⟨p, ⟨mem_connectedComponent, hp⟩, hpx⟩, hφlim, hch, ?_⟩
  intro η hη
  exact hξ.tendsto_atTop.eventually (h₁ A hA₁ R x' hx' η hη)

end RicciFlow.Bamler.Structure
