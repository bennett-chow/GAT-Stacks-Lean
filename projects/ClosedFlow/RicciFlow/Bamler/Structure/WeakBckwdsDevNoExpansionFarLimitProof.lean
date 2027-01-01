/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionChildren

/-! # Child (d) of `Cl_x_pp_no_expansion`: the passage to the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7270–7290. The target is `WeakBckwdsDevNoExpansionFarLimitStatement`
(`WeakBckwdsDevNoExpansionChildren.lean`).

**Split.** The quantity `Σₐ yₐ² < 4τ (f - W)` at a limit point `x₀` is the limit of the row
quantity `qᵢ = 4τᵢ (fᵢ - Wᵢ) - Σₐ yᵢₐ²` at the far points `(x'ᵢ, tᵢ)`, since `τᵢ → τ∞`,
`Wᵢ → W∞` and the potentials and coordinates converge locally uniformly in charts. So the
target reduces to the row-level child

* `WeakBckwdsDevNoExpansionFarRowStatement`: for `A ≥ A₀`, `qᵢ(x'ᵢ, tᵢ) ≥ c > 0` eventually
  along `L`'s indices;

and `weakBckwdsDevNoExpansionFarLimit_of_row` proves the target over it. The analytic content
(the source's `W₁` and Gaussian-concentration argument) is all in the child.

* `tendsto_of_mapCInfConvergenceOnCompacts_moving`: locally uniform convergence evaluated at
  moving points.
* `SplitStaticLimitGen.tendsto_rowPotential_moving`, `…tendsto_rowCoordinate_moving`: row
  potentials and coordinates at chart images `chartᵢ(zⱼ)` with `zⱼ → x₀`, along `ξ`.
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

/-! ## Convergence at moving points -/

/-- **Locally uniform convergence at moving points.** If `Φᵢ → Φ∞` uniformly on compact
subsets of an open `U`, `Φ∞` is continuous on `U`, `wⱼ → w₀ ∈ U` and `ξ j → ∞`, then
`Φ_{ξ j}(wⱼ) → Φ∞(w₀)`. -/
theorem tendsto_of_mapCInfConvergenceOnCompacts_moving {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Φinf : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) (hc : ContinuousOn Φinf U)
    {w : ℕ → EuclideanSpace ℝ (Fin n)} {w₀ : EuclideanSpace ℝ (Fin n)} (hw₀ : w₀ ∈ U)
    (hw : Tendsto w atTop (𝓝 w₀)) {ξ : ℕ → ℕ} (hξ : Tendsto ξ atTop atTop) :
    Tendsto (fun j => Φ (ξ j) (w j)) atTop (𝓝 (Φinf w₀)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  have hKU : Metric.closedBall w₀ (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK := h _ (isCompact_closedBall w₀ (δ / 2)) hKU 0
  have h1 : Tendsto (fun j => Φ (ξ j) (w j) - Φinf (w j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k0, hk0⟩ := hK (ε / 2) (by positivity)
    have hev : ∀ᶠ j in atTop, k0 ≤ ξ j ∧ w j ∈ Metric.closedBall w₀ (δ / 2) :=
      (hξ.eventually_ge_atTop k0).and
        (hw.eventually (Metric.closedBall_mem_nhds w₀ (by positivity)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun j hj => ?_⟩
    have hb := hk0 (ξ j) (hN j hj).1 0 le_rfl (w j) (hN j hj).2
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
    rw [Real.dist_eq, sub_zero]
    linarith
  have h2 : Tendsto (fun j => Φinf (w j)) atTop (𝓝 (Φinf w₀)) :=
    (hc.continuousAt (hU.mem_nhds hw₀)).tendsto.comp hw
  have h3 := h1.add h2
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- Chart-coordinate form of moving points: with `c` the chart at `x₀` and `zⱼ → x₀`,
eventually `zⱼ ∈ c.source`, and `c zⱼ → c x₀ ∈ c.target`. -/
theorem moving_chart (L : SplitStaticLimitGen n k X y t) {z : ℕ → L.Limit} {x₀ : L.Limit}
    (hz : Tendsto z atTop (𝓝 x₀)) :
    (∀ᶠ j in atTop, z j ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) ∧
      Tendsto (fun j => chartAt (EuclideanSpace ℝ (Fin n)) x₀ (z j)) atTop
        (𝓝 (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x₀)) ∧
      chartAt (EuclideanSpace ℝ (Fin n)) x₀ x₀ ∈
        (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target :=
  ⟨hz.eventually ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_source.mem_nhds
      (mem_chart_source _ x₀)),
    ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).continuousAt (mem_chart_source _ x₀)).tendsto.comp
      hz,
    (chartAt (EuclideanSpace ℝ (Fin n)) x₀).map_source (mem_chart_source _ x₀)⟩

/-- **Row potentials at moving chart points.** If `zⱼ → x₀` in the limit and `ξ j → ∞`, the
row potentials at `chart_{ξ j}(zⱼ)` converge to `f∞(x₀)`. -/
theorem tendsto_rowPotential_moving (L : SplitStaticLimitGen n k X y t) {z : ℕ → L.Limit}
    {x₀ : L.Limit} (hz : Tendsto z atTop (𝓝 x₀)) {ξ : ℕ → ℕ} (hξ : Tendsto ξ atTop atTop) :
    Tendsto (fun j => kernelPotential (X (L.subsequence (ξ j))).data.S.base.metric
      (X (L.subsequence (ξ j))).kernel (t (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
      (X (L.subsequence (ξ j))).data.basepoint (L.chart (ξ j) (z j))) atTop
      (𝓝 (L.potential x₀)) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with hcdef
  obtain ⟨hsrc, hw, hw₀⟩ := L.moving_chart hz
  have hcont : ContinuousOn (fun w => L.potential (c.symm w)) c.target :=
    L.potential_smooth.continuous.comp_continuousOn c.continuousOn_symm
  have h := tendsto_of_mapCInfConvergenceOnCompacts_moving c.open_target
    (L.potential_converges c (chart_mem_atlas _ x₀)) hcont hw₀ hw hξ
  rw [c.left_inv (mem_chart_source _ x₀)] at h
  refine h.congr' ?_
  filter_upwards [hsrc] with j hj
  rw [c.left_inv hj]

/-- **Row coordinates at moving chart points.** If `zⱼ → x₀` in the limit and `ξ j → ∞`,
the row coordinates at `chart_{ξ j}(zⱼ)` converge to `y∞(x₀)`. -/
theorem tendsto_rowCoordinate_moving (L : SplitStaticLimitGen n k X y t) (a : Fin k)
    {z : ℕ → L.Limit} {x₀ : L.Limit} (hz : Tendsto z atTop (𝓝 x₀)) {ξ : ℕ → ℕ}
    (hξ : Tendsto ξ atTop atTop) :
    Tendsto (fun j => y (L.subsequence (ξ j)) a (t (L.subsequence (ξ j)))
      (L.chart (ξ j) (z j))) atTop (𝓝 (L.coordinate a x₀)) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with hcdef
  obtain ⟨hsrc, hw, hw₀⟩ := L.moving_chart hz
  have hcont : ContinuousOn (fun w => L.coordinate a (c.symm w)) c.target :=
    (L.coordinate_smooth a).continuous.comp_continuousOn c.continuousOn_symm
  have h := tendsto_of_mapCInfConvergenceOnCompacts_moving c.open_target
    (L.coordinate_converges a c (chart_mem_atlas _ x₀)) hcont hw₀ hw hξ
  rw [c.left_inv (mem_chart_source _ x₀)] at h
  refine h.congr' ?_
  filter_upwards [hsrc] with j hj
  rw [c.left_inv hj]

end SplitStaticLimitGen

/-! ## The row-level child -/

/-- **The far points stay off the axis, at the rows** (Bamler III, lines 7270–7290). For a
row-maximal cone limit `L` there is `A₀` such that for `A ≥ A₀`, `R` and far points `x'ᵢ` as
in child (1) of the development, the row radial quantity
`qᵢ = 4τᵢ (fᵢ(x'ᵢ, tᵢ) - Wᵢ) - Σₐ yᵢₐ(x'ᵢ, tᵢ)²` (with `τᵢ = Tᵢ - tᵢ`, `fᵢ` the potential of
`ν_{xᵢ,Tᵢ}` and `Wᵢ = 𝒩_{xᵢ,Tᵢ}(1)`) is eventually at least some `c > 0` along `L`'s indices.

*Why true.* The source: along any subsequence a further subsequence has `(x'ᵢ, tᵢ)`
converging to `x''∞ ∈ ℛ_{t*}` with smooth convergence nearby (pseudolocality from the
Euclidean ball about the `Hₙ`-centre `z'∞` of the limit of `ν_{x'ᵢ,Tᵢ; tᵢ}`, which lies at
distance `≥ A - C` from the centre of `ν_{x∞; t*}`, while `|y∞(z'∞)| ≤ C` since
`∫ yᵢ(·, tᵢ) dν_{x'ᵢ,Tᵢ; tᵢ} = yᵢ(x'ᵢ, Tᵢ) = 0` and `∫ y² ≤ 4`). So `qᵢ → r(x''∞)² ≥ (A/2 - C)²`
on the further subsequence, with `C = C(n)`; `c = (A/2 - C)² / 2` works along all of `L`'s
indices for `A ≥ A₀ = 4C`.

*Refute notes.* Static flat rows (huge flat tori, `y` the last `n - 2` coordinates): the far
points have `y = 0`, `|x'ᵢ - xᵢ| ≥ A` (`W₁` between translates), and `qᵢ = |x'ᵢ - xᵢ|² ≥ A²`.
A cone `C(S¹_ℓ) × ℝ^{n-2}`: `qᵢ ≈ r²`, and the `W₁` bound forces `r ≳ A`. The constant `c`
may depend on `A` (not on `i`); only `∀ᶠ` is asked, so early rows are irrelevant. -/
def WeakBckwdsDevNoExpansionFarRowStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ 4 * ((X (L.subsequence i)).time - t (L.subsequence i)) *
          (kernelPotential (X (L.subsequence i)).data.S.base.metric
            (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
            (X (L.subsequence i)).data.basepoint (x' (L.subsequence i)) -
            (X (L.subsequence i)).entropy) -
        ∑ a, y (L.subsequence i) a (t (L.subsequence i)) (x' (L.subsequence i)) ^ 2

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionFarLimitStatement` over the row-level child.** Along `ξ`, the
row quantity at `x'_{ξ j} = chart_{ξ j}(zⱼ)` converges to `4τ∞ (f∞(x₀) - W∞) - Σₐ y∞ₐ(x₀)²`
(ages, entropies, and the moving-point convergence of potentials and coordinates), and it
is eventually `≥ c > 0`. -/
theorem weakBckwdsDevNoExpansionFarLimit_of_row
    (h : WeakBckwdsDevNoExpansionFarRowStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarLimitStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, hA₀⟩ := h n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨A₀, fun A hA R x' hx' ξ hξ z x₀ hz hch => ?_⟩
  obtain ⟨c, hc, hev⟩ := hA₀ A hA R x' hx'
  have hξt := hξ.tendsto_atTop
  have hage := L.age_converges.comp hξt
  have hent := L.entropy_converges.comp hξt
  have hpot := L.tendsto_rowPotential_moving hz hξt
  have hcoord : Tendsto (fun j => ∑ a, y (L.subsequence (ξ j)) a (t (L.subsequence (ξ j)))
      (L.chart (ξ j) (z j)) ^ 2) atTop (𝓝 (∑ a, L.coordinate a x₀ ^ 2)) :=
    tendsto_finsetSum _ fun a _ => (L.tendsto_rowCoordinate_moving a hz hξt).pow 2
  have hlim := ((hage.const_mul 4).mul (hpot.sub hent)).sub hcoord
  have hge : c ≤ 4 * L.age * (L.potential x₀ - L.entropy) - ∑ a, L.coordinate a x₀ ^ 2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hξt.eventually hev, hch] with j hj hj'
    have hj2 := hj
    rw [← hj'.2] at hj2
    exact hj2
  linarith

end RicciFlow.Bamler.Structure
