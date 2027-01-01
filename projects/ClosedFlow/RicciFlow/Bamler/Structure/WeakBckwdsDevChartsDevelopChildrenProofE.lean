/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildren

/-! # Child (3E) of the flat development, split: derivative bounds from metric convergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7295. The frozen parent is `WeakBckwdsDevPullbackDerivBoundStatement`
(`WeakBckwdsDevChartsDevelopChildren.lean`).

**Refute note on the parent.** True as frozen. The hypothesis `WeakBckwdsDevPullbackConverges`
uses the global `iteratedFDeriv` of `hⱼ - g_c`, where `g_c` is the coordinate expression of the
smooth metric `g`; since `g_c` is smooth wherever `z ∈ c.target`, this carries the derivatives
of `hⱼ`. The bound at points `z ∈ K` only uses the jets of `Φⱼ ∘ c⁻¹` and of `hⱼ` at `z`, and
the uniform positivity of `g_c` on `K`. Not vacuous: constant sequences `Φⱼ = Φ` of a local
isometry of a flat `(V, g)` satisfy every hypothesis.

The parent splits into
* (E1) `WeakBckwdsDevLimitCoordRegularStatement` (generic Riemannian geometry): the coordinate
  expression of a smooth metric in an atlas chart is smooth over the chart target and uniformly
  positive on compacta of the chart target;
* (E2) `WeakBckwdsDevEuclidPullbackDerivBoundStatement` (generic Euclidean analysis): for maps
  `Fⱼ : ℝⁿ → ℝⁿ`, smooth near a compact `K`, whose coefficients `⟨DFⱼ ·, DFⱼ ·⟩` converge in
  every `C^p` on `K × B × B` to a smooth `h` that is uniformly positive on `K`, all derivatives
  of order `≥ 1` of `Fⱼ` are eventually bounded on `K` (Koszul/Christoffel induction).

`weakBckwdsDevPullbackDerivBound_of_children` proves the parent over (E1) and (E2); the
chart step (smoothness of `Φⱼ ∘ c⁻¹` near `K`) is proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- The coefficients `(z, u, u') ↦ ⟨DF_z u, DF_z u'⟩` of the pulled back Euclidean metric. -/
def weakBckwdsDevEuclidPullbackCoord {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun q => inner ℝ (fderiv ℝ F q.1 q.2.1) (fderiv ℝ F q.1 q.2.2)

/-- **Child (E1): coordinate metrics are smooth and locally uniformly positive** (generic).
For a smooth Riemannian metric `g` and an atlas chart `c`, the coordinate expression
`q ↦ g(dc⁻¹ q.2.1, dc⁻¹ q.2.2)` at `c⁻¹ q.1` is smooth at every `q` with `q.1 ∈ c.target`, and
on every compact `K ⊆ c.target` it is bounded below by `λ |u|²` on the diagonal.

*Why true.* `c⁻¹` is a smooth diffeomorphism of `c.target` onto `c.source` with invertible
differential, and `g` is smooth and positive definite; the coordinate expression is
intrinsic (independent of the auxiliary charts in `mfderiv`), and a continuous positive
quadratic form is uniformly positive on the unit sphere bundle over the compact `K`. -/
def WeakBckwdsDevLimitCoordRegularStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M),
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ K ⊆ c.target, IsCompact K →
    (∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      q.1 ∈ c.target → ContDiffAt ℝ ∞ (fun q => limitMetricCoord g c (0, q)) q) ∧
    ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ limitMetricCoord g c (0, z, v, v)

/-- **Child (E2): Euclidean derivative bounds from metric convergence** (generic). If
`Fⱼ : ℝⁿ → ℝⁿ` are eventually smooth at the points of a compact `K`, `h` is smooth near
`K × B × B` and `h(z, v, v) ≥ λ |v|²` for `z ∈ K`, `|v| ≤ 1`, and the coefficients
`⟨DFⱼ ·, DFⱼ ·⟩` converge to `h` in every `C^p` norm on `K × B × B`, then every derivative of
`Fⱼ` of order `m ≥ 1` is eventually bounded on `K`.

*Why true.* Order one: `|DFⱼ v|² = hⱼ(z, v, v) ≤ sup h + 1`. Eventually `hⱼ(z, v, v) ≥ λ/2`
on unit `v`, so `DFⱼ(z)` is invertible with `|DFⱼ(z)⁻¹| ≤ (2/λ)^{1/2}`. Differentiating
`⟨∂ₐF, ∂_bF⟩ = hⱼ,ab` gives Koszul's identity `⟨∂ₐ∂_bF, ∂_cF⟩ = ½(∂ₐh_bc + ∂_bh_ac - ∂_ch_ab)`,
hence `|D²Fⱼ| ≤ C |DFⱼ⁻¹| |Dhⱼ|`; differentiating it `m` more times expresses
`⟨D^{m+2}F, DF⟩` through `D^{≤ m+1}hⱼ` and `⟨D^{i+2}F, D^{m+1-i}F⟩` with `i < m`, so induction
bounds every order. `D^r hⱼ` is eventually within `1` of `D^r h`, bounded on the compact
`K × B × B` by smoothness of `h`. -/
def WeakBckwdsDevEuclidPullbackDerivBoundStatement : Prop :=
  ∀ (n : ℕ) (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
    (∀ᶠ j in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (F j) z) →
    (∀ q ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), ContDiffAt ℝ ∞ h q) →
    (∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 →
      lam * ‖v‖ ^ 2 ≤ h (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j => weakBckwdsDevEuclidPullbackCoord (F j)) h) →
    ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (F j) z‖ ≤ C

/-- A map smooth on an open `V` of a manifold reads smoothly through an atlas chart at every
point of the chart target mapped into `V`. -/
theorem weakBckwdsDev_contDiffAt_comp_symm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {V : Set M}
    (hV : IsOpen V) {Φ : M → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ V)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ c.target) (hzV : c.symm z ∈ V) :
    ContDiffAt ℝ ∞ (fun w => Φ (c.symm w)) z := by
  have hcm := IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) hc
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas hcm hz
  have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ (c.symm z) :=
    hΦ.contMDiffAt (hV.mem_nhds hzV)
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp z h1)

/-- **`WeakBckwdsDevPullbackDerivBoundStatement` over (E1) and (E2).** In an atlas chart `c`,
the maps `Φⱼ ∘ c⁻¹` are eventually smooth near `K`, their pulled back coefficients are
`weakBckwdsDevPullbackCoord (Φⱼ) c`, and the limit coefficients are smooth and uniformly
positive (E1); (E2) bounds the derivatives. -/
theorem weakBckwdsDevPullbackDerivBound_of_children
    (hE1 : WeakBckwdsDevLimitCoordRegularStatement.{u})
    (hE2 : WeakBckwdsDevEuclidPullbackDerivBoundStatement) :
    WeakBckwdsDevPullbackDerivBoundStatement.{u} := by
  intro n M _ _ _ g V hV Φ hsm hconv c hc K hKt hK hKV m hm
  obtain ⟨hreg, lam, hlam, hpos⟩ := hE1 n M g c hc K hKt hK
  refine hE2 n (fun j z => Φ j (c.symm z)) (fun q => limitMetricCoord g c (0, q)) K hK ?_
    (fun q hq => hreg q (hKt hq.1)) ⟨lam, hlam, fun z hz v _ => hpos z hz v⟩
    (fun p => hconv c hc K hKt hK hKV p) m hm
  filter_upwards [hsm] with j hj z hz
  exact weakBckwdsDev_contDiffAt_comp_symm hV hj hc (hKt hz) (hKV ⟨z, hz, rfl⟩)

end RicciFlow.Bamler.Structure
