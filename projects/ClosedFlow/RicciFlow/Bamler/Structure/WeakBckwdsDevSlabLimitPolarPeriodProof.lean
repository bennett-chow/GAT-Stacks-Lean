/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitAngleFloorProof

/-! # (A-3) the period of a polar chart of `L.Limit`: the split (job J611)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(Thm 15.80), lines 5742–5770, at `k = n - 2`.

J600's (A-3) `WeakBckwdsDevSlabLimitPolarPeriodStatement` is closed here over one child.

*Truth check.* `IsLimitPolarChart` does not tie the chart coordinates `(r, y)` to `q∞`, `y∞`:
in a cone component `C(S¹_ℓ)° × ℝⁿ⁻²` of `L.Limit`, `(r, φ, y) ↦ Φ (r, φ, y + b)` is again a
polar chart of period `ℓ`, and its circle `{r = 1, y = 0}` has `y∞ = b`, so it does not lie in
`N_L` for `b ≠ 0`. Hence the naive child "the chart's unit circle lies in `N_L`" is false; the
child (P-a′) below instead asks for some `y₀` (the chart's axis is the cone axis, and
`y∞ ∘ Φ = B y + b` with `B` orthogonal, so `y₀ = -B⁻¹ b`).

* (P-a′) `WeakBckwdsDevSlabLimitPolarAxisStatement` (open child): `θ = 2π`, or for some `y₀`
  the circle `u ↦ Φ (1, u, y₀)` is, near itself, all of `N_L` (an open `W` with
  `W ∩ N_L = range`).
* (P-b) `SplitStaticLimitGen.isLimitPolarChart_unitLoop` (proved): the circle
  `u ↦ Φ (1, u, y₀)` is a smooth unit-speed `θ`-periodic loop, injective on `[0, θ)`.
* (P-c) `range_eq_connectedComponentIn_of_periodic` (proved): a continuous periodic loop whose
  range is cut out of `N` by an open set is a whole connected component of `N`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or the `CurvBall` leaves is used; no `hessTensorAt`, no `NashRow*` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (P-c) a periodic loop cut out by an open set is a whole component -/

/-- **(P-c)** If a continuous `θ`-periodic loop `γ` (`θ ≠ 0`) has range `W ∩ N` for an open
set `W`, then its range is the connected component of `N` through `γ 0`: the range is compact,
hence closed, and the component is preconnected inside `W ∪ (range γ)ᶜ`. -/
theorem range_eq_connectedComponentIn_of_periodic {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {γ : ℝ → Z} {θ : ℝ} (hθ : θ ≠ 0) (hγ : Continuous γ) (hper : ∀ u, γ (u + θ) = γ u)
    {N W : Set Z} (hW : IsOpen W) (hWN : W ∩ N = range γ) :
    range γ = connectedComponentIn N (γ 0) := by
  have hC : IsClosed (range γ) := (Function.Periodic.compact_of_continuous hper hθ hγ).isClosed
  have hγN : range γ ⊆ N := hWN ▸ inter_subset_right
  have hγW : range γ ⊆ W := hWN ▸ inter_subset_left
  have h0 : γ 0 ∈ range γ := mem_range_self 0
  refine Subset.antisymm
    ((isConnected_range hγ).isPreconnected.subset_connectedComponentIn h0 hγN) ?_
  have hTN : connectedComponentIn N (γ 0) ⊆ N := connectedComponentIn_subset _ _
  have hcover : connectedComponentIn N (γ 0) ⊆ W ∪ (range γ)ᶜ := by
    intro z _
    by_cases hzW : z ∈ W
    · exact Or.inl hzW
    · exact Or.inr fun hzC => hzW (hγW hzC)
  have hdisj : connectedComponentIn N (γ 0) ∩ (W ∩ (range γ)ᶜ) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzT hzW hzC
    exact hzC (hWN ▸ ⟨hzW, hTN hzT⟩)
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn W
      (range γ)ᶜ hW hC.isOpen_compl hcover hdisj with h | h
  · intro z hz
    rw [← hWN]
    exact ⟨h hz, hTN hz⟩
  · exact absurd (h (mem_connectedComponentIn (hγN h0))) (not_not.2 h0)

/-! ## (P-b) the circles of a polar chart -/

namespace SplitStaticLimitGen

variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **(P-b)** For a polar chart `Φ` of period `θ` and any `y₀`, the circle
`u ↦ Φ (1, u, y₀)` is a smooth `θ`-periodic loop, injective on `[0, θ)`, of unit speed
(the chart metric `dr² + r² dφ² + |dy|²` at `r = 1` on the vector `∂_φ`). -/
theorem isLimitPolarChart_unitLoop (L : SplitStaticLimitGen n k X y t) {j : ℕ}
    {Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin j) → L.Limit} {θ : ℝ} (hΦ : L.IsLimitPolarChart Φ θ)
    (y₀ : EuclideanSpace ℝ (Fin j)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun u : ℝ => Φ (1, u, y₀)) ∧
    (∀ u, Φ (1, u + θ, y₀) = Φ (1, u, y₀)) ∧ InjOn (fun u : ℝ => Φ (1, u, y₀)) (Ico 0 θ) ∧
    ∀ u, L.metric.inner (Φ (1, u, y₀))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => Φ (1, u, y₀)) u (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => Φ (1, u, y₀)) u (1 : ℝ)) = 1 := by
  obtain ⟨hsm, hper, hinj, hiso⟩ := hΦ
  let e : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin j) := fun u => ((1 : ℝ), u, y₀)
  have hopen : IsOpen {p : ℝ × ℝ × EuclideanSpace ℝ (Fin j) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hemem : ∀ u, e u ∈ {p : ℝ × ℝ × EuclideanSpace ℝ (Fin j) | 0 < p.1} := fun u => by
    simp [e]
  have heD : ∀ u, HasFDerivAt e ((0 : ℝ →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin j)))) u :=
    fun u => (hasFDerivAt_const (1 : ℝ) u).prodMk ((hasFDerivAt_id u).prodMk
      (hasFDerivAt_const y₀ u))
  have hecd : ContDiff ℝ ∞ e :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) ∞ e := hecd.contMDiff
  have hat : ∀ u, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) ∞ Φ (e u) :=
    fun u => hsm.contMDiffAt (hopen.mem_nhds (hemem u))
  refine ⟨fun u => (hat u).comp u (he u), fun u => hper (1, u, y₀), ?_, fun u => ?_⟩
  · intro a ha b hb hab
    have h := hinj
      (show e a ∈ {p : ℝ × ℝ × EuclideanSpace ℝ (Fin j) | 0 < p.1 ∧ p.2.1 ∈ Ico 0 θ} from
        ⟨hemem a, ha⟩)
      (show e b ∈ {p : ℝ × ℝ × EuclideanSpace ℝ (Fin j) | 0 < p.1 ∧ p.2.1 ∈ Ico 0 θ} from
        ⟨hemem b, hb⟩) hab
    exact congrArg (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin j) => p.2.1) h
  · have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => Φ (1, u, y₀)) u =
        (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) Φ (e u)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) e u) :=
      mfderiv_comp (f := e) (g := Φ) u ((hat u).mdifferentiableAt (by simp))
        ((he u).mdifferentiableAt (by simp))
    have hde : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) e u (1 : ℝ) =
        ((0 : ℝ), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin j))) := by
      rw [mfderiv_eq_fderiv]
      exact (show ((0 : ℝ), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin j))) = fderiv ℝ e u 1 by
        rw [(heD u).fderiv]; simp).symm
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => Φ (1, u, y₀)) u (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) Φ (e u)
          ((0 : ℝ), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin j))) := by
      rw [hd]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) Φ (e u)) hde
    rw [hv]
    have h := hiso (e u) (hemem u) ((0 : ℝ), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin j)))
    simpa [e] using h

end SplitStaticLimitGen

/-! ## (P-a′) the axis of a polar chart (open child) -/

variable (E) in
/-- **(P-a′) Bamler III obligation: a polar chart of `L.Limit` of period `θ ≠ 2π` is centred
on the cone axis** (`Thm_limit_from_almost_cone`, lines 5742–5770, at `k = n - 2`).
Hypotheses of (B3-b) and a row-maximal cone limit `L`. Either `θ = 2π`, or for some `y₀` the
circle `u ↦ Φ (1, u, y₀)` is cut out of `N_L = {q∞ = 1, y∞ = 0}` by an open set `W`.

*Why true.* The cone image `cone '' {r > 0} ≅ C(Link)° × ℝⁿ⁻²` (`Link` a compact 1-manifold:
finitely many circles of lengths `ℓᵢ`) is open, carries `q∞ = r²` (`cone_potential`) and
`y∞ = y` (`cone_coordinate`), and is dense in `L.Limit` (Gaussian mass one on both sides:
`IsRowMaximal` and l.5766). A closed complement point is reached only along `r → 0`, and the
holonomy/injectivity of a flat ball forces it to lie over a circle with `ℓᵢ = 2π`. `Φ` is a
local isometry of a connected flat domain, so it lands in one component `V`. Lift to the
universal covers `{(r, φ, y) | r > 0}` and develop into `ℝⁿ`: `dev ∘ Φ̃ = A ∘ dev` with
`A ∈ E(n)`; if `V` is flat `ℝⁿ` minus part of its axis, periodicity gives `θ ∈ 2πℤ` and
injectivity on `[0, θ)` gives `θ = 2π`. Otherwise `V = C(S¹_ℓ)° × ℝⁿ⁻²`, `dev` maps onto
`ℝⁿ` minus the axis on both sides, so `A` fixes the axis and
`Φ (r, φ, y) = cone (σ (± φ + φ₀), r, B y + b)` with `B` orthogonal, `θ = ℓ`. Take
`y₀ = -B⁻¹ b` and `W = cone '' (Cᵢ × Ioi 0 × univ)` for the circle `Cᵢ` of `Link` under `V`.
Size: 200–300 (split: density of the cone image and the component structure of `L.Limit`;
the developing-map rigidity of an injective flat polar chart into a flat cone).

*Refute note.* `L.Limit = ℝⁿ`, `Φ` a translated polar chart: `θ = 2π`, first disjunct. The
naive form without `y₀` (the chart's own circle `{r = 1, y = 0}`) is false: shift `y` by `b`. -/
def WeakBckwdsDevSlabLimitPolarAxisStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
    WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ (θ : ℝ) (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → L.Limit),
    0 < θ → L.toSplitStaticLimitGen.IsLimitPolarChart Φ θ →
    θ = 2 * Real.pi ∨
      ∃ (y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))) (W : Set L.Limit), IsOpen W ∧
        W ∩ L.toSplitStaticLimitGen.unitLevelSet = range (fun u : ℝ => Φ (1, u, y₀))

/-! ## The glue -/

/-- **(A-3) over (P-a′).** If `θ ≠ 2π`, (P-a′) gives `y₀` and an open `W` cutting the circle
`γ u = Φ (1, u, y₀)` out of `N_L`; (P-b) makes `γ` a smooth unit-speed `θ`-periodic loop
injective on `[0, θ)`, and (P-c) makes its range the component of `N_L` through `γ 0`, so
`θ ∈ unitLinkLengths L`. -/
theorem weakBckwdsDevSlabLimitPolarPeriod_of_children
    (hax : WeakBckwdsDevSlabLimitPolarAxisStatement.{u} E) :
    WeakBckwdsDevSlabLimitPolarPeriodStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL θ Φ hθ hΦ
  rcases hax n hdim h2n Y X D ε y U ψ hrows t ht L hL θ Φ hθ hΦ with h2π | ⟨y₀, W, hW, hWN⟩
  · exact Or.inr h2π
  obtain ⟨hsm, hper, hinj, hunit⟩ := L.toSplitStaticLimitGen.isLimitPolarChart_unitLoop hΦ y₀
  exact Or.inl ⟨hθ, fun u : ℝ => Φ (1, u, y₀), hsm, hper, hinj, hunit,
    range_eq_connectedComponentIn_of_periodic hθ.ne' hsm.continuous hper hW hWN⟩

end RicciFlow.Bamler.Structure
