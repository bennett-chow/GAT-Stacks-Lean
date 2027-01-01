/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamConvLocal
import RicciFlow.Analysis.Manifold.CenterOfMassParamSmoothLocal
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Child A of local G2 over its children

`g2LocalBranch_of_children` proves `G2LocalBranchStatement` from
* `G2DistSqConvStatement` (A1): the squared slice distances `d_k²` are eventually `C^∞` on a
  fixed box near `q₀` and converge in `C^∞` there to `d∞²`, whose `y`-Hessian at the diagonal is
  `2 Ginf`;
* `ConvArgminStatement` (A2): a generic convergent-argmin implicit function theorem;
* `branchEnergyConv` (A3): the energies `E_k (q, y)` converge in `C^∞` on a small product
  `B(q₀, δ) × B(q₀.2, δ)` to `½ ∑ λ_i (q) d∞²(q.1, y, q.2)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

/-- The box `B(s₀, r) × B(x₀, r) × B(x₀, r)` of `(s, y, p)`. -/
def distBox {E : Type*} [NormedAddCommGroup E] (q₀ : ℝ × E) (r : ℝ) : Set (ℝ × E × E) :=
  Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r ×ˢ Metric.ball q₀.2 r

/-- **Child A1: the squared distances converge in `C^∞` on a fixed box.** Under the metric
hypotheses of G2, each `q₀ ∈ Ω` has `r > 0` with `B(s₀, r) × B(x₀, r) ⊆ Ω` such that, on the box
`B(s₀, r) × B(x₀, r) × B(x₀, r)` of `(s, y, p)`, the maps `(s, y, p) ↦ d_{k,s}(y, p)²` are
eventually `C^∞`, `d∞²` is `C^∞`, `d_k² → d∞²` in `C^∞` on compacta, and the `y`-Hessian of
`d∞²` at `y = p` is `2 Ginf (s, p)`.

True (checked by hand): for `r` small and `k` large, `G k` is uniformly `C²`-close to `Ginf` on
a compact neighbourhood of the slice balls, so paths leaving it are long (as in
`G2FarEnergyStatement`) and `d_k` is the distance of a metric with injectivity radius bounded
below uniformly in `k`; then `d_k² = |exp_{k,s,p}⁻¹ y|²`, and the exponential maps converge in
`C^∞` with their coefficients (smooth dependence of the geodesic ODE on parameters, with
`1/k`-type parameters replaced by the `C^∞` convergence). The Ginf clauses are
`CoordDistSqSmoothStatement`. -/
def G2DistSqConvStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    ∀ q₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r ⊆ Ω ∧
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞
        (fun z : ℝ × E × E => coordDistSq Ω (G k) z.1 z.2.1 z.2.2) (distBox q₀ r)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E × E => coordDistSq Ω Ginf z.1 z.2.1 z.2.2)
        (distBox q₀ r) ∧
      MapCInfConvergenceOnCompacts (distBox q₀ r)
        (fun k (z : ℝ × E × E) => coordDistSq Ω (G k) z.1 z.2.1 z.2.2)
        (fun z : ℝ × E × E => coordDistSq Ω Ginf z.1 z.2.1 z.2.2) ∧
      ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r,
        fderiv ℝ (fderiv ℝ fun y => coordDistSq Ω Ginf s y p) p = (2 : ℝ) • Ginf (s, p)

/-- **Child A2: a convergent-argmin implicit function theorem.** Let `F k → Finf` in `C^∞` on
compacta of an open `W ⊆ Z × E` (finite-dimensional), with `Finf` and eventually each `F k`
`C^∞` on `W`. Let `yinf` be `C^∞`, a critical point of `Finf (z, ·)` for `z` near `z₀`, with
positive definite Hessian at `(z₀, yinf z₀) ∈ W`. Then there are `R > 0`, an open `N ∋ z₀` and
maps `cm k`, eventually `C^∞` on compacta of `N`, converging to `yinf` in `C^∞` on compacta of
`N`, and for large `k` the unique minimisers of `F k (z, ·)` on `B(yinf z₀, R)`.

True (checked by hand): the Hessian of `Finf` is `≥ 2c` near `(z₀, yinf z₀)`, hence that of
`F k` is `≥ c` on a compact neighbourhood for large `k` (`C²` convergence), so `F k (z, ·)` is
strictly convex on `B(yinf z₀, 2R)`; with `N` small, `yinf z` is within `R / 2` of `yinf z₀`, so
`Finf (z, ·) ≥ Finf (z, yinf z) + c R² / 4` on the sphere, and uniform convergence puts the
minimiser of `F k (z, ·)` on the closed ball inside the open ball. The critical points solve
`∂_y F k (z, y) = 0`, whose `C^∞`-convergent data and invertible limit derivative give
implicit solutions converging in `C^∞` (differentiate `∂_y F (z, y (z)) = 0` and induct). -/
def ConvArgminStatement : Prop :=
  ∀ (Z E : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Set (Z × E)), IsOpen W →
    ∀ (F : ℕ → Z × E → ℝ) (Finf : Z × E → ℝ) (yinf : Z → E) (z₀ : Z),
    (z₀, yinf z₀) ∈ W → ContDiffOn ℝ ∞ Finf W → (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (F k) W) →
    MapCInfConvergenceOnCompacts W F Finf → ContDiff ℝ ∞ yinf →
    (∀ᶠ z in 𝓝 z₀, fderiv ℝ (fun y => Finf (z, y)) (yinf z) = 0) →
    (∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun y => Finf (z₀, y)) (yinf z₀) v v) →
    ∃ R : ℝ, 0 < R ∧ ∃ N : Set Z, IsOpen N ∧ z₀ ∈ N ∧ ∃ cm : ℕ → Z → E,
      (∀ K ⊆ N, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (cm k) z) ∧
      MapCInfConvergenceOnCompacts N cm yinf ∧
      ∀ K ⊆ N, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K,
        IsBallCentre (fun y => F k (z, y)) (yinf z₀) R (cm k z)

/-- The limit energy `½ ∑ λ_i (q) d∞²(q.1, y, q.2)`. -/
def branchLimitEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    [Fintype ι] (Ω : Set (ℝ × E)) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (lam : ι → ℝ × E → ℝ)
    (u : (ℝ × E) × E) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, lam i u.1 * coordDistSq Ω Ginf u.1.1 u.2 u.1.2

/-- **Child A3: convergence of the energies.** With the data of A1 at `q₀ ∈ V`, there is
`δ > 0` with `B(q₀, δ) ⊆ V` such that on `W = B(q₀, δ) × B(q₀.2, δ)` the limit energy is
`C^∞`, the energies are eventually `C^∞`, and they converge in `C^∞` on compacta.

True (checked by hand): `E_k (q, y) = ½ ∑ λ_i (q) d_k²(q.1, y, τ_i k q)` (definitionally), and
`τ_i k → Prod.snd` uniformly near `q₀`, so `(q.1, y, τ_i k q)` lies in the box for large `k`;
compose the convergences (`MapCInfConvergenceOnCompacts.comp`, `mapCInfConvergence_prodMk`,
`mapCInfConvergence_pi`), after replacing the finitely many early terms by their limits. -/
theorem branchEnergyConv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set (ℝ × E)}
    {G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    {ι : Type} [Fintype ι] {V : Set (ℝ × E)} {τ : ι → ℕ → ℝ × E → E}
    {lam : ι → ℝ × E → ℝ} (hV : IsOpen V)
    (hτs : ∀ i, ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ i k) q)
    (hτc : ∀ i, MapCInfConvergenceOnCompacts V (τ i) Prod.snd)
    (hlam : ∀ i, ContDiffOn ℝ ∞ (lam i) V) {q₀ : ℝ × E} (hq₀ : q₀ ∈ V) {r : ℝ} (hr : 0 < r)
    (hDk : ∀ᶠ k in atTop, ContDiffOn ℝ ∞
      (fun z : ℝ × E × E => coordDistSq Ω (G k) z.1 z.2.1 z.2.2) (distBox q₀ r))
    (hDinf : ContDiffOn ℝ ∞ (fun z : ℝ × E × E => coordDistSq Ω Ginf z.1 z.2.1 z.2.2)
      (distBox q₀ r))
    (hDconv : MapCInfConvergenceOnCompacts (distBox q₀ r)
      (fun k (z : ℝ × E × E) => coordDistSq Ω (G k) z.1 z.2.1 z.2.2)
      (fun z : ℝ × E × E => coordDistSq Ω Ginf z.1 z.2.1 z.2.2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ Metric.ball q₀ δ ⊆ V ∧
      ContDiffOn ℝ ∞ (branchLimitEnergy Ω Ginf lam) (Metric.ball q₀ δ ×ˢ Metric.ball q₀.2 δ) ∧
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E => g2Energy Ω G lam τ k u.1 u.2)
        (Metric.ball q₀ δ ×ˢ Metric.ball q₀.2 δ)) ∧
      MapCInfConvergenceOnCompacts (Metric.ball q₀ δ ×ˢ Metric.ball q₀.2 δ)
        (fun k (u : (ℝ × E) × E) => g2Energy Ω G lam τ k u.1 u.2)
        (branchLimitEnergy Ω Ginf lam) := by
  classical
  obtain ⟨ρ₀, hρ₀, hρ₀V⟩ := Metric.isOpen_iff.1 hV q₀ hq₀
  set δ := min (ρ₀ / 3) (r / 3) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδρ : δ ≤ ρ₀ / 3 := min_le_left _ _
  have hδr : δ ≤ r / 3 := min_le_right _ _
  set K' := Metric.closedBall q₀ (2 * δ) with hK'def
  have hK'V : K' ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hρ₀V
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hBK' : Metric.ball q₀ δ ⊆ K' :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hBV : Metric.ball q₀ δ ⊆ V := hBK'.trans hK'V
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    ((hDk.and (eventually_all.2 fun i => hτs i K' hK'V hK')).and
      (eventually_all.2 fun i => eventually_dist_lt_of_mapCInf (hτc i) hK' hK'V hδ))
  set D : ℕ → ℝ × E × E → ℝ := fun k z => coordDistSq Ω (G k) z.1 z.2.1 z.2.2 with hD
  set Dinf : ℝ × E × E → ℝ := fun z => coordDistSq Ω Ginf z.1 z.2.1 z.2.2 with hDinfdef
  set τ' : ι → ℕ → ℝ × E → E := fun i k => if k₀ ≤ k then τ i k else Prod.snd with hτ'
  set D' : ℕ → ℝ × E × E → ℝ := fun k => if k₀ ≤ k then D k else Dinf with hD'
  have hboxo : IsOpen (distBox q₀ r) :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hτ'c : ∀ i k, ContDiffOn ℝ ∞ (τ' i k) (Metric.ball q₀ δ) := by
    intro i k
    by_cases hk : k₀ ≤ k
    · simp only [τ', hk, ↓reduceIte]
      exact fun q hq => ((hk₀ k hk).1.2 i q (hBK' hq)).contDiffWithinAt
    · simp only [τ', hk, ↓reduceIte]
      exact contDiffOn_snd
  have hτ'd : ∀ i k, ∀ q ∈ Metric.ball q₀ δ, dist (τ' i k q) q.2 < δ := by
    intro i k q hq
    by_cases hk : k₀ ≤ k
    · simp only [τ', hk, ↓reduceIte]
      exact (hk₀ k hk).2 i q (hBK' hq)
    · simp only [τ', hk, ↓reduceIte, dist_self]
      exact hδ
  have hD'c : ∀ k, ContDiffOn ℝ ∞ (D' k) (distBox q₀ r) := by
    intro k
    by_cases hk : k₀ ≤ k
    · simp only [D', hk, ↓reduceIte]
      exact (hk₀ k hk).1.1
    · simp only [D', hk, ↓reduceIte]
      exact hDinf
  have hτ'conv : ∀ i, MapCInfConvergenceOnCompacts (Metric.ball q₀ δ) (τ' i) Prod.snd := by
    intro i
    have h : MapCInfConvergenceOnCompacts (Metric.ball q₀ δ) (τ i) Prod.snd :=
      fun K hK hKU => hτc i K hK (hKU.trans hBV)
    exact h.congr_eventually Metric.isOpen_ball
      (eventually_atTop.2 ⟨k₀, fun k hk q _ => by simp only [τ', hk, ↓reduceIte]⟩)
      (fun _ _ => rfl)
  have hD'conv : MapCInfConvergenceOnCompacts (distBox q₀ r) D' Dinf :=
    hDconv.congr_eventually hboxo
      (eventually_atTop.2 ⟨k₀, fun k hk z _ => by simp only [D', hk, ↓reduceIte]⟩)
      (fun _ _ => rfl)
  set W : Set ((ℝ × E) × E) := Metric.ball q₀ δ ×ˢ Metric.ball q₀.2 δ with hW
  have hWo : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hfst : ∀ u ∈ W, dist u.1.1 q₀.1 < δ ∧ dist u.1.2 q₀.2 < δ := by
    intro u hu
    have h := Metric.mem_ball.1 hu.1
    rw [Prod.dist_eq] at h
    exact ⟨(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩
  have hmap : ∀ i k, MapsTo (fun u : (ℝ × E) × E => (u.1.1, u.2, τ' i k u.1)) W
      (distBox q₀ r) := by
    intro i k u hu
    have h1 := hfst u hu
    have h2 : dist u.2 q₀.2 < δ := hu.2
    have h3 := hτ'd i k u.1 hu.1
    have h4 := dist_triangle (τ' i k u.1) u.1.2 q₀.2
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Metric.mem_ball] <;> linarith
  have hmapinf : MapsTo (fun u : (ℝ × E) × E => (u.1.1, u.2, u.1.2)) W (distBox q₀ r) := by
    intro u hu
    have h1 := hfst u hu
    have h2 : dist u.2 q₀.2 < δ := hu.2
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Metric.mem_ball] <;> linarith
  have hlamW : ∀ i, ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E => lam i u.1) W := fun i =>
    (hlam i).comp contDiff_fst.contDiffOn (fun u hu => hBV hu.1)
  have hBpt : ∀ i k, ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E => (u.1.1, u.2, τ' i k u.1)) W :=
    fun i k => contDiff_fst.fst.contDiffOn.prodMk (contDiffOn_snd.prodMk
      ((hτ'c i k).comp contDiffOn_fst (fun u hu => hu.1)))
  have hBptinf : ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E => (u.1.1, u.2, u.1.2)) W :=
    (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
  have hDterm : ∀ i k, ContDiffOn ℝ ∞
      (fun u : (ℝ × E) × E => D' k (u.1.1, u.2, τ' i k u.1)) W :=
    fun i k => (hD'c k).comp (hBpt i k) (hmap i k)
  have hDterminf : ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E => Dinf (u.1.1, u.2, u.1.2)) W :=
    hDinf.comp hBptinf hmapinf
  have hBptconv : ∀ i, MapCInfConvergenceOnCompacts W
      (fun k (u : (ℝ × E) × E) => (u.1.1, u.2, τ' i k u.1))
      (fun u : (ℝ × E) × E => (u.1.1, u.2, u.1.2)) := by
    intro i
    have h3 : MapCInfConvergenceOnCompacts W (fun k (u : (ℝ × E) × E) => τ' i k u.1)
        (fun u : (ℝ × E) × E => u.1.2) :=
      (hτ'conv i).precomp hWo Metric.isOpen_ball contDiffOn_fst (fun u hu => hu.1) (hτ'c i)
        contDiffOn_snd
    refine mapCInfConvergence_prodMk hWo (mapCInfConvergence_const _)
      (mapCInfConvergence_prodMk hWo (mapCInfConvergence_const _) h3
        (fun _ => contDiffOn_snd) contDiffOn_snd
        (fun k => (hτ'c i k).comp contDiffOn_fst (fun u hu => hu.1))
        contDiff_fst.snd.contDiffOn)
      (fun _ => contDiff_fst.fst.contDiffOn) contDiff_fst.fst.contDiffOn
      (fun k => contDiffOn_snd.prodMk ((hτ'c i k).comp contDiffOn_fst (fun u hu => hu.1)))
      (contDiff_snd.prodMk contDiff_fst.snd).contDiffOn
  have hDtermconv : ∀ i, MapCInfConvergenceOnCompacts W
      (fun k (u : (ℝ × E) × E) => D' k (u.1.1, u.2, τ' i k u.1))
      (fun u : (ℝ × E) × E => Dinf (u.1.1, u.2, u.1.2)) := fun i =>
    (hBptconv i).comp_of_finiteDimensional hWo hboxo hD'conv (hBpt i) hBptinf hD'c hDinf
      hmapinf (hmap i)
  set Aen : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => (1 / 2 : ℝ) * ∑ i, p.1 i * p.2 i with hAen
  have hAenc : ContDiff ℝ ∞ Aen := by
    refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
  have hlamv : ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E => fun i => lam i u.1) W :=
    contDiffOn_pi.2 hlamW
  have hBvc : ∀ k, ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E =>
      ((fun i => lam i u.1), fun i => D' k (u.1.1, u.2, τ' i k u.1))) W :=
    fun k => hlamv.prodMk (contDiffOn_pi.2 fun i => hDterm i k)
  have hBvinfc : ContDiffOn ℝ ∞ (fun u : (ℝ × E) × E =>
      ((fun i => lam i u.1), fun i => Dinf (u.1.1, u.2, u.1.2))) W :=
    hlamv.prodMk (contDiffOn_pi.2 fun (_ : ι) => hDterminf)
  have hBvconv : MapCInfConvergenceOnCompacts W
      (fun k (u : (ℝ × E) × E) => ((fun i => lam i u.1), fun i => D' k (u.1.1, u.2, τ' i k u.1)))
      (fun u : (ℝ × E) × E => ((fun i => lam i u.1), fun i => Dinf (u.1.1, u.2, u.1.2))) :=
    mapCInfConvergence_prodMk hWo (mapCInfConvergence_const _)
      (mapCInfConvergence_pi (ι := ι) hWo hDtermconv (fun i k => hDterm i k)
        (fun (_ : ι) => hDterminf))
      (fun _ => hlamv) hlamv (fun k => contDiffOn_pi.2 fun i => hDterm i k)
      (contDiffOn_pi.2 fun (_ : ι) => hDterminf)
  have hfin := hBvconv.comp_of_finiteDimensional hWo isOpen_univ
    (mapCInfConvergence_const Aen) hBvc hBvinfc (fun _ => hAenc.contDiffOn) hAenc.contDiffOn
    (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  have heq : ∀ k, k₀ ≤ k → ∀ u : (ℝ × E) × E, g2Energy Ω G lam τ k u.1 u.2 =
      Aen ((fun i => lam i u.1), fun i => D' k (u.1.1, u.2, τ' i k u.1)) := by
    intro k hk u
    simp only [g2Energy, coordCenterEnergy, finsum_eq_sum_of_fintype, Aen, D', τ', D, hk,
      ↓reduceIte, coordDistSq]
  have hlim : ∀ u : (ℝ × E) × E, branchLimitEnergy Ω Ginf lam u =
      Aen ((fun i => lam i u.1), fun i => Dinf (u.1.1, u.2, u.1.2)) := fun u => rfl
  refine ⟨δ, hδ, by linarith, hBV, ?_, ?_, ?_⟩
  · exact (hAenc.comp_contDiffOn hBvinfc).congr fun u _ => hlim u
  · exact eventually_atTop.2 ⟨k₀, fun k hk =>
      (hAenc.comp_contDiffOn (hBvc k)).congr fun u _ => heq k hk u⟩
  · exact hfin.congr_eventually hWo
      (eventually_atTop.2 ⟨k₀, fun k hk u _ => heq k hk u⟩) fun u _ => hlim u

/-- **Child A from A1, A2 and A3.** -/
theorem g2LocalBranch_of_children (h1 : G2DistSqConvStatement) (h2 : ConvArgminStatement) :
    G2LocalBranchStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv ι _ V τ lam hV hVΩ hτs hτc hlam hlam0 hsum q₀ hq₀
  obtain ⟨r, hr, hbox, hDk, hDinf, hDconv, hHess⟩ :=
    h1 E Ω hΩ G Ginf hGinf hGs hconv q₀ (hVΩ hq₀)
  obtain ⟨δ, hδ, hδr, hδV, hFinf, hFk, hFconv⟩ :=
    branchEnergyConv hV hτs hτc hlam hq₀ hr hDk hDinf hDconv
  set W : Set ((ℝ × E) × E) := Metric.ball q₀ δ ×ˢ Metric.ball q₀.2 δ with hW
  have hWo : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hq₀W : (q₀, q₀.2) ∈ W := ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩
  -- the limit energy is `½ d∞²(q.1, ·, q.2)` on `V`
  have hFeq : ∀ q ∈ V, (fun y => branchLimitEnergy Ω Ginf lam (q, y)) =
      fun y => (1 / 2 : ℝ) * coordDistSq Ω Ginf q.1 y q.2 := by
    intro q hq
    funext y
    simp only [branchLimitEnergy]
    rw [← Finset.sum_mul, hsum q hq, one_mul]
  -- critical points
  have hcrit : ∀ᶠ z in 𝓝 q₀, fderiv ℝ (fun y => branchLimitEnergy Ω Ginf lam (z, y)) z.2 = 0 := by
    filter_upwards [hV.mem_nhds hq₀] with z hz
    rw [hFeq z hz]
    refine IsLocalMin.fderiv_eq_zero (IsMinOn.isLocalMin (s := univ) ?_ univ_mem)
    refine isMinOn_univ_iff.2 fun y => ?_
    have h0 : coordDistSq Ω Ginf z.1 z.2 z.2 = 0 := by
      simp only [coordDistSq]
      rw [coordEDist_self _ _ (show z.2 ∈ {x | (z.1, x) ∈ Ω} from hVΩ hz)]
      simp
    rw [h0, mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  -- the Hessian at `(q₀, q₀.2)` is `Ginf q₀`
  have hpos : ∀ v : E, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ fun y => branchLimitEnergy Ω Ginf lam (q₀, y)) q₀.2 v v := by
    intro v hv
    rw [hFeq q₀ hq₀]
    set f : E → ℝ := fun y => coordDistSq Ω Ginf q₀.1 y q₀.2 with hf
    have hfc : ∀ y ∈ Metric.ball q₀.2 r, ContDiffAt ℝ ∞ f y := by
      intro y hy
      have hmem : (q₀.1, y, q₀.2) ∈ distBox q₀ r :=
        ⟨Metric.mem_ball_self hr, hy, Metric.mem_ball_self hr⟩
      have hopen : IsOpen (distBox q₀ r) :=
        Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
      exact (hDinf.contDiffAt (hopen.mem_nhds hmem)).comp y
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    have hev : fderiv ℝ (fun y => (1 / 2 : ℝ) * f y) =ᶠ[𝓝 q₀.2]
        fun y => (1 / 2 : ℝ) • fderiv ℝ f y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with y hy
      exact fderiv_const_mul ((hfc y hy).differentiableAt (by simp)) _
    have hd2 : DifferentiableAt ℝ (fderiv ℝ f) q₀.2 :=
      ((hfc q₀.2 (Metric.mem_ball_self hr)).fderiv_right (m := 1) (by simp)).differentiableAt
        (by simp)
    rw [hev.fderiv_eq, fderiv_fun_const_smul hd2,
      hHess q₀.1 (Metric.mem_ball_self hr) q₀.2 (Metric.mem_ball_self hr)]
    simp only [smul_apply, smul_eq_mul, Prod.mk.eta]
    have := hGinf.2.2 q₀ (hVΩ hq₀) v hv
    linarith
  obtain ⟨R, hR, N, hN, hq₀N, cm, hcms, hcmc, hcmb⟩ :=
    h2 (ℝ × E) E W hWo (fun k u => g2Energy Ω G lam τ k u.1 u.2)
      (branchLimitEnergy Ω Ginf lam) Prod.snd q₀ hq₀W hFinf hFk hFconv contDiff_snd hcrit hpos
  refine ⟨R, hR, N ∩ Metric.ball q₀ δ, hN.inter Metric.isOpen_ball,
    ⟨hq₀N, Metric.mem_ball_self hδ⟩, inter_subset_right.trans hδV, cm,
    fun K hK hKc => hcms K (hK.trans inter_subset_left) hKc,
    fun K hKc hK => hcmc K hKc (hK.trans inter_subset_left),
    fun K hK hKc => hcmb K (hK.trans inter_subset_left) hKc⟩

end RicciFlow.Analysis.Manifold
