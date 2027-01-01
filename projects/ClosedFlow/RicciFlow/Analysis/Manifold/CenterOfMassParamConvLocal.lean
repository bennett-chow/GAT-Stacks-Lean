/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamConv

/-! # The local G2 statement over two children

`paramCenterOfMassConvLocal_of_children` proves `ParamCenterOfMassConvLocalStatement` from two
named children, which are the real steps of its proof.

* `G2LocalBranchStatement` (the uniform branch on one fixed ball). Near `q₀ ∈ V` there are a
  radius `R` and maps `cm k`, eventually smooth and converging to `Prod.snd` in `C^∞`, which for
  large `k` are the unique minimisers of the energy on the fixed ball `B(q₀.2, R)`. This is G1
  uniformly in `k`: a `k`-parametrised implicit function theorem for the critical-point
  equation, whose limit solution is `Prod.snd`.
* `G2FarEnergyStatement` (far energy bound). For large `k`, a point `y` of a slice ball in a
  compact `L ⊆ Ω` with `|y - q.2| ≥ η` has larger energy than `q.2`: the energy at `q.2` is
  `o(1)`, and at `y` it is `≥ c η'² / 2` for some `η' > 0`.

The glue (proved here) shrinks the neighbourhood so that `|q.2 - q₀.2| < R / 2`. Then a
minimiser on `B(q.2, r)` cannot lie outside `B(q₀.2, R)` (it would be `≥ R / 2` from `q.2`), and
inside it is the fixed-ball centre; conversely `cm k q ∈ B(q.2, r)` by `C⁰` convergence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

/-- **Child A: the uniform branch on one fixed ball.** Under the hypotheses of
`ParamCenterOfMassConvLocalStatement`, each `q₀ ∈ V` has a radius `R > 0`, an open
neighbourhood `U ⊆ V` and maps `cm k`, eventually `C^∞` on compacta of `U` and converging to
`Prod.snd` in `C^∞` on compacta of `U`, such that on each compact `K ⊆ U`, for large `k`,
`cm k q` is the unique minimiser of the energy on the fixed ball `B(q₀.2, R)`.

True (checked by hand): take `R` below the uniform convexity radius of `Ginf` near `q₀` and `U`
small. For large `k`, `G k` is a metric near the slice balls, the squared distances
`d_k(y, p)²` are smooth on `B(q₀.2, R)²` and converge in `C^∞` to those of `Ginf` (the
geodesic ODE depends smoothly on its coefficients), so the energies are uniformly strictly
convex on the ball, and the boundary energy exceeds the energy at `q.2`, which is `o(1)`. The
critical-point equation `∂_y E_k(q, y) = 0` converges in `C^∞` to the limit equation, whose
solution is `y = q.2` (`τ∞ = Prod.snd`, `∑ λ = 1`) with invertible `y`-derivative `Ginf q`; the
implicit solutions then converge in `C^∞`. -/
def G2LocalBranchStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    ∀ (ι : Type) [Fintype ι] (V : Set (ℝ × E)) (τ : ι → ℕ → ℝ × E → E)
      (lam : ι → ℝ × E → ℝ), IsOpen V → V ⊆ Ω →
    (∀ i, ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ i k) q) →
    (∀ i, MapCInfConvergenceOnCompacts V (τ i) Prod.snd) →
    (∀ i, ContDiffOn ℝ ∞ (lam i) V) → (∀ i, ∀ q ∈ V, 0 ≤ lam i q) →
    (∀ q ∈ V, ∑ i, lam i q = 1) →
    ∀ q₀ ∈ V, ∃ R : ℝ, 0 < R ∧ ∃ U : Set (ℝ × E), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ V ∧
      ∃ cm : ℕ → ℝ × E → E,
      (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (cm k) q) ∧
      MapCInfConvergenceOnCompacts U cm Prod.snd ∧
      ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K,
        IsBallCentre (g2Energy Ω G lam τ k q) q₀.2 R (cm k q)

/-- **Child B: the far energy bound.** Under the hypotheses of
`ParamCenterOfMassConvLocalStatement`, let `K ⊆ V` and `L ⊆ Ω` be compact and `a, η > 0`. For
large `k`, every `q ∈ K`, every `r ≥ a` whose closed slice ball lies in `L`, and every `y` of
the open slice ball with `η ≤ |y - q.2|`, the energy at `y` exceeds the energy at `q.2`.

True (checked by hand): eventually `|τ i k q - q.2| < min a η / 2` on `K`, and on `L` and on a
compact thickening `K'` of the slices of `K` in `Ω`, `c|v|² ≤ G k ≤ C|v|²` (`C⁰` convergence to
the positive `Ginf`). The segment from `τ i k q` to `q.2` lies in the slice ball, so the energy
at `q.2` is `≤ C max_i |τ i k q - q.2|² / 2 → 0`. The segment from `τ i k q` to `y` also lies in
it, so `d_k(y, τ i k q) < ⊤`, and any path from `τ i k q` to `y` must leave
`B(τ i k q, η')` (`η' = min (η/2) δ`, with `δ` the thickening width), where `G k ≥ c`, so
`d_k(y, τ i k q) ≥ √c η'`; with `∑ λ = 1` the energy at `y` is `≥ c η'² / 2`. -/
def G2FarEnergyStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    ∀ (ι : Type) [Fintype ι] (V : Set (ℝ × E)) (τ : ι → ℕ → ℝ × E → E)
      (lam : ι → ℝ × E → ℝ), IsOpen V → V ⊆ Ω →
    (∀ i, ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ i k) q) →
    (∀ i, MapCInfConvergenceOnCompacts V (τ i) Prod.snd) →
    (∀ i, ContDiffOn ℝ ∞ (lam i) V) → (∀ i, ∀ q ∈ V, 0 ≤ lam i q) →
    (∀ q ∈ V, ∑ i, lam i q = 1) →
    ∀ K ⊆ V, IsCompact K → ∀ L ⊆ Ω, IsCompact L → ∀ a η : ℝ, 0 < a → 0 < η →
      ∀ᶠ k in atTop, ∀ q ∈ K, ∀ r : ℝ, a ≤ r → {q.1} ×ˢ Metric.closedBall q.2 r ⊆ L →
        ∀ y ∈ Metric.ball q.2 r, η ≤ dist y q.2 →
          g2Energy Ω G lam τ k q q.2 < g2Energy Ω G lam τ k q y

/-- `C⁰` convergence from `C^∞` convergence: eventually `|cm k q - q.2| < ε` on `K`. -/
theorem eventually_dist_lt_of_mapCInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {cm : ℕ → ℝ × E → E} (h : MapCInfConvergenceOnCompacts U cm Prod.snd)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ q ∈ K, dist (cm k q) q.2 < ε := by
  obtain ⟨k0, hk0⟩ := h K hK hKU 0 (ε / 2) (half_pos hε)
  refine eventually_atTop.2 ⟨k0, fun k hk q hq => ?_⟩
  have h0 := hk0 k hk 0 le_rfl q hq
  simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
  rw [dist_eq_norm]
  linarith

/-- **The local G2 statement from its two children.** -/
theorem paramCenterOfMassConvLocal_of_children (hA : G2LocalBranchStatement)
    (hB : G2FarEnergyStatement) : ParamCenterOfMassConvLocalStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv ι _ V τ lam hV hVΩ hτs hτc hlam hlam0 hsum q₀ hq₀
  obtain ⟨R, hR, U, hU, hq₀U, hUV, cm, hcms, hcmc, hcmb⟩ :=
    hA E Ω hΩ G Ginf hGinf hGs hconv ι V τ lam hV hVΩ hτs hτc hlam hlam0 hsum q₀ hq₀
  have hR2 : 0 < R / 2 := half_pos hR
  set U' : Set (ℝ × E) := U ∩ {q | dist q.2 q₀.2 < R / 2} with hU'
  have hU'U : U' ⊆ U := inter_subset_left
  have hU'o : IsOpen U' :=
    hU.inter (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
  refine ⟨U', hU'o, ⟨hq₀U, by simpa using hR2⟩, hU'U.trans hUV, cm,
    fun K hK hKc => hcms K (hK.trans hU'U) hKc,
    fun K hKc hK => hcmc K hKc (hK.trans hU'U), ?_⟩
  intro K hKU' hK L hLΩ hL a ha
  have hKU := hKU'.trans hU'U
  filter_upwards [hcmb K hKU hK,
    hB E Ω hΩ G Ginf hGinf hGs hconv ι V τ lam hV hVΩ hτs hτc hlam hlam0 hsum K
      (hKU.trans hUV) hK L hLΩ hL a (R / 2) ha hR2,
    eventually_dist_lt_of_mapCInf hcmc hK hKU ha] with k hkb hkf hkd q hq r har hrL
  have hqR : dist q.2 q₀.2 < R / 2 := (hKU' hq).2
  have hctr := hkb q hq
  set f := g2Energy Ω G lam τ k q with hf
  have hfmin : IsMinOn f (Metric.ball q₀.2 R) (cm k q) := (hctr.2 _ hctr.1).2 rfl
  have hq2R : q.2 ∈ Metric.ball q₀.2 R := by
    rw [Metric.mem_ball]; linarith
  have hcm_le : f (cm k q) ≤ f q.2 := isMinOn_iff.1 hfmin _ hq2R
  have hr : 0 < r := ha.trans_le har
  have hq2r : q.2 ∈ Metric.ball q.2 r := Metric.mem_ball_self hr
  have hcmr : cm k q ∈ Metric.ball q.2 r := by
    rw [Metric.mem_ball]; exact (hkd q hq).trans_le har
  -- a point of `B(q.2, r)` outside `B(q₀.2, R)` has energy above `f q.2`
  have hfar : ∀ z ∈ Metric.ball q.2 r, z ∉ Metric.ball q₀.2 R → f q.2 < f z := by
    intro z hz hzR
    refine hkf q hq r har hrL z hz ?_
    rw [Metric.mem_ball, not_lt] at hzR
    have htri := dist_triangle z q.2 q₀.2
    linarith
  refine ⟨hcmr, fun y hy => ⟨fun hmin => ?_, fun he => ?_⟩⟩
  · have hyR : y ∈ Metric.ball q₀.2 R := by
      by_contra hyR
      have h1 := hfar y hy hyR
      have h2 : f y ≤ f q.2 := isMinOn_iff.1 hmin _ hq2r
      linarith
    refine (hctr.2 y hyR).1 (isMinOn_iff.2 fun z hz => ?_)
    exact (isMinOn_iff.1 hmin _ hcmr).trans (isMinOn_iff.1 hfmin z hz)
  · rw [he]
    refine isMinOn_iff.2 fun z hz => ?_
    by_cases hzR : z ∈ Metric.ball q₀.2 R
    · exact isMinOn_iff.1 hfmin z hzR
    · exact hcm_le.trans (hfar z hz hzR).le

end RicciFlow.Analysis.Manifold
