/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Basic

/-! # Parametrised Riemannian centre of mass in a Euclidean chart (frozen statements)

Hamilton 1995, *A compactness property for solutions of the Ricci flow*, §4 (centre of mass of
nearby maps); Karcher 1977, *Riemannian center of mass and mollifier smoothing*. Used by the
centre-of-mass gluing `LimitRowGlueCenterStatement` (Bamler II, arXiv v2, Theorem 9.31).

The DG centre of mass (`Geometry/CenterOfMass/Basic.lean`,
`Compactness/CheegerGromov/CenterOfMass/`) is for one fixed complete metric on a manifold. Here
the metric is a coordinate family, and two statements are frozen, not proved.

* `ParamCenterOfMassSmoothStatement` (**G1**): for a smooth family `G (s, x)` of coordinate
  metrics on an open `Ω ⊆ P × E`, the weighted centre of mass near `q₀ = (s₀, x₀)` is the unique
  minimiser of `coordCenterEnergy` on a coordinate ball `B(x₀, R)`, as soon as the active
  points lie in `B(x₀, ρ)`. It is `x` at the diagonal, and `C^∞` in (parameter, points, weights)
  at every point with all points in `B(x₀, ρ)` and weights in the simplex.
* `ParamCenterOfMassConvergenceStatement` (**G2**): for slice metrics `G k (t, ·) → G∞ (t, ·)`
  in `C^∞` on compacta of `Ω ⊆ ℝ × E`, point maps `τ β k → Prod.snd` in `C^∞` on compacta of
  `W β`, and fixed smooth weights `lam β`, the slice-wise centre of mass `Θ k` is eventually
  characterised and smooth on each compact `K ⊆ S`, and `Θ k → Prod.snd` in `C^∞` on compacta.

*Representation.* A metric is `G : X → E →L[ℝ] E →L[ℝ] ℝ`, the type of
`SmoothRiemannianMetric.inner`, and `MapCInfConvergenceOnCompacts` applies to it as it stands.
`coordEDist U g` is the `edistOf_iInf` formula of `riemannianEDistOf`, restricted to paths in
`U` (`coordEDist_univ`). `coordCenterEnergy` is DG's `centerEnergy` formula, with `∑ᶠ` so that a
countable locally finite family is allowed. A term of weight `0` vanishes whatever its point
is, as with DG's `activeFill` (`energy_activeFill`). So no active-fill map is needed, and points
are constrained only where their weight is nonzero.

*Refuter note (checked by hand, not by machine).*
1. A coordinate ball need not be geodesically convex. So the points lie in `B(x₀, ρ)`, and
   the minimiser is sought in a larger `B(x₀, R)`. If `c|v|² ≤ G ≤ C|v|²` near `q₀`, then
   `E(y) ≤ E(x₀)` forces `|y - x₀| ≤ (1 + C/c) ρ`. With `ρ ≪ R ≪` the convexity radius, the
   minimiser is interior and unique (strict geodesic convexity, as in `exists_unique_min`).
   Both radii are existential, and uniform for `s` near `s₀`.
2. Weights may vanish. The characterisation constrains only active points, which is
   `centerEnergy_congr`. The smoothness clause asks all points to lie in `B(x₀, ρ)`. In G2
   The relative support condition `Ω ∩ closure (Ω ∩ support (lam β)) ⊆ W β` (the closure in
   `Ω`, not the ambient `tsupport`, as in Lane A's partition of unity) gives a smooth `τ β k`
   near every point of `Ω` where `lam β` is not locally `0`.
3. Diagonal: the energy is `≥ 0` and vanishes at `x`, so the unique minimiser is `x`.
4. Off the simplex, `cm` is the implicit-function branch of `∑ wᵢ exp_y⁻¹ pᵢ = 0`. Its
   `y`-derivative at the diagonal is `-(∑ wᵢ) id`, so the branch is unique and smooth for weights
   near the simplex. This is why `ContDiffAt` (not `ContDiffOn` the simplex) is true.
5. Distances use paths in the slice `{x | (s, x) ∈ Ω}`. Paths leaving a ball where
   `G ≥ c|v|²` are long, so for close points the distance is local. Hence it does not matter
   that `G k` is only eventually a metric on compacta in G2: positivity there follows from the
   `C⁰` convergence to `G∞`, and symmetry is not needed, since only `G q v v` enters.
6. Nothing concluded is assumed. G2 assumes smoothness of `G k` and `τ β k` (its convergence
   field would hold vacuously for junk derivatives), never of `Θ k`, and `Θ k` is pinned down
   by the characterisation.
7. Non-vacuity: the hypotheses hold for the flat metric on `ℝ`, one weight `1` and
   `τ = Prod.snd` (`convergence_hypotheses_flat`). The conclusions are not proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

section Defs

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `G` is a Riemannian metric in coordinates on `Ω`: `C^∞` on `Ω`, symmetric and positive
definite at every point of `Ω`. -/
def IsCoordMetricOn (Ω : Set X) (G : X → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ContDiffOn ℝ ∞ G Ω ∧ (∀ q ∈ Ω, ∀ v w : E, G q v w = G q w v) ∧
    ∀ q ∈ Ω, ∀ v : E, v ≠ 0 → 0 < G q v v

/-- The length distance of a coordinate metric `g` on `U ⊆ E`: the infimum of the `g`-lengths of
`C¹` paths from `x` to `y` that stay in `U` (`⊤` if there is none). It is the `edistOf_iInf`
formula of `riemannianEDistOf`, with the paths confined to `U`. -/
def coordEDist (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : ℝ≥0∞ :=
  ⨅ (γ : Path x y) (_ : CMDiff 1 γ) (_ : ∀ t, γ t ∈ U),
    ∫⁻ t, ENNReal.ofReal (Real.sqrt (g (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1)))

/-- The weighted energy `y ↦ ½ ∑ᶠ i, wᵢ d(y, pᵢ)²` for the distance `coordEDist U g` (DG's
`centerEnergy`, with a finite sum `∑ᶠ`). A term of weight `0` vanishes whatever `pᵢ` is. -/
def coordCenterEnergy {ι : Type*} (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (w : ι → ℝ)
    (p : ι → E) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ᶠ i, w i * (coordEDist U g y (p i)).toReal ^ 2

end Defs

/-- **(G1) Parametrised centre of mass, local and smooth.** Let `G` be a `C^∞` family of
coordinate metrics on an open `Ω ⊆ P × E`, and `q₀ = (s₀, x₀) ∈ Ω`. There are radii
`0 < ρ ≤ R` and a map `cm` with three properties.
* For `s ∈ B(s₀, ρ)`, weights in the simplex and active points in `B(x₀, ρ)`, `cm (s, p, w)` is
  the unique minimiser on `B(x₀, R)` of the energy of `G (s, ·)` on the slice of `Ω`.
* It is `x` at the diagonal.
* It is `C^∞` in `(s, p, w)` at every point with all points in `B(x₀, ρ)` and `w` in the
  simplex.

True by the implicit function theorem for `∑ wᵢ exp_y⁻¹ pᵢ = 0`, uniformly in `s`; see the
refuter note in the module docstring. -/
def ParamCenterOfMassSmoothStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ (ι : Type) [Fintype ι], ∀ q₀ ∈ Ω,
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ ≤ R ∧ Metric.ball q₀.1 R ×ˢ Metric.ball q₀.2 R ⊆ Ω ∧
    ∃ cm : P × (ι → E) × (ι → ℝ) → E,
      (∀ s ∈ Metric.ball q₀.1 ρ, ∀ (p : ι → E) (w : ι → ℝ), (∀ i, 0 ≤ w i) →
        ∑ i, w i = 1 → (∀ i, w i ≠ 0 → p i ∈ Metric.ball q₀.2 ρ) →
        cm (s, p, w) ∈ Metric.ball q₀.2 R ∧ ∀ y ∈ Metric.ball q₀.2 R,
          (IsMinOn (coordCenterEnergy {x | (s, x) ∈ Ω} (fun x => G (s, x)) w p)
            (Metric.ball q₀.2 R) y ↔ y = cm (s, p, w))) ∧
      (∀ s ∈ Metric.ball q₀.1 ρ, ∀ x ∈ Metric.ball q₀.2 ρ, ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        ∑ i, w i = 1 → cm (s, fun _ => x, w) = x) ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p : ι → E, (∀ i, p i ∈ Metric.ball q₀.2 ρ) →
        ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ContDiffAt ℝ ∞ cm (s, p, w)

/-- **(G2) `C^∞` convergence of the slice-wise centre of mass.** Work on an open chart region
`Ω ⊆ ℝ × E` of `(t, x)`. The hypotheses are these.
* `G∞` is a coordinate metric on `Ω`. The `G k` are eventually `C^∞` on each compact subset of
  `Ω`, and `G k → G∞` in `C^∞` on compacta.
* Point maps `τ β k` (the spatial part of time-preserving maps), for `β` in a countable `ι`, are
  eventually `C^∞` on each compact subset of an open `W β ⊆ Ω`, and `τ β k → Prod.snd` in `C^∞`
  on compacta of `W β`. No global domain is assumed.
* Fixed `C^∞` weights `lam β ≥ 0` on `Ω`. The closure in `Ω` of `{lam β ≠ 0} ∩ Ω` lies in
  `W β`, the supports are locally finite at points of `Ω`, and `∑ᶠ β, lam β = 1` on an open
  `S ⊆ Ω`. All three are relative to `Ω`; nothing is assumed outside `Ω`.

Then there are maps `Θ k` with three properties.
* On each compact `K ⊆ S`, for some radius `r` and all large `k`, `Θ k (t, x)` is the unique
  minimiser on `B(x, r)` of the energy of `(τ β k (t, x), lam β (t, x))` for `G k (t, ·)`.
* Each `Θ k` is eventually `C^∞` at the points of `K`.
* `Θ k → Prod.snd` in `C^∞` on compacta of `S`.

True by a uniform version of G1 at the limit, whose centre of mass at the diagonal is the
identity; see the refuter note in the module docstring. -/
def ParamCenterOfMassConvergenceStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    ∀ (ι : Type) [Countable ι] (W : ι → Set (ℝ × E)) (τ : ι → ℕ → ℝ × E → E)
      (lam : ι → ℝ × E → ℝ),
    (∀ β, IsOpen (W β) ∧ W β ⊆ Ω) →
    (∀ β, ∀ K ⊆ W β, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ β k) q) →
    (∀ β, MapCInfConvergenceOnCompacts (W β) (τ β) Prod.snd) →
    (∀ β, ContDiffOn ℝ ∞ (lam β) Ω) → (∀ β, ∀ q ∈ Ω, 0 ≤ lam β q) →
    (∀ β, Ω ∩ closure (Ω ∩ Function.support (lam β)) ⊆ W β) →
    (∀ q ∈ Ω, ∃ N ∈ 𝓝 q, {β | (N ∩ Function.support (lam β)).Nonempty}.Finite) →
    ∀ S ⊆ Ω, IsOpen S → (∀ q ∈ S, ∑ᶠ β, lam β q = 1) →
    ∃ Θ : ℕ → ℝ × E → E,
      (∀ K ⊆ S, IsCompact K → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ q ∈ K,
        Θ k q ∈ Metric.ball q.2 r ∧ ∀ y ∈ Metric.ball q.2 r,
          (IsMinOn (coordCenterEnergy {x | (q.1, x) ∈ Ω} (fun x => G k (q.1, x))
              (fun β => lam β q) (fun β => τ β k q)) (Metric.ball q.2 r) y ↔ y = Θ k q)) ∧
      (∀ K ⊆ S, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (Θ k) q) ∧
      MapCInfConvergenceOnCompacts S Θ Prod.snd

/-! ## Sanity checks of the definitions -/

/-- On `U = univ`, `coordEDist` is DG's `riemannianEDistOf` (a check of the definition). -/
theorem coordEDist_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (x y : E) :
    coordEDist univ (fun z => g.inner z) x y = riemannianEDistOf g x y := by
  rw [edistOf_iInf]
  delta coordEDist
  refine iInf_congr fun γ => iInf_congr fun _ => ?_
  exact iInf_pos fun t => mem_univ (γ t)

/-- The flat metric `(v, w) ↦ v w` on `ℝ` is a coordinate metric on any set (non-vacuity). -/
theorem isCoordMetricOn_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ω : Set X) :
    IsCoordMetricOn Ω (fun _ : X => ContinuousLinearMap.mul ℝ ℝ) := by
  refine ⟨contDiffOn_const, fun _ _ v w => ?_, fun _ _ v hv => ?_⟩
  · simp [mul_comm]
  · simpa using mul_self_pos.mpr hv

/-- A constant sequence converges to its value in `C^∞` on compacta. -/
theorem mapCInfConvergenceOnCompacts_const {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (f : X → F) :
    MapCInfConvergenceOnCompacts U (fun _ => f) f := by
  intro K _ _ p ε hε
  refine ⟨0, fun _ _ r _ x _ => ?_⟩
  simp only [mapDerivNorm, sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  exact hε.le

/-- **Non-vacuity of G2.** Its hypotheses hold for `E = ℝ`, `Ω = S = univ`, the constant flat
metric, one index with `W = univ`, `τ = Prod.snd` and weight `1`. -/
theorem convergence_hypotheses_flat :
    let Ω : Set (ℝ × ℝ) := univ
    let G : ℕ → ℝ × ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ _ => ContinuousLinearMap.mul ℝ ℝ
    let W : Unit → Set (ℝ × ℝ) := fun _ => univ
    let τ : Unit → ℕ → ℝ × ℝ → ℝ := fun _ _ => Prod.snd
    let lam : Unit → ℝ × ℝ → ℝ := fun _ _ => 1
    IsOpen Ω ∧ IsCoordMetricOn Ω (G 0) ∧
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) ∧
    MapCInfConvergenceOnCompacts Ω G (G 0) ∧
    (∀ β, IsOpen (W β) ∧ W β ⊆ Ω) ∧
    (∀ β, ∀ K ⊆ W β, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ β k) q) ∧
    (∀ β, MapCInfConvergenceOnCompacts (W β) (τ β) Prod.snd) ∧
    (∀ β, ContDiffOn ℝ ∞ (lam β) Ω) ∧ (∀ β, ∀ q ∈ Ω, 0 ≤ lam β q) ∧
    (∀ β, Ω ∩ closure (Ω ∩ Function.support (lam β)) ⊆ W β) ∧
    (∀ q ∈ Ω, ∃ N ∈ 𝓝 q, {β | (N ∩ Function.support (lam β)).Nonempty}.Finite) ∧
    (∀ q ∈ Ω, ∑ᶠ β, lam β q = 1) := by
  intro Ω G W τ lam
  refine ⟨isOpen_univ, isCoordMetricOn_mul Ω, fun _ _ _ => Eventually.of_forall
      fun _ _ _ => contDiffAt_const, mapCInfConvergenceOnCompacts_const Ω (G 0),
    fun _ => ⟨isOpen_univ, subset_rfl⟩, fun _ _ _ _ => Eventually.of_forall
      fun _ _ _ => contDiffAt_snd, fun _ => mapCInfConvergenceOnCompacts_const _ _,
    fun _ => contDiffOn_const, fun _ _ _ => zero_le_one, fun _ => subset_univ _,
    fun _ _ => ⟨univ, univ_mem, toFinite _⟩, fun _ _ => ?_⟩
  simp [lam, finsum_eq_sum_of_fintype]

end RicciFlow.Analysis.Manifold
