/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeOfScalarZeroSplit

/-! # Box 2.18, child (R6b) `Box218ConeOfDilationStatement`, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.770 ("`(X, d)` is a metric cone"; the
Cheeger–Colding step `∇²(r²/2) = g ⇒` cone). (R6b) is frozen in
`Box218ConeOfScalarZeroSplit.lean`; its conclusion `IsMetricCone x₀` asks for an isometry
`X ≃ᵢ EuclideanCone Y` sending `x₀` to the tip, where the DG cone distance is
`d((s, u), (t, v))² = s² + t² - 2 s t cos (min π d_Y(u, v))`.

*Truth check.* (R6b) is true as stated. A homothety family alone does not give a Euclidean
cone (`(ℝ², ‖·‖_∞)` with `δ_λ = λ ·` has every clause of `IsConeDilationFamily` but
`d((1,0), 2·(0,1)) = 2 ≠ √3`), but (R6b) also binds `∇²f = g_X / 2` and `f = c + r² / 4` on the
regular part, and the singular-space clauses (`DenseRange ι`, clause 3 `d|_{ℛ_X} = d_{g_X}`).
These give the cosine law on regular points (child (Co-3a) below), and density gives it
everywhere ((Co-3b), proved here).

*Reduction.* With `S = {d(x₀, ·) = 1}`, the cone formula with
`d_Y(y, z) = arccos (1 - d(y, z)² / 2)` (`= 2 arcsin (d(y, z) / 2) ∈ [0, π]`, the chordal-to-angle
conversion) is equivalent, by the homothety, to the **sphere cosine law**
  `(CL)  d(y, δ_λ z)² = (1 - λ)² + λ d(y, z)²`  for `y, z ∈ S`, `λ > 0`
(expand `s² + t² - 2 s t (1 - d(y, z)²/2) = (s - t)² + s t d(y, z)²` and scale by `s`).

* (Co-1) rays: `d(x₀, δ_λ x) = λ d(x₀, x)`, `δ_{1/r(x)} x ∈ S`, `δ_{r(x)} δ_{1/r(x)} x = x`
  (proved here, `IsConeDilationFamily.dist_vertex`, `.dist_vertex_normalize`, `.normalize_inv`);
* (Co-2) link and isometry (generic metric spaces): (CL) on `S` makes `d_Y` a metric on `S`
  ((Co-2a) `ConeSphereAngleTriangleStatement`) and then `x ↦ (r(x), δ_{1/r(x)} x)` is an isometry
  `X ≃ᵢ EuclideanCone S` ((Co-2b) `ConeOfSphereCosineLawAngleStatement`);
* (Co-3) the cosine law: on regular points ((Co-3a) `Box218RegularConeCosineLawStatement`, the
  Hessian / warped-product step) and its extension by density ((Co-3b), proved here,
  `coneSphereCosineLaw_of_denseRange`).

Glue: `box218ConeOfDilation_of_children` (over (Co-2), (Co-3a)) and
`box218ConeOfDilation_of_openChildren` (over (Co-2a), (Co-2b), (Co-3a)).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **The sphere cosine law (CL) on a set `A`**: for `y, z ∈ A` at distance `1` from `x₀` and
`λ > 0`, `d(y, δ_λ z)² = (1 - λ)² + λ d(y, z)²`. With `A = univ` it is the Euclidean-cone
distance formula over the unit sphere with the angle metric `arccos (1 - d² / 2)`. -/
def ConeSphereCosineLaw {X : Type} [MetricSpace X] (A : Set X) (x₀ : X) (δ : ℝ → X → X) :
    Prop :=
  ∀ y ∈ A, ∀ z ∈ A, dist x₀ y = 1 → dist x₀ z = 1 → ∀ lam : ℝ, 0 < lam →
    dist y (δ lam z) ^ 2 = (1 - lam) ^ 2 + lam * dist y z ^ 2

/-! ## (Co-1) Rays (proved) -/

section Rays

variable {X R : Type} [MetricSpace X] {ι : R → X} {x₀ : X} {δ : ℝ → X → X}

/-- **(Co-1)** `d(x₀, δ_λ x) = λ d(x₀, x)`. -/
theorem IsConeDilationFamily.dist_vertex (h : IsConeDilationFamily ι x₀ δ) {lam : ℝ}
    (hlam : 0 < lam) (x : X) : dist x₀ (δ lam x) = lam * dist x₀ x := by
  obtain ⟨h1, h2, -⟩ := h
  have := h1 lam hlam x₀ x
  rwa [h2 lam hlam] at this

/-- **(Co-1)** `δ_λ` is continuous (it is a `λ`-homothety). -/
theorem IsConeDilationFamily.continuous (h : IsConeDilationFamily ι x₀ δ) {lam : ℝ}
    (hlam : 0 < lam) : Continuous (δ lam) := by
  obtain ⟨h1, -⟩ := h
  refine (LipschitzWith.of_dist_le_mul (K := ⟨lam, hlam.le⟩) fun x y => ?_).continuous
  rw [h1 lam hlam x y]
  rfl

/-- **(Co-1)** For `x ≠ x₀`, `δ_{1/r(x)} x` lies on the unit sphere. -/
theorem IsConeDilationFamily.dist_vertex_normalize (h : IsConeDilationFamily ι x₀ δ) {x : X}
    (hx : 0 < dist x₀ x) : dist x₀ (δ (1 / dist x₀ x) x) = 1 := by
  rw [h.dist_vertex (one_div_pos.mpr hx), one_div_mul_cancel hx.ne']

/-- **(Co-1)** `δ_{r(x)} δ_{1/r(x)} x = x`. -/
theorem IsConeDilationFamily.normalize_inv (h : IsConeDilationFamily ι x₀ δ) {x : X}
    (hx : 0 < dist x₀ x) : δ (dist x₀ x) (δ (1 / dist x₀ x) x) = x := by
  obtain ⟨-, -, h3, h4, -⟩ := h
  rw [h4 _ _ hx (one_div_pos.mpr hx), mul_one_div_cancel hx.ne', h3]

/-- **(Co-1)** The ray step: `d(δ_{1/r(x)} x, x) = |1 - r(x)|`. -/
theorem IsConeDilationFamily.dist_normalize_self (h : IsConeDilationFamily ι x₀ δ) {x : X}
    (hx : 0 < dist x₀ x) : dist (δ (1 / dist x₀ x) x) x = |1 - dist x₀ x| := by
  obtain ⟨-, -, h3, -, -, h6⟩ := h
  have := h6 (1 / dist x₀ x) 1 (one_div_pos.mpr hx) one_pos x
  rw [h3] at this
  rw [this, ← abs_of_pos hx, ← abs_mul, abs_of_pos hx, sub_mul, one_div_mul_cancel hx.ne',
    one_mul]

/-- **(Co-1)** Points of the unit sphere in the closure of a dense `δ`-invariant set: every
point of `S` is a limit of points of `S ∩ range ι`. -/
theorem IsConeDilationFamily.mem_closure_sphere (h : IsConeDilationFamily ι x₀ δ)
    (hd : DenseRange ι) {y : X} (hy : dist x₀ y = 1) :
    y ∈ closure ({z : X | dist x₀ z = 1} ∩ range ι) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hd y (min (ε / 2) (1 / 2)) (by positivity)
  have hle1 := min_le_left (ε / 2) (1 / 2)
  have hle2 := min_le_right (ε / 2) (1 / 2)
  have hr : |dist x₀ (ι a) - 1| ≤ dist y (ι a) := by
    rw [← hy, abs_sub_le_iff]
    constructor <;>
      linarith [dist_triangle x₀ y (ι a), dist_triangle x₀ (ι a) y, dist_comm y (ι a)]
  have hpos : 0 < dist x₀ (ι a) := by
    have := (abs_le.mp (hr.trans ha.le)).1
    linarith
  refine ⟨δ (1 / dist x₀ (ι a)) (ι a), ⟨h.dist_vertex_normalize hpos,
    h.2.2.2.2.1 _ (one_div_pos.mpr hpos) a⟩, ?_⟩
  have hstep := h.dist_normalize_self hpos
  rw [abs_sub_comm] at hstep
  calc dist y (δ (1 / dist x₀ (ι a)) (ι a))
      ≤ dist y (ι a) + dist (ι a) (δ (1 / dist x₀ (ι a)) (ι a)) := dist_triangle _ _ _
    _ = dist y (ι a) + |dist x₀ (ι a) - 1| := by rw [dist_comm (ι a), hstep]
    _ < ε := by linarith

end Rays

/-! ## (Co-3b) Extension of the cosine law by density (proved) -/

/-- **(Co-3b)** If the sphere cosine law holds on the regular points of a dense `δ`-invariant
range, it holds on the whole unit sphere: both sides are continuous in `(y, z)` for fixed `λ`
(`δ_λ` is a homothety), and `S ∩ range ι` is dense in `S` (`mem_closure_sphere`). -/
theorem coneSphereCosineLaw_of_denseRange {X R : Type} [MetricSpace X] {ι : R → X} {x₀ : X}
    {δ : ℝ → X → X} (hδ : IsConeDilationFamily ι x₀ δ) (hd : DenseRange ι)
    (hreg : ConeSphereCosineLaw (range ι) x₀ δ) : ConeSphereCosineLaw univ x₀ δ := by
  intro y _ z _ hy hz lam hlam
  set S : Set X := {z : X | dist x₀ z = 1} ∩ range ι
  have hcl : IsClosed {p : X × X |
      dist p.1 (δ lam p.2) ^ 2 = (1 - lam) ^ 2 + lam * dist p.1 p.2 ^ 2} := by
    have hc := hδ.continuous hlam
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : S ×ˢ S ⊆ {p : X × X |
      dist p.1 (δ lam p.2) ^ 2 = (1 - lam) ^ 2 + lam * dist p.1 p.2 ^ 2} := by
    rintro ⟨y', z'⟩ ⟨⟨hy', hy'r⟩, ⟨hz', hz'r⟩⟩
    exact hreg y' hy'r z' hz'r hy' hz' lam hlam
  have hmem : (y, z) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hδ.mem_closure_sphere hd hy, hδ.mem_closure_sphere hd hz⟩
  exact hcl.closure_subset_iff.mpr hsub hmem

/-! ## Children -/

/-- **Child (Co-2a): the angle metric on the unit sphere satisfies the triangle inequality.**
For a dilation family about `x₀` with the sphere cosine law (CL) on `univ`, and `y, w, z` on the
unit sphere `S`, with `θ(u, v) = arccos (1 - d(u, v)² / 2)`:
`θ(y, z) ≤ θ(y, w) + θ(w, z)`.
*Why true:* write `α = θ(y, w)`, `β = θ(w, z)`, `γ = θ(y, z)`; (CL) reads
`d(u, δ_t v)² = 1 + t² - 2 t cos θ(u, v)` on `S` (as `d(u, v)² = 2 - 2 cos θ(u, v)`, using
`d(u, v) ≤ 2`). If `γ > α + β` then `α + β < π`; put `P = 1`, `W_t = t e^{iα}`,
`Q = e^{i(α + β)}` in `ℂ`, and `t = cos((α + β)/2) / cos((α - β)/2) > 0`, so `W_t ∈ [P, Q]`.
Then `d(y, δ_t w) + d(δ_t w, z) = |P - W_t| + |W_t - Q| = |P - Q| = 2 sin((α + β)/2) <
2 sin(γ/2) = d(y, z)`, against the triangle inequality in `X`. (`α = 0` means `y = w`.)
*Model:* `ℝⁿ`, `θ` the round angle. *Size:* 100–150 lines (planar trigonometry). -/
def ConeSphereAngleTriangleStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] {R : Type} (ι : R → X) (x₀ : X) (δ : ℝ → X → X),
    IsConeDilationFamily ι x₀ δ → ConeSphereCosineLaw univ x₀ δ →
    ∀ y w z : X, dist x₀ y = 1 → dist x₀ w = 1 → dist x₀ z = 1 →
      Real.arccos (1 - dist y z ^ 2 / 2) ≤
        Real.arccos (1 - dist y w ^ 2 / 2) + Real.arccos (1 - dist w z ^ 2 / 2)

/-- **Child (Co-2b): the cone isometry.** For a dilation family about `x₀` with (CL) on `univ`
and the angle triangle inequality of (Co-2a), `x₀` is a metric-cone vertex.
*Why true:* `Y = {y : X // d(x₀, y) = 1}` with `d_Y(y, z) = arccos (1 - d(y, z)² / 2)` is a
metric space (`d_Y = 0 ⇒ d = 0`; symmetry; (Co-2a)), and `d_Y ≤ π` so
`cos (min π d_Y) = 1 - d(y, z)² / 2` (`d(y, z) ≤ 2` through `x₀`). Define
`e x₀ = tip`, `e x = (r(x), δ_{1/r(x)} x)` for `x ≠ x₀` ((Co-1)), with inverse
`tip ↦ x₀`, `(s, u) ↦ δ_s u`. `e` is distance preserving: against the tip by
`radius = r`; for `x = δ_s u`, `x' = δ_t v` by homothety and (CL)
`d(x, x')² = s² d(u, δ_{t/s} v)² = (s - t)² + s t d(u, v)² = s² + t² - 2 s t cos d_Y(u, v)`.
*Size:* 120–180 lines (the `MetricSpace` instance on `Y`, the two maps, the case split). -/
def ConeOfSphereCosineLawAngleStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] {R : Type} (ι : R → X) (x₀ : X) (δ : ℝ → X → X),
    IsConeDilationFamily ι x₀ δ → ConeSphereCosineLaw univ x₀ δ →
    (∀ y w z : X, dist x₀ y = 1 → dist x₀ w = 1 → dist x₀ z = 1 →
      Real.arccos (1 - dist y z ^ 2 / 2) ≤
        Real.arccos (1 - dist y w ^ 2 / 2) + Real.arccos (1 - dist w z ^ 2 / 2)) →
    IsMetricCone x₀

/-- **Child (Co-2): the cosine law gives a metric cone** (generic metric spaces): a dilation
family about `x₀` satisfying (CL) on the whole unit sphere makes `x₀` a metric-cone vertex.
Proved below from (Co-2a) and (Co-2b) (`coneOfSphereCosineLaw_of_children`). -/
def ConeOfSphereCosineLawStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] {R : Type} (ι : R → X) (x₀ : X) (δ : ℝ → X → X),
    IsConeDilationFamily ι x₀ δ → ConeSphereCosineLaw univ x₀ δ → IsMetricCone x₀

/-- **Child (Co-3a): the cosine law at regular points** (the Hessian / warped-product step).
For a singular space `X` with regular part `(ℛ_X, g_X)`, a smooth `f` on `ℛ_X` with
`∇²f = g_X / 2` and `f = c + d(x₀, ·)² / 4`, and a dilation family `δ` about `x₀` preserving
`ℛ_X`: (CL) holds for `y, z ∈ S ∩ ℛ_X`.
*Source:* behind l.770 (Cheeger–Colding: `∇²(r²/2) = g` gives a cone).
*Why true:* put `ρ = r ∘ ι = 2√(f - c)`, smooth where `ρ > 0`; `∇²(ρ²/2) = g`.
(i) `|∇ρ| = 1` on `{ρ > 0}`: `|∇ρ| ≤ 1` since `r` is `1`-Lipschitz and `d = d_g` on `ℛ_X`
(clause 3); the curve `λ ↦ δ_λ(ι a)` stays in `ℛ_X`, is `d`-Lipschitz with speed `ρ(a)` and
`ρ(δ_λ a) = λ ρ(a)` ((Co-1)), so at its a.e. differentiability points
`dρ(γ') = ρ(a) ≥ |γ'|`, hence `|∇ρ| ≥ 1` there, and everywhere by continuity; and `γ' = ρ(a)∇ρ`
a.e., so `γ` is the integral curve of `ρ∇ρ / ρ(a)`: `δ` restricted to `ℛ_X ∖ {x₀}` is the
(complete) flow of `V = ∇(ρ²/2)`, a smooth homothety since `𝓛_V g = 2 ∇²(ρ²/2) = 2 g`.
(ii) Hence `Φ : (0, ∞) × Σ → ℛ_X ∖ {x₀}`, `(λ, σ) ↦ δ_λ σ`, `Σ = S ∩ ℛ_X` (a smooth
hypersurface, `ρ` regular), is a diffeomorphism with `Φ^* g = dλ² + λ² g_Σ` (Gauss lemma:
`∇ρ ⊥ Σ`).
(iii) The length metric of `dλ² + λ² g_Σ` (plus the tip when `x₀ ∈ ℛ_X`) is the cone formula
over the intrinsic `d_Σ` (Burago–Burago–Ivanov Prop. 3.6.17; for `n ≥ 2` removing `x₀` does not
change `d_g`; `n = 1` directly). By clause 3 `d(δ_s y, δ_t z)² =
s² + t² - 2 s t cos min(π, d_Σ(y, z))`; at `s = t = 1` this is
`d(y, z)² = 2 - 2 cos min(π, d_Σ)`, and eliminating the cosine gives (CL).
*Model:* `ℝⁿ/Γ`, `f = |x|²/4`, `δ_λ = λ ·`. *Size:* 600–1000 lines; split first along
(i) (Rademacher along the rays + ODE uniqueness), (ii), (iii). -/
def Box218RegularConeCosineLawStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type) [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ) (δ : ℝ → X → X),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
    IsConeDilationFamily reg.ι x₀ δ → ConeSphereCosineLaw (range reg.ι) x₀ δ

/-! ## Glue -/

/-- **(Co-2)** from (Co-2a) and (Co-2b). -/
theorem coneOfSphereCosineLaw_of_children (htri : ConeSphereAngleTriangleStatement)
    (hiso : ConeOfSphereCosineLawAngleStatement) : ConeOfSphereCosineLawStatement := by
  intro X _ R ι x₀ δ hδ hcl
  exact hiso X ι x₀ δ hδ hcl (htri X ι x₀ δ hδ hcl)

/-- **(R6b) `Box218ConeOfDilationStatement`** over (Co-2) and (Co-3a); (Co-1) and (Co-3b) are
proved. -/
theorem box218ConeOfDilation_of_children (hcone : ConeOfSphereCosineLawStatement)
    (hreg : Box218RegularConeCosineLawStatement) : Box218ConeOfDilationStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet f x₀ c δ hhess hf hδ
  exact hcone X reg.ι x₀ δ hδ (coneSphereCosineLaw_of_denseRange hδ reg.singular.denseRange
    (hreg X reg f x₀ c δ hhess hf hδ))

/-- **(R6b) `Box218ConeOfDilationStatement`** over the open children (Co-2a), (Co-2b), (Co-3a). -/
theorem box218ConeOfDilation_of_openChildren (htri : ConeSphereAngleTriangleStatement)
    (hiso : ConeOfSphereCosineLawAngleStatement) (hreg : Box218RegularConeCosineLawStatement) :
    Box218ConeOfDilationStatement :=
  box218ConeOfDilation_of_children (coneOfSphereCosineLaw_of_children htri hiso) hreg

end RicciFlow.Bamler.Structure
