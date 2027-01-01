/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Bridges between two metric spaces: the crossing distance and the glued distance

Source page: `metric-geometry/metric-measure-spaces/bridges.html` ("Simultaneous placement of
two metric spaces"), the sections `#geometry`, `#test` and `#choice`, and the details fold-outs
`#triangles` and `#independent`.

Let `X`, `Y` be pseudometric spaces. On pairs `p = (x, y)`, `q = (x', y')` in `X × Y` write
* `distortion p q = |d_X(x, x') - d_Y(y, y')|` (the page's `D(p, q)`), and
* `sumDist p q = d_X(x, x') + d_Y(y, y')` (the page's sum distance `ρ`; this is not Lean's
  `dist` on `X × Y`, which is the maximum).

**One-bridge formula (`#geometry`).** Let `S ⊆ X × Y` be nonempty and `w : X × Y → ℝ` a weight
with `D(z, z') ≤ w(z) + w(z')` for `z, z' ∈ S`. The crossing distance is
`c(p) = inf_{z ∈ S} (w(z) + ρ(p, z))` (`crossing`). We prove: `w ≥ 0` on `S`
(`weight_nonneg`; a consequence of the hypothesis at `z = z'`, not an extra assumption),
`0 ≤ c` (`crossing_nonneg`), `c ≤ w` on `S` (`crossing_le_weight`), `c` is `1`-Lipschitz for
`ρ` (`crossing_le_add_sumDist`, `abs_crossing_sub_le`), and `D(p, q) ≤ c(p) + c(q)`
(`distortion_le_crossing_add`), through the four-point bound
`D(p, q) ≤ ρ(p, z) + D(z, z') + ρ(q, z')` (`distortion_le_sumDist_add`).

**Gluing (`#triangles`).** For `c : X × Y → ℝ` that is `1`-Lipschitz for `ρ` and satisfies
`D(p, q) ≤ c(p) + c(q)`, the function `gluedDist c` on `X ⊕ Y` (the original distances on each
side, `c(x, y)` across) vanishes on the diagonal, is symmetric and satisfies the triangle
inequality (`gluedDist_self`, `gluedDist_comm`, `gluedDist_triangle`). Conversely
(`#test`), the crossing distances `c(x, y) = d_Z(ι x, κ y)` of any two isometric embeddings into
a common pseudometric space satisfy both conditions (`placement_crossing`), and conversely the
glued distance is a pseudometric (`gluedPseudoMetric`, a `def`) in which both inclusions are
isometric and the crossing distances are exactly `c` (`isometry_inl`, `isometry_inr`,
`dist_inl_inr`, `exists_placement_of`). Not proved here: the "iff" stated as a single theorem
quantifying over all spaces `Z`, identification of points at zero distance, completeness and
separability. Mathlib's `Metric.glueDist` corresponds to a constant weight on the graph of a
pairing (a remark, not proved here).

**Two matchings on two points (`#choice`).** With `X = Y = {0, 1}` (here `Bool`) and
`d(0, 1) = 1` (`δ`), every crossing table `c` obeying the distortion inequality has mean at
least `min(u, 1 - u)` under the law `π_u` (`min_le_mean`), the two means for `π_0` and `π_1`
cannot both be below `1/2` (`half_le_max_mean`), and the constant table `1/2` obeys the
distortion inequality (`half_valid`). The coupling statement of `#independent` is not proved here.
-/

namespace RicciFlow.MetricGeometry.BridgeGluing

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The distortion `D(p, q) = |d_X(x, x') - d_Y(y, y')|` of two pairs `p = (x, y)`,
`q = (x', y')`. -/
def distortion (p q : X × Y) : ℝ := |dist p.1 q.1 - dist p.2 q.2|

/-- The sum distance `ρ(p, q) = d_X(x, x') + d_Y(y, y')` on `X × Y` (not Lean's max distance). -/
def sumDist (p q : X × Y) : ℝ := dist p.1 q.1 + dist p.2 q.2

/-- The crossing distance `c(p) = inf_{z ∈ S} (w(z) + ρ(p, z))`: the cheapest trip from `x` to
`y` over a single bridge `z ∈ S` of length `w(z)`. (For empty `S` Lean's real infimum is `0`.) -/
noncomputable def crossing (S : Set (X × Y)) (w : X × Y → ℝ) (p : X × Y) : ℝ :=
  ⨅ z : S, (w z + sumDist p z)

lemma sumDist_nonneg (p q : X × Y) : 0 ≤ sumDist p q := by
  unfold sumDist; positivity

lemma sumDist_comm (p q : X × Y) : sumDist p q = sumDist q p := by
  simp [sumDist, dist_comm]

lemma sumDist_triangle (p q r : X × Y) : sumDist p r ≤ sumDist p q + sumDist q r := by
  unfold sumDist
  linarith [dist_triangle p.1 q.1 r.1, dist_triangle p.2 q.2 r.2]

/-- The bridge weights are nonnegative: the hypothesis at `z = z'` reads `0 ≤ 2 w(z)`, since
`D(z, z) = 0`. -/
theorem weight_nonneg (S : Set (X × Y)) (w : X × Y → ℝ)
    (hw : ∀ z ∈ S, ∀ z' ∈ S, distortion z z' ≤ w z + w z') {z : X × Y} (hz : z ∈ S) :
    0 ≤ w z := by
  have h := hw z hz z hz
  simp [distortion] at h
  linarith

lemma bddBelow_range (S : Set (X × Y)) (w : X × Y → ℝ)
    (hw : ∀ z ∈ S, ∀ z' ∈ S, distortion z z' ≤ w z + w z') (p : X × Y) :
    BddBelow (Set.range fun z : S => w z + sumDist p z) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact add_nonneg (weight_nonneg S w hw z.2) (sumDist_nonneg _ _)

/-- The crossing distance is nonnegative (each term `w(z) + ρ(p, z)` is, by `weight_nonneg`). -/
theorem crossing_nonneg (S : Set (X × Y)) (w : X × Y → ℝ)
    (hw : ∀ z ∈ S, ∀ z' ∈ S, distortion z z' ≤ w z + w z') (p : X × Y) :
    0 ≤ crossing S w p :=
  Real.iInf_nonneg fun z => add_nonneg (weight_nonneg S w hw z.2) (sumDist_nonneg _ _)

/-- On the bridge set, `c ≤ w`: take the bridge `z` itself, with `ρ(z, z) = 0`. -/
theorem crossing_le_weight (S : Set (X × Y)) (w : X × Y → ℝ)
    (hw : ∀ z ∈ S, ∀ z' ∈ S, distortion z z' ≤ w z + w z') {z : X × Y} (hz : z ∈ S) :
    crossing S w z ≤ w z := by
  have h : crossing S w z ≤ w z + sumDist z z := ciInf_le (bddBelow_range S w hw z) ⟨z, hz⟩
  simpa [sumDist] using h

/-- One side of the Lipschitz bound: `c(p) ≤ c(q) + ρ(p, q)`, from
`w(z) + ρ(p, z) ≤ w(z) + ρ(q, z) + ρ(p, q)` and the infimum over `z ∈ S`. -/
theorem crossing_le_add_sumDist (S : Set (X × Y)) (w : X × Y → ℝ) (hS : S.Nonempty)
    (hw : ∀ z ∈ S, ∀ z' ∈ S, distortion z z' ≤ w z + w z') (p q : X × Y) :
    crossing S w p ≤ crossing S w q + sumDist p q := by
  have := hS.to_subtype
  have h : crossing S w p - sumDist p q ≤ crossing S w q := by
    refine le_ciInf fun z => ?_
    have h1 : crossing S w p ≤ w z + sumDist p z := ciInf_le (bddBelow_range S w hw p) z
    linarith [sumDist_triangle p q z]
  linarith

/-- The crossing distance is `1`-Lipschitz for the sum distance `ρ`. -/
theorem abs_crossing_sub_le (S : Set (X × Y)) (w : X × Y → ℝ) (hS : S.Nonempty)
    (hw : ∀ z ∈ S, ∀ z' ∈ S, distortion z z' ≤ w z + w z') (p q : X × Y) :
    |crossing S w p - crossing S w q| ≤ sumDist p q := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [crossing_le_add_sumDist S w hS hw p q]
  · linarith [crossing_le_add_sumDist S w hS hw q p, sumDist_comm p q]

/-- The four-point bound `D(p, q) ≤ ρ(p, z) + D(z, z') + ρ(q, z')`, from the triangle inequality
in `X` and in `Y`. -/
theorem distortion_le_sumDist_add (p q z z' : X × Y) :
    distortion p q ≤ sumDist p z + distortion z z' + sumDist q z' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  obtain ⟨e, f⟩ := z
  obtain ⟨e', f'⟩ := z'
  simp only [distortion, sumDist]
  have h1 := dist_triangle4 a e e' a'
  have h2 := dist_triangle4 f b b' f'
  have h3 := dist_triangle4 e a a' e'
  have h4 := dist_triangle4 b f f' b'
  have h5 := le_abs_self (dist e e' - dist f f')
  have h6 := neg_abs_le (dist e e' - dist f f')
  rw [abs_le]
  constructor <;>
    linarith [dist_comm a e, dist_comm e' a', dist_comm f b, dist_comm b' f']

/-- The crossing distance still obeys the distortion inequality `D(p, q) ≤ c(p) + c(q)`:
by `distortion_le_sumDist_add` and the hypothesis on `S`,
`D(p, q) ≤ (w(z) + ρ(p, z)) + (w(z') + ρ(q, z'))` for all `z, z' ∈ S`; take the two infima
separately (nonemptiness of `S` is used here). -/
theorem distortion_le_crossing_add (S : Set (X × Y)) (w : X × Y → ℝ) (hS : S.Nonempty)
    (hw : ∀ z ∈ S, ∀ z' ∈ S, distortion z z' ≤ w z + w z') (p q : X × Y) :
    distortion p q ≤ crossing S w p + crossing S w q := by
  have := hS.to_subtype
  have key : ∀ z z' : S,
      distortion p q ≤ (w z + sumDist p z) + (w z' + sumDist q z') := by
    intro z z'
    linarith [distortion_le_sumDist_add p q z z', hw z z.2 z' z'.2]
  have step : ∀ z' : S, distortion p q - (w z' + sumDist q z') ≤ crossing S w p :=
    fun z' => le_ciInf fun z => by linarith [key z z']
  have h : distortion p q - crossing S w p ≤ crossing S w q :=
    le_ciInf fun z' => by linarith [step z']
  linarith

/-- The glued distance on `X ⊕ Y`: the original distances on each side and `c(x, y)` between
`x ∈ X` and `y ∈ Y` (in either order). -/
def gluedDist (c : X × Y → ℝ) : X ⊕ Y → X ⊕ Y → ℝ
  | .inl x, .inl x' => dist x x'
  | .inr y, .inr y' => dist y y'
  | .inl x, .inr y => c (x, y)
  | .inr y, .inl x => c (x, y)

/-- The glued distance vanishes on the diagonal. -/
theorem gluedDist_self (c : X × Y → ℝ) (a : X ⊕ Y) : gluedDist c a a = 0 := by
  cases a <;> simp [gluedDist]

/-- The glued distance is symmetric. -/
theorem gluedDist_comm (c : X × Y → ℝ) (a b : X ⊕ Y) :
    gluedDist c a b = gluedDist c b a := by
  cases a <;> cases b <;> simp [gluedDist, dist_comm]

/-- The triangle inequality for the glued distance. The mixed triangles need
`|c(x, y) - c(x', y)| ≤ d_X(x, x')` (from the Lipschitz hypothesis `hLip` with `y = y'`) and
`d_X(x, x') ≤ c(x, y) + c(x', y)` (from the distortion hypothesis `hD` with `y = y'`), and the
same with the roles of `X` and `Y` exchanged. -/
theorem gluedDist_triangle (c : X × Y → ℝ) (hLip : ∀ p q, c p ≤ c q + sumDist p q)
    (hD : ∀ p q, distortion p q ≤ c p + c q) (a b e : X ⊕ Y) :
    gluedDist c a e ≤ gluedDist c a b + gluedDist c b e := by
  have hx1 : ∀ x x' y, c (x, y) ≤ c (x', y) + dist x x' := fun x x' y => by
    simpa [sumDist] using hLip (x, y) (x', y)
  have hx2 : ∀ x x' y, dist x x' ≤ c (x, y) + c (x', y) := fun x x' y => by
    simpa [distortion] using hD (x, y) (x', y)
  have hy1 : ∀ x y y', c (x, y) ≤ c (x, y') + dist y y' := fun x y y' => by
    simpa [sumDist] using hLip (x, y) (x, y')
  have hy2 : ∀ x y y', dist y y' ≤ c (x, y) + c (x, y') := fun x y y' => by
    simpa [distortion] using hD (x, y) (x, y')
  rcases a with x | y <;> rcases b with x' | y' <;> rcases e with x'' | y'' <;>
    simp only [gluedDist]
  · exact dist_triangle x x' x''
  · linarith [hx1 x x' y'']
  · exact hx2 x x'' y'
  · linarith [hy1 x y'' y', dist_comm y' y'']
  · linarith [hx1 x'' x' y, dist_comm x' x'']
  · exact hy2 x' y y''
  · linarith [hy1 x'' y y']
  · exact dist_triangle y y' y''

/-- The glued pseudometric on `X ⊕ Y` (a `def`, not an instance, as for Mathlib's
`Metric.metricSpaceSum`): distance `gluedDist c`, with the uniformity and bornology induced by
this distance. It needs the Lipschitz hypothesis `hLip` and the distortion hypothesis `hD` only
for the triangle inequality. -/
@[instance_reducible]
noncomputable def gluedPseudoMetric (c : X × Y → ℝ) (hLip : ∀ p q, c p ≤ c q + sumDist p q)
    (hD : ∀ p q, distortion p q ≤ c p + c q) : PseudoMetricSpace (X ⊕ Y) where
  dist := gluedDist c
  dist_self := gluedDist_self c
  dist_comm := gluedDist_comm c
  dist_triangle := gluedDist_triangle c hLip hD

/-- In the glued pseudometric the distance from `x ∈ X` to `y ∈ Y` is the crossing value
`c(x, y)`. -/
theorem dist_inl_inr (c : X × Y → ℝ) (hLip : ∀ p q, c p ≤ c q + sumDist p q)
    (hD : ∀ p q, distortion p q ≤ c p + c q) (x : X) (y : Y) :
    letI := gluedPseudoMetric c hLip hD
    dist (Sum.inl x : X ⊕ Y) (Sum.inr y) = c (x, y) := rfl

/-- The inclusion of `X` is an isometric embedding for the glued pseudometric. -/
theorem isometry_inl (c : X × Y → ℝ) (hLip : ∀ p q, c p ≤ c q + sumDist p q)
    (hD : ∀ p q, distortion p q ≤ c p + c q) :
    letI := gluedPseudoMetric c hLip hD
    Isometry (Sum.inl : X → X ⊕ Y) :=
  letI := gluedPseudoMetric c hLip hD
  Isometry.of_dist_eq fun _ _ => rfl

/-- The inclusion of `Y` is an isometric embedding for the glued pseudometric. -/
theorem isometry_inr (c : X × Y → ℝ) (hLip : ∀ p q, c p ≤ c q + sumDist p q)
    (hD : ∀ p q, distortion p q ≤ c p + c q) :
    letI := gluedPseudoMetric c hLip hD
    Isometry (Sum.inr : Y → X ⊕ Y) :=
  letI := gluedPseudoMetric c hLip hD
  Isometry.of_dist_eq fun _ _ => rfl

/-- Placement from crossing data (`#triangles`): if `c` is `1`-Lipschitz for `ρ` and obeys the
distortion inequality, then `X` and `Y` embed isometrically in one pseudometric space (the glued
space `X ⊕ Y`) with crossing distances exactly `c`. Together with `placement_crossing` this is
the converse pair of `#test`. -/
theorem exists_placement_of (c : X × Y → ℝ) (hLip : ∀ p q, c p ≤ c q + sumDist p q)
    (hD : ∀ p q, distortion p q ≤ c p + c q) :
    ∃ m : PseudoMetricSpace (X ⊕ Y),
      letI := m
      Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
        ∀ x y, dist (Sum.inl x : X ⊕ Y) (Sum.inr y) = c (x, y) :=
  ⟨gluedPseudoMetric c hLip hD, isometry_inl c hLip hD, isometry_inr c hLip hD,
    dist_inl_inr c hLip hD⟩

/-- Converse (`#test`): for isometric embeddings `ι : X → Z`, `κ : Y → Z`, the crossing
distances `c(x, y) = d_Z(ι x, κ y)` are `1`-Lipschitz for `ρ` and satisfy
`D(p, q) ≤ c(p) + c(q)`; both follow from the triangle inequality in `Z`. -/
theorem placement_crossing {Z : Type*} [PseudoMetricSpace Z] (ι : X → Z) (κ : Y → Z)
    (hι : Isometry ι) (hκ : Isometry κ) :
    (∀ p q : X × Y, dist (ι p.1) (κ p.2) ≤ dist (ι q.1) (κ q.2) + sumDist p q) ∧
      ∀ p q : X × Y, distortion p q ≤ dist (ι p.1) (κ p.2) + dist (ι q.1) (κ q.2) := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · have h1 := dist_triangle4 (ι p.1) (ι q.1) (κ q.2) (κ p.2)
    rw [hι.dist_eq, hκ.dist_eq] at h1
    unfold sumDist
    linarith [dist_comm q.2 p.2]
  · unfold distortion
    have h1 := dist_triangle4 (ι p.1) (κ p.2) (κ q.2) (ι q.1)
    have h2 := dist_triangle4 (κ p.2) (ι p.1) (ι q.1) (κ q.2)
    rw [hι.dist_eq, hκ.dist_eq] at h1 h2
    rw [abs_le]
    constructor <;> linarith [dist_comm (ι q.1) (κ q.2), dist_comm (κ p.2) (ι p.1)]

/-- The distance on the two-point space `{0, 1}` (here `Bool`): `0` on the diagonal, `1` off it. -/
def δ (i j : Bool) : ℝ := if i = j then 0 else 1

lemma one_le_of_hD (c : Bool → Bool → ℝ)
    (hD : ∀ x y x' y', |δ x x' - δ y y'| ≤ c x y + c x' y') :
    1 ≤ c false false + c false true ∧ 1 ≤ c true true + c true false := by
  have h1 := hD false false false true
  have h2 := hD true true true false
  norm_num [δ] at h1 h2
  exact ⟨h1, h2⟩

/-- Two matchings on two points (`#choice`). Let `c(x, y)` be crossing distances on
`{0, 1} × {0, 1}` obeying `|δ(x, x') - δ(y, y')| ≤ c(x, y) + c(x', y')`, and `0 ≤ u ≤ 1`. The
mean of `c` under `π_u` (mass `(1 - u)/2` on each equal pair, `u/2` on each unequal pair) is at
least `min(u, 1 - u)`. Proof: `c ≥ 0`, and `c(0,0) + c(0,1) ≥ 1`, `c(1,1) + c(1,0) ≥ 1` (two
pairs that agree in one coordinate and differ in the other); so the mean is at least
`min(u, 1 - u) · (sum of all four entries)/2 ≥ min(u, 1 - u)`. -/
theorem min_le_mean (c : Bool → Bool → ℝ)
    (hD : ∀ x y x' y', |δ x x' - δ y y'| ≤ c x y + c x' y') (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    min u (1 - u) ≤
      (1 - u) / 2 * (c false false + c true true) + u / 2 * (c false true + c true false) :=
  by
  have h0 : ∀ x y, 0 ≤ c x y := fun x y => by
    have h := hD x y x y
    simp [δ] at h
    linarith
  obtain ⟨h1, h2⟩ := one_le_of_hD c hD
  have hm1 := min_le_left u (1 - u)
  have hm2 := min_le_right u (1 - u)
  have hm0 : 0 ≤ min u (1 - u) := le_min hu0 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hm2) (add_nonneg (h0 false false) (h0 true true)),
    mul_nonneg (sub_nonneg.2 hm1) (add_nonneg (h0 false true) (h0 true false)),
    mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ c false false + c false true +
      (c true true + c true false) - 2)]

/-- One placement for both `π_0` and `π_1`: the two means `(c(0,0) + c(1,1))/2` and
`(c(0,1) + c(1,0))/2` cannot both be below `1/2`, since their sum is at least `1`. -/
theorem half_le_max_mean (c : Bool → Bool → ℝ)
    (hD : ∀ x y x' y', |δ x x' - δ y y'| ≤ c x y + c x' y') :
    1 / 2 ≤ max ((c false false + c true true) / 2) ((c false true + c true false) / 2) := by
  obtain ⟨h1, h2⟩ := one_le_of_hD c hD
  by_cases h : 1 / 2 ≤ (c false false + c true true) / 2
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (by linarith)

/-- The constant crossing table `c ≡ 1/2` obeys the distortion inequality, so the common bound
`1/2` of `half_le_max_mean` is attained. -/
theorem half_valid : ∀ x y x' y' : Bool, |δ x x' - δ y y'| ≤ 1 / 2 + 1 / 2 := by
  intro x y x' y'
  cases x <;> cases y <;> cases x' <;> cases y' <;> norm_num [δ]

end RicciFlow.MetricGeometry.BridgeGluing
