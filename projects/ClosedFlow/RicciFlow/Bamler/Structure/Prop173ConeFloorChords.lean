/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeCompleteness

/-! # Floor chords for the cone-link test in Proposition 17.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (lines ~7326–7340), and
the project notes, "Small annuli on the selected fibers"
and "Testing a link circle with finitely many chords".

The frozen `TwoSplitConeFloorChordsStatement` is reduced here to two children.

1. *Annulus charts* (`TwoSplitConeAnnulusChartsStatement`, Ricci flow input): the
   curvature-radius floor on the ray, the entropy noncollapsing of the rows and the
   normal-chart theorem give, for every `η > 0`, an `ℓ`-periodic `C¹` map of the closed
   unit annulus `twoSplitConeUnitAnnulus` of the cone product into `ℝ⁴` whose
   derivative has quadratic distortion at most `η` relative to the flat cone metric.
   (Rescaled normal coordinates `λ⁻¹ N⁻¹ (chart (θ, λ r, (α, β) + λ u))` at a small cone
   scale `λ` and a late row.)
2. *Chord rigidity* (`TwoSplitConeAnnulusChordRigidityStatement`, Euclidean input with no
   Ricci flow): such almost isometric maps nearly preserve the one-step and two-step
   chord lengths `2 sin (h / 2)` and `2 sin h` of the points at angles `j h` on the unit
   circle `{r = 1, u = 0}`, for `0 < h ≤ 1 / 10`.

The chord rigidity is further reduced to the Euclidean buffered lower Lipschitz bound for
`C¹` maps with bi-Lipschitz derivative (`EuclideanBufferedLowerLipschitzStatement`), through
the polar developing map and its local inverse on wedge balls.

Proved here: the choice of `m`, the diagonal sequence of configurations, the polar
developing map calculus and the reduction of chord rigidity to the buffered bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ## The unit annulus and the circle points -/

/-- The closed unit annulus `1/2 ≤ r ≤ 2`, `|u₁|, |u₂| ≤ 1/2` of the cone product, in polar
coordinates `(θ, r, u₁, u₂)`, for all angles. -/
def twoSplitConeUnitAnnulus : Set TwoSplitConeModel :=
  {p | 1 / 2 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧ |p.2.2.1| ≤ 1 / 2 ∧ |p.2.2.2| ≤ 1 / 2}

/-- The point at angle `j h` on the unit circle `{r = 1, u = 0}`. -/
def twoSplitConeCirclePoint (h : ℝ) (j : ℕ) : TwoSplitConeModel :=
  ((j : ℝ) * h, 1, 0, 0)

/-! ## Children -/

/-- **Child (rescaled annulus charts; Ricci flow input).** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7332), and
the project notes, "Small annuli on the selected fibers".
Under the hypotheses of `TwoSplitConeFloorChordsStatement`, for every `η > 0` there is an
`ℓ`-periodic map `Ψ` of the cone product into `ℝ⁴`, `C¹` on an open neighbourhood of the
unit annulus, whose derivative has quadratic distortion at most `η` relative to the flat
cone metric on the unit annulus. (Proof: at a point of the ray of cone radius `λ ≪ ρ` the
floor and the entropy noncollapsing give a normal chart `N` of a fixed physical radius with
distortion `≪ η`; for a late row the chart image of the `λ`-annulus lies in its target and
the pulled back metric is `η λ²`-close to the cone metric; take
`Ψ (θ, r, u) = λ⁻¹ N⁻¹ (chart (θ, λ r, (α, β) + λ u))` followed by a linear isometry
`E ≃ ℝ⁴`.) -/
def TwoSplitConeAnnulusChartsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : TwoSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α β ρ : ℝ), 0 < ρ →
  (∀ p : TwoSplitConeModel, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = (α, β) →
    ∃ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∀ η : ℝ, 0 < η → ∃ Ψ : TwoSplitConeModel → EuclideanSpace ℝ (Fin 4),
    (∀ p : TwoSplitConeModel, Ψ (p.1 + C.length, p.2) = Ψ p) ∧
    ∃ U : Set TwoSplitConeModel, IsOpen U ∧ twoSplitConeUnitAnnulus ⊆ U ∧
      ContDiffOn ℝ 1 Ψ U ∧
      ∀ p ∈ twoSplitConeUnitAnnulus, ∀ v : TwoSplitConeModel,
        |‖fderiv ℝ Ψ p v‖ ^ 2 - twoSplitConeQuadratic p v| ≤ η * ‖v‖ ^ 2

/-- **Child (chord rigidity of almost isometric annulus maps; Euclidean).** For
`0 < h ≤ 1/10` and `ε > 0` there is `η > 0` such that every map of the cone product into
`ℝ⁴`, `C¹` near the unit annulus with quadratic distortion at most `η` relative to the
flat cone metric there, moves the one-step and two-step chord lengths `2 sin (h/2)` and
`2 sin h` of the circle points at angles `j h` by at most `ε`. (Proof: on the wedge around
angle `(j + 1) h` the polar developing map is an isometry of the cone metric onto a
Euclidean ball of radius `1/2`; the composite is a `C¹` map of that ball with derivative
`L`-bi-Lipschitz, `L → 1` as `η → 0`, and the buffered comparison for local
diffeomorphisms gives `L`-bi-Lipschitz distances on the inner ball of radius `h`.) -/
def TwoSplitConeAnnulusChordRigidityStatement : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 / 10 → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (Ψ : TwoSplitConeModel → EuclideanSpace ℝ (Fin 4)) (U : Set TwoSplitConeModel),
      IsOpen U → twoSplitConeUnitAnnulus ⊆ U → ContDiffOn ℝ 1 Ψ U →
      (∀ p ∈ twoSplitConeUnitAnnulus, ∀ v : TwoSplitConeModel,
        |‖fderiv ℝ Ψ p v‖ ^ 2 - twoSplitConeQuadratic p v| ≤ η * ‖v‖ ^ 2) →
      ∀ j : ℕ,
        |‖Ψ (twoSplitConeCirclePoint h (j + 1)) - Ψ (twoSplitConeCirclePoint h j)‖ -
            2 * Real.sin (h / 2)| ≤ ε ∧
        |‖Ψ (twoSplitConeCirclePoint h (j + 2)) - Ψ (twoSplitConeCirclePoint h j)‖ -
            2 * Real.sin h| ≤ ε

/-! ## The polar developing map -/

/-- The polar developing map `(θ, r, u) ↦ (r cos θ, r sin θ, u)` of the cone product into
`ℝ⁴`; it is a local isometry from the flat cone metric. -/
def twoSplitConeDevelop (p : TwoSplitConeModel) : EuclideanSpace ℝ (Fin 4) :=
  (p.2.1 * Real.cos p.1) • EuclideanSpace.single 0 1 +
    (p.2.1 * Real.sin p.1) • EuclideanSpace.single 1 1 +
    p.2.2.1 • EuclideanSpace.single 2 1 + p.2.2.2 • EuclideanSpace.single 3 1

theorem twoSplitConeDevelop_apply (p : TwoSplitConeModel) :
    twoSplitConeDevelop p 0 = p.2.1 * Real.cos p.1 ∧
      twoSplitConeDevelop p 1 = p.2.1 * Real.sin p.1 ∧
      twoSplitConeDevelop p 2 = p.2.2.1 ∧ twoSplitConeDevelop p 3 = p.2.2.2 := by
  simp [twoSplitConeDevelop]

theorem euclidean4_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The first rotated planar coordinate about the angle `φ`. -/
def twoSplitConeRotA (φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 0 * Real.cos φ + x 1 * Real.sin φ

/-- The second rotated planar coordinate about the angle `φ`. -/
def twoSplitConeRotB (φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 1 * Real.cos φ - x 0 * Real.sin φ

/-- The local inverse of the developing map on the half-plane around the angle `φ`. -/
def twoSplitConeUndevelop (φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : TwoSplitConeModel :=
  (φ + Real.arctan (twoSplitConeRotB φ x / twoSplitConeRotA φ x),
    Real.sqrt (twoSplitConeRotA φ x ^ 2 + twoSplitConeRotB φ x ^ 2), x 2, x 3)

/-- The center `(cos φ, sin φ, 0, 0)` of the wedge ball. -/
def twoSplitConeCenter (φ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  twoSplitConeDevelop (φ, 1, 0, 0)

theorem twoSplitConeDevelop_undevelop {φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : 0 < twoSplitConeRotA φ x) :
    twoSplitConeDevelop (twoSplitConeUndevelop φ x) = x := by
  set a := twoSplitConeRotA φ x with hadef
  set b := twoSplitConeRotB φ x with hbdef
  set s := Real.sqrt (1 + (b / a) ^ 2) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 + (b / a) ^ 2 := Real.sq_sqrt (by positivity)
  have hr : Real.sqrt (a ^ 2 + b ^ 2) = a * s := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * s), mul_pow, hs2]
    congr 1
    field_simp
  have hc : Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (Real.arctan (b / a)) = a := by
    rw [hr, Real.cos_arctan, ← hsdef]
    field_simp
  have hsn : Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (Real.arctan (b / a)) = b := by
    rw [hr, Real.sin_arctan, ← hsdef]
    field_simp
  have hcs := Real.sin_sq_add_cos_sq φ
  obtain ⟨d0, d1, d2, d3⟩ := twoSplitConeDevelop_apply (twoSplitConeUndevelop φ x)
  have k0 : twoSplitConeDevelop (twoSplitConeUndevelop φ x) 0 = x 0 := by
    rw [d0]
    simp only [twoSplitConeUndevelop, ← hadef, ← hbdef]
    rw [Real.cos_add, mul_sub, ← mul_assoc, ← mul_assoc, mul_comm _ (Real.cos φ),
      mul_comm _ (Real.sin φ), mul_assoc, mul_assoc, hc, hsn, hadef, hbdef,
      twoSplitConeRotA, twoSplitConeRotB]
    linear_combination (x 0) * hcs
  have k1 : twoSplitConeDevelop (twoSplitConeUndevelop φ x) 1 = x 1 := by
    rw [d1]
    simp only [twoSplitConeUndevelop, ← hadef, ← hbdef]
    rw [Real.sin_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm _ (Real.sin φ),
      mul_comm _ (Real.cos φ), mul_assoc, mul_assoc, hc, hsn, hadef, hbdef,
      twoSplitConeRotA, twoSplitConeRotB]
    linear_combination (x 1) * hcs
  have k2 : twoSplitConeDevelop (twoSplitConeUndevelop φ x) 2 = x 2 := by
    rw [d2]; rfl
  have k3 : twoSplitConeDevelop (twoSplitConeUndevelop φ x) 3 = x 3 := by
    rw [d3]; rfl
  ext k
  fin_cases k
  · exact k0
  · exact k1
  · exact k2
  · exact k3

/-- On the unit circle, the local inverse recovers angles within `π/2` of `φ`. -/
theorem twoSplitConeUndevelop_develop {φ θ : ℝ} (h1 : -(Real.pi / 2) < θ - φ)
    (h2 : θ - φ < Real.pi / 2) :
    twoSplitConeUndevelop φ (twoSplitConeDevelop (θ, 1, 0, 0)) = (θ, 1, 0, 0) := by
  obtain ⟨e0, e1, e2, e3⟩ := twoSplitConeDevelop_apply (θ, 1, 0, 0)
  have ha : twoSplitConeRotA φ (twoSplitConeDevelop (θ, 1, 0, 0)) = Real.cos (θ - φ) := by
    rw [twoSplitConeRotA, e0, e1, Real.cos_sub]
    ring
  have hb : twoSplitConeRotB φ (twoSplitConeDevelop (θ, 1, 0, 0)) = Real.sin (θ - φ) := by
    rw [twoSplitConeRotB, e0, e1, Real.sin_sub]
    ring
  simp only [twoSplitConeUndevelop, ha, hb, e2, e3, ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan h1 h2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  ext <;> simp

/-- Unit-circle chords of the developing map. -/
theorem twoSplitConeDevelop_chord (a b : ℝ) :
    ‖twoSplitConeDevelop (a, 1, 0, 0) - twoSplitConeDevelop (b, 1, 0, 0)‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  obtain ⟨a0, a1, a2, a3⟩ := twoSplitConeDevelop_apply (a, 1, 0, 0)
  obtain ⟨b0, b1, b2, b3⟩ := twoSplitConeDevelop_apply (b, 1, 0, 0)
  have hsq : ‖twoSplitConeDevelop (a, 1, 0, 0) - twoSplitConeDevelop (b, 1, 0, 0)‖ ^ 2 =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    rw [euclidean4_norm_sq]
    simp only [PiLp.sub_apply, a0, a1, a2, a3, b0, b1, b2, b3]
    rw [mul_pow, sq_abs]
    set c := (a - b) / 2 with hcdef
    have hab : a - b = 2 * c := by rw [hcdef]; ring
    have h1 : Real.cos (a - b) = 1 - 2 * Real.sin c ^ 2 := by
      rw [hab, Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq c
    have h2 := Real.cos_sub a b
    linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b + 2 * h2 -
      2 * h1
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The derivative of the developing map is an isometry from the flat cone metric. -/
theorem twoSplitConeDevelop_hasFDerivAt (p : TwoSplitConeModel) :
    ∃ D' : TwoSplitConeModel →L[ℝ] EuclideanSpace ℝ (Fin 4),
      HasFDerivAt twoSplitConeDevelop D' p ∧
        ∀ v, ‖D' v‖ ^ 2 = twoSplitConeQuadratic p v := by
  let lθ : TwoSplitConeModel →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let lr : TwoSplitConeModel →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  let l1 : TwoSplitConeModel →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  let l2 : TwoSplitConeModel →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  have hθ : HasFDerivAt (fun q : TwoSplitConeModel => q.1) lθ p := lθ.hasFDerivAt
  have hr : HasFDerivAt (fun q : TwoSplitConeModel => q.2.1) lr p := lr.hasFDerivAt
  have h1 : HasFDerivAt (fun q : TwoSplitConeModel => q.2.2.1) l1 p := l1.hasFDerivAt
  have h2 : HasFDerivAt (fun q : TwoSplitConeModel => q.2.2.2) l2 p := l2.hasFDerivAt
  have hD := (((hr.mul hθ.cos).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
    ((hr.mul hθ.sin).smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)))).add
      (h1.smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) |>.add
      (h2.smul_const (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
  refine ⟨_, hD, fun v => ?_⟩
  rw [euclidean4_norm_sq]
  simp [lθ, lr, l1, l2, twoSplitConeQuadratic]
  linear_combination (v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2) * Real.sin_sq_add_cos_sq p.1

theorem twoSplitConeDevelop_differentiable : Differentiable ℝ twoSplitConeDevelop :=
  fun p => (twoSplitConeDevelop_hasFDerivAt p).choose_spec.1.differentiableAt

theorem twoSplitConeDevelop_fderiv_norm_sq (p v : TwoSplitConeModel) :
    ‖fderiv ℝ twoSplitConeDevelop p v‖ ^ 2 = twoSplitConeQuadratic p v := by
  obtain ⟨D', hD', hn⟩ := twoSplitConeDevelop_hasFDerivAt p
  rw [hD'.fderiv, hn]

/-- On `r ≥ 1/2` the flat cone metric dominates a quarter of the square norm. -/
theorem norm_sq_le_four_mul_twoSplitConeQuadratic {p : TwoSplitConeModel}
    (hp : 1 / 2 ≤ p.2.1) (v : TwoSplitConeModel) :
    ‖v‖ ^ 2 ≤ 4 * twoSplitConeQuadratic p v := by
  have hQ : twoSplitConeQuadratic p v =
      v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 := rfl
  have hp2 : 1 / 4 ≤ p.2.1 ^ 2 := by nlinarith
  have hθ : v.1 ^ 2 ≤ 4 * twoSplitConeQuadratic p v := by
    rw [hQ]; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2.1, sq_nonneg v.2.2.2]
  have hr : v.2.1 ^ 2 ≤ 4 * twoSplitConeQuadratic p v := by
    rw [hQ]; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2.1, sq_nonneg v.2.2.2]
  have h1 : v.2.2.1 ^ 2 ≤ 4 * twoSplitConeQuadratic p v := by
    rw [hQ]; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2.1, sq_nonneg v.2.2.2]
  have h2 : v.2.2.2 ^ 2 ≤ 4 * twoSplitConeQuadratic p v := by
    rw [hQ]; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2.1, sq_nonneg v.2.2.2]
  have hnn : 0 ≤ 4 * twoSplitConeQuadratic p v := by
    rw [hQ]; positivity
  have hv : ‖v‖ ≤ Real.sqrt (4 * twoSplitConeQuadratic p v) := by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨Real.abs_le_sqrt hθ, Real.abs_le_sqrt hr, Real.abs_le_sqrt h1, Real.abs_le_sqrt h2⟩
  calc ‖v‖ ^ 2 ≤ Real.sqrt (4 * twoSplitConeQuadratic p v) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv 2
    _ = 4 * twoSplitConeQuadratic p v := Real.sq_sqrt hnn

/-- The wedge ball of radius `1/2` about `(cos φ, sin φ, 0, 0)` is undeveloped into the unit
annulus, in the half-plane where the local inverse is valid. -/
theorem twoSplitConeUndevelop_mem_annulus {φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ Metric.ball (twoSplitConeCenter φ) (1 / 2)) :
    twoSplitConeUndevelop φ x ∈ twoSplitConeUnitAnnulus ∧ 1 / 2 < twoSplitConeRotA φ x := by
  obtain ⟨c0, c1, c2, c3⟩ := twoSplitConeDevelop_apply ((φ, 1, 0, 0) : TwoSplitConeModel)
  have hd : ‖x - twoSplitConeCenter φ‖ ^ 2 < 1 / 4 := by
    have := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at this
    nlinarith [norm_nonneg (x - twoSplitConeCenter φ)]
  rw [euclidean4_norm_sq] at hd
  simp only [twoSplitConeCenter, PiLp.sub_apply, c0, c1, c2, c3, one_mul, sub_zero] at hd
  have hcs := Real.sin_sq_add_cos_sq φ
  set a := twoSplitConeRotA φ x with hadef
  set b := twoSplitConeRotB φ x with hbdef
  have hid : (a - 1) ^ 2 + b ^ 2 = (x 0 - Real.cos φ) ^ 2 + (x 1 - Real.sin φ) ^ 2 := by
    rw [hadef, hbdef, twoSplitConeRotA, twoSplitConeRotB]
    linear_combination (x 0 ^ 2 + x 1 ^ 2 - 1) * hcs
  have hab : (a - 1) ^ 2 + b ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 1 / 4 := by linarith
  have ha1 : 1 / 2 < a := by nlinarith [sq_nonneg b, sq_nonneg (x 2), sq_nonneg (x 3)]
  have ha2 : a < 3 / 2 := by nlinarith [sq_nonneg b, sq_nonneg (x 2), sq_nonneg (x 3)]
  have hb : b ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (a - 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : x 2 ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b, sq_nonneg (x 3)]
  have h3 : x 3 ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b, sq_nonneg (x 2)]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ha1⟩
  · change 1 / 2 ≤ Real.sqrt (a ^ 2 + b ^ 2)
    calc (1 / 2 : ℝ) ≤ a := ha1.le
      _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  · change Real.sqrt (a ^ 2 + b ^ 2) ≤ 2
    calc Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  · change |x 2| ≤ 1 / 2
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · change |x 3| ≤ 1 / 2
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem twoSplitConeUndevelop_contDiffOn (φ : ℝ) :
    ContDiffOn ℝ 1 (twoSplitConeUndevelop φ) (Metric.ball (twoSplitConeCenter φ) (1 / 2)) := by
  have hp : ∀ k : Fin 4, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) => x k) :=
    fun k => (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  have hA : ContDiff ℝ 1 (twoSplitConeRotA φ) :=
    ((hp 0).mul contDiff_const).add ((hp 1).mul contDiff_const)
  have hB : ContDiff ℝ 1 (twoSplitConeRotB φ) :=
    ((hp 1).mul contDiff_const).sub ((hp 0).mul contDiff_const)
  have hpos : ∀ x ∈ Metric.ball (twoSplitConeCenter φ) (1 / 2), 0 < twoSplitConeRotA φ x :=
    fun x hx => (one_half_pos).trans (twoSplitConeUndevelop_mem_annulus hx).2
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ((hp 2).contDiffOn.prodMk (hp 3).contDiffOn))
  · exact contDiffOn_const.add (Real.contDiff_arctan.comp_contDiffOn
      (hB.contDiffOn.div hA.contDiffOn fun x hx => (hpos x hx).ne'))
  · exact ((hA.pow 2).add (hB.pow 2)).contDiffOn.sqrt fun x hx => by
      have := hpos x hx
      positivity

/-- The derivative of the local inverse is a right inverse of the developing derivative. -/
theorem twoSplitConeDevelop_fderiv_undevelop {φ : ℝ} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ Metric.ball (twoSplitConeCenter φ) (1 / 2)) (w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ twoSplitConeDevelop (twoSplitConeUndevelop φ z)
      (fderiv ℝ (twoSplitConeUndevelop φ) z w) = w := by
  have hdiff : DifferentiableAt ℝ (twoSplitConeUndevelop φ) z :=
    ((twoSplitConeUndevelop_contDiffOn φ).differentiableOn one_ne_zero z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hev : (twoSplitConeDevelop ∘ twoSplitConeUndevelop φ) =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
    exact twoSplitConeDevelop_undevelop
      ((one_half_pos).trans (twoSplitConeUndevelop_mem_annulus hx).2)
  have h1 := (twoSplitConeDevelop_differentiable (twoSplitConeUndevelop φ z)).hasFDerivAt.comp
    z hdiff.hasFDerivAt
  have h2 : HasFDerivAt (twoSplitConeDevelop ∘ twoSplitConeUndevelop φ)
      (ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).congr_of_eventuallyEq hev
  have := h1.unique h2
  exact DFunLike.congr_fun this w

/-- **Child (buffered lower Lipschitz bound for local diffeomorphisms; Euclidean).** A `C¹`
map of Euclidean space whose derivative is `L`-bi-Lipschitz on the closed ball of radius
`R` about `c` satisfies the lower distance bound `‖a - b‖ ≤ L ‖f a - f b‖` on the closed
ball of radius `r`, when `3 L² r < R`. (Proof: by the inverse function theorem `f` is a
local diffeomorphism there; radial segments from `f c` of length `< R / L` lift from `c`
inside the ball, the lifts define a continuous inverse branch on `B(f c, R / L)`, which by
homotopy lifting inverts `f` on the closed `r`-ball; lifting the segment `[f a, f b]`
along this branch gives a path of length at most `L ‖f a - f b‖` from `a` to `b`.) This is
the Euclidean case of the buffered comparison for partial diffeomorphisms, without a
prior injectivity hypothesis. -/
def EuclideanBufferedLowerLipschitzStatement : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) (r R L : ℝ),
    IsOpen U → Metric.closedBall c R ⊆ U → ContDiffOn ℝ 1 f U → 1 ≤ L → 0 ≤ r →
    3 * L ^ 2 * r < R →
    (∀ z ∈ Metric.closedBall c R, ∀ w : EuclideanSpace ℝ (Fin n),
      ‖w‖ ≤ L * ‖fderiv ℝ f z w‖ ∧ ‖fderiv ℝ f z w‖ ≤ L * ‖w‖) →
    ∀ a ∈ Metric.closedBall c r, ∀ b ∈ Metric.closedBall c r, ‖a - b‖ ≤ L * ‖f a - f b‖

/-- **Chord rigidity over the buffered lower bound.** -/
theorem twoSplitConeAnnulusChordRigidity_of_bufferedLower
    (hG1 : EuclideanBufferedLowerLipschitzStatement) :
    TwoSplitConeAnnulusChordRigidityStatement := by
  intro h hh h10 ε hε
  set κ : ℝ := min (ε / 2) (1 / 10) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ ≤ 1 / 10 := min_le_right _ _
  have hκε : κ ≤ ε / 2 := min_le_left _ _
  refine ⟨κ / 4, by positivity, ?_⟩
  intro Ψ U hU hAU hΨ hdist j
  set φ : ℝ := ((j : ℝ) + 1) * h with hφdef
  set c := twoSplitConeCenter φ with hcdef
  set F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    Ψ ∘ twoSplitConeUndevelop φ with hFdef
  set L : ℝ := 1 + κ with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hFC1 : ContDiffOn ℝ 1 F (Metric.ball c (1 / 2)) :=
    hΨ.comp (twoSplitConeUndevelop_contDiffOn φ)
      (fun x hx => hAU (twoSplitConeUndevelop_mem_annulus hx).1)
  have hRsub : Metric.closedBall c (9 / 20) ⊆ Metric.ball c (1 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hder : ∀ z ∈ Metric.closedBall c (9 / 20), ∀ w : EuclideanSpace ℝ (Fin 4),
      ‖w‖ ≤ L * ‖fderiv ℝ F z w‖ ∧ ‖fderiv ℝ F z w‖ ≤ L * ‖w‖ := by
    intro z hz w
    have hzb := hRsub hz
    obtain ⟨hpA, -⟩ := twoSplitConeUndevelop_mem_annulus hzb
    set p := twoSplitConeUndevelop φ z with hpdef
    have hdiffInv : DifferentiableAt ℝ (twoSplitConeUndevelop φ) z :=
      ((twoSplitConeUndevelop_contDiffOn φ).differentiableOn one_ne_zero z hzb).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzb)
    have hdiffΨ : DifferentiableAt ℝ Ψ p :=
      (hΨ.differentiableOn one_ne_zero p (hAU hpA)).differentiableAt (hU.mem_nhds (hAU hpA))
    set v := fderiv ℝ (twoSplitConeUndevelop φ) z w with hvdef
    have hFv : fderiv ℝ F z w = fderiv ℝ Ψ p v := by
      rw [hFdef, fderiv_comp z hdiffΨ hdiffInv]
      rfl
    have hQ : twoSplitConeQuadratic p v = ‖w‖ ^ 2 := by
      rw [← twoSplitConeDevelop_fderiv_norm_sq, hpdef, hvdef,
        twoSplitConeDevelop_fderiv_undevelop hzb]
    have hvQ := norm_sq_le_four_mul_twoSplitConeQuadratic hpA.1 v
    have hd := hdist p hpA v
    rw [hQ] at hd hvQ
    rw [hFv]
    set a := ‖fderiv ℝ Ψ p v‖ with hadef
    have ha0 : 0 ≤ a := norm_nonneg _
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have hlo : (1 - κ) * ‖w‖ ^ 2 ≤ a ^ 2 := by
      have := (abs_le.mp hd).1
      nlinarith
    have hhi : a ^ 2 ≤ (1 + κ) * ‖w‖ ^ 2 := by
      have := (abs_le.mp hd).2
      nlinarith
    constructor
    · have hsq : ‖w‖ ^ 2 ≤ (L * a) ^ 2 := by
        have hL : 1 ≤ L ^ 2 * (1 - κ) := by
          have hk : 0 ≤ κ * (1 - κ - κ ^ 2) := mul_nonneg hκ.le (by nlinarith)
          rw [hLdef]; nlinarith
        calc ‖w‖ ^ 2 ≤ L ^ 2 * (1 - κ) * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
          _ ≤ L ^ 2 * a ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
          _ = (L * a) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ hw0 (by positivity) two_ne_zero).mp hsq
    · have hsq : a ^ 2 ≤ (L * ‖w‖) ^ 2 := by
        calc a ^ 2 ≤ (1 + κ) * ‖w‖ ^ 2 := hhi
          _ ≤ L ^ 2 * ‖w‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            rw [hLdef]; nlinarith
          _ = (L * ‖w‖) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ ha0 (by positivity) two_ne_zero).mp hsq
  have hbuf : 3 * L ^ 2 * h < 9 / 20 := by
    have : L ^ 2 ≤ 121 / 100 := by rw [hLdef]; nlinarith
    nlinarith
  -- the chord comparison for circle points near the wedge center
  have key : ∀ k₁ k₂ : ℕ, |(k₁ : ℝ) * h - φ| ≤ h → |(k₂ : ℝ) * h - φ| ≤ h →
      |‖Ψ (twoSplitConeCirclePoint h k₁) - Ψ (twoSplitConeCirclePoint h k₂)‖ -
        ‖twoSplitConeDevelop (twoSplitConeCirclePoint h k₁) -
          twoSplitConeDevelop (twoSplitConeCirclePoint h k₂)‖| ≤ ε := by
    have hmem : ∀ k : ℕ, |(k : ℝ) * h - φ| ≤ h →
        twoSplitConeDevelop (twoSplitConeCirclePoint h k) ∈ Metric.closedBall c h ∧
          F (twoSplitConeDevelop (twoSplitConeCirclePoint h k)) =
            Ψ (twoSplitConeCirclePoint h k) := by
      intro k hk
      have hpi : h < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor
      · rw [Metric.mem_closedBall, dist_eq_norm, hcdef, twoSplitConeCenter,
          twoSplitConeCirclePoint, twoSplitConeDevelop_chord]
        have := Real.abs_sin_le_abs (x := ((k : ℝ) * h - φ) / 2)
        rw [abs_div, abs_two] at this
        linarith
      · rw [hFdef, Function.comp_apply, twoSplitConeCirclePoint,
          twoSplitConeUndevelop_develop (by linarith [(abs_le.mp hk).1])
            (by linarith [(abs_le.mp hk).2])]
    intro k₁ k₂ hk₁ hk₂
    obtain ⟨hx₁, hF₁⟩ := hmem k₁ hk₁
    obtain ⟨hx₂, hF₂⟩ := hmem k₂ hk₂
    set x₁ := twoSplitConeDevelop (twoSplitConeCirclePoint h k₁)
    set x₂ := twoSplitConeDevelop (twoSplitConeCirclePoint h k₂)
    rw [← hF₁, ← hF₂]
    have hlow := hG1 4 F (Metric.ball c (1 / 2)) c h (9 / 20) L Metric.isOpen_ball hRsub hFC1
      hL1 hh.le hbuf hder x₁ hx₁ x₂ hx₂
    have hsR : ∀ x ∈ Metric.closedBall c h, x ∈ Metric.closedBall c (9 / 20) :=
      fun x hx => Metric.closedBall_subset_closedBall (by linarith) hx
    have hup : ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖ := by
      refine (convex_closedBall c (9 / 20)).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hFC1.differentiableOn one_ne_zero x (hRsub hx)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hRsub hx)))
        (fun x hx => ContinuousLinearMap.opNorm_le_bound _ (by linarith)
          (fun w => (hder x hx w).2)) (hsR x₂ hx₂) (hsR x₁ hx₁)
    have hd : ‖x₁ - x₂‖ ≤ 2 * h := by
      have e1 := Metric.mem_closedBall.mp hx₁
      have e2 := Metric.mem_closedBall.mp hx₂
      rw [dist_eq_norm] at e1 e2
      calc ‖x₁ - x₂‖ = ‖(x₁ - c) - (x₂ - c)‖ := by congr 1; abel
        _ ≤ ‖x₁ - c‖ + ‖x₂ - c‖ := norm_sub_le _ _
        _ ≤ 2 * h := by linarith
    have hd0 : 0 ≤ ‖x₁ - x₂‖ := norm_nonneg _
    have hD0 : 0 ≤ ‖F x₁ - F x₂‖ := norm_nonneg _
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hc : ∀ a : ℕ, ∀ k : ℕ, k ≤ 2 →
      ‖twoSplitConeDevelop (twoSplitConeCirclePoint h (a + k)) -
          twoSplitConeDevelop (twoSplitConeCirclePoint h a)‖ =
        2 * Real.sin (k * h / 2) := by
    intro a k hk
    rw [twoSplitConeCirclePoint, twoSplitConeCirclePoint, twoSplitConeDevelop_chord]
    push_cast
    rw [show ((a : ℝ) + k) * h - a * h = k * h by ring]
    rw [abs_of_nonneg]
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    nlinarith [Real.pi_gt_three]
  have hj0 : |(j : ℝ) * h - φ| ≤ h := by
    rw [hφdef, show (j : ℝ) * h - ((j : ℝ) + 1) * h = -h by ring, abs_neg, abs_of_pos hh]
  have hj1 : |((j + 1 : ℕ) : ℝ) * h - φ| ≤ h := by
    push_cast
    rw [hφdef, sub_self, abs_zero]
    exact hh.le
  have hj2 : |((j + 2 : ℕ) : ℝ) * h - φ| ≤ h := by
    push_cast
    rw [hφdef, show ((j : ℝ) + 2) * h - ((j : ℝ) + 1) * h = h by ring, abs_of_pos hh]
  constructor
  · have := key (j + 1) j hj1 hj0
    rw [hc j 1 (by norm_num)] at this
    simpa using this
  · have := key (j + 2) j hj2 hj0
    rw [hc j 2 (by norm_num)] at this
    simpa [mul_div_assoc] using this

/-! ## Assembly -/

/-- **Floor chords over the annulus charts and the chord rigidity.** -/
theorem twoSplitConeFloorChords_of_children
    (hCharts : TwoSplitConeAnnulusChartsStatement.{u} E)
    (hRigid : TwoSplitConeAnnulusChordRigidityStatement) :
    TwoSplitConeFloorChordsStatement.{u} E := by
  intro hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray
  have hℓ := C.length_pos
  set m : ℕ := ⌈10 * C.length⌉₊ + 1 with hmdef
  have hm : 0 < m := Nat.succ_pos _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set h : ℝ := C.length / (2 * m) with hhdef
  have hh : 0 < h := by positivity
  have hh10 : h ≤ 1 / 10 := by
    have hc : 10 * C.length ≤ (⌈10 * C.length⌉₊ : ℝ) := Nat.le_ceil _
    have hmR : (m : ℝ) = (⌈10 * C.length⌉₊ : ℝ) + 1 := by
      rw [hmdef]; push_cast; ring
    rw [hhdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hstep : (2 * m : ℝ) * h = C.length := by
    rw [hhdef]; field_simp
  -- the error sequence and the maps
  have hηex : ∀ i : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ (Ψ : TwoSplitConeModel → EuclideanSpace ℝ (Fin 4)) (U : Set TwoSplitConeModel),
        IsOpen U → twoSplitConeUnitAnnulus ⊆ U → ContDiffOn ℝ 1 Ψ U →
        (∀ p ∈ twoSplitConeUnitAnnulus, ∀ v : TwoSplitConeModel,
          |‖fderiv ℝ Ψ p v‖ ^ 2 - twoSplitConeQuadratic p v| ≤ η * ‖v‖ ^ 2) →
        ∀ j : ℕ,
          |‖Ψ (twoSplitConeCirclePoint h (j + 1)) - Ψ (twoSplitConeCirclePoint h j)‖ -
              2 * Real.sin (h / 2)| ≤ 1 / ((i : ℝ) + 1) ∧
          |‖Ψ (twoSplitConeCirclePoint h (j + 2)) - Ψ (twoSplitConeCirclePoint h j)‖ -
              2 * Real.sin h| ≤ 1 / ((i : ℝ) + 1) :=
    fun i => hRigid h hh hh10 _ (by positivity)
  choose η hη hηspec using hηex
  have hΨex := fun i => hCharts hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray (η i) (hη i)
  choose Ψ hper U hU hAU hsm hdist using hΨex
  have hchord := fun i => hηspec i (Ψ i) (U i) (hU i) (hAU i) (hsm i) (hdist i)
  refine ⟨m, hm, fun i j => Ψ i (twoSplitConeCirclePoint h j), ?_, ?_, ?_⟩
  · intro i j
    have : twoSplitConeCirclePoint h (j + 2 * m) =
        ((twoSplitConeCirclePoint h j).1 + C.length, (twoSplitConeCirclePoint h j).2) := by
      simp only [twoSplitConeCirclePoint]
      push_cast
      rw [← hstep]
      ring_nf
    simp only [this, hper]
  · intro j
    have hlim : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← hhdef]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim)
    rw [Real.norm_eq_abs]
    exact (hchord i j).1
  · intro j
    have hlim : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← hhdef]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim)
    rw [Real.norm_eq_abs]
    exact (hchord i j).2

/-- **Floor chords over the annulus charts and the Euclidean buffered lower bound.** -/
theorem twoSplitConeFloorChords_of_charts_bufferedLower
    (hCharts : TwoSplitConeAnnulusChartsStatement.{u} E)
    (hG1 : EuclideanBufferedLowerLipschitzStatement) :
    TwoSplitConeFloorChordsStatement.{u} E :=
  twoSplitConeFloorChords_of_children hCharts
    (twoSplitConeAnnulusChordRigidity_of_bufferedLower hG1)

end RicciFlow.Bamler.Structure
