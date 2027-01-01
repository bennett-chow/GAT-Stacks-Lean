/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173CompletenessGen
import RicciFlow.Analysis.Calculus.BufferedLowerLipschitz

/-! # Floor chords for the cone-link test in Proposition 17.3, `k` split coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (lines 7336–7345). The port of `Prop173ConeFloorChords` from
`ℝ²` to `ℝ^k` split coordinates.

The polar developing map `(θ, r, u) ↦ ((r cos θ, r sin θ), u)` takes the cone product
`C(S¹_ℓ) × ℝ^k` into `ℝ² × ℝ^k = ℝ^{Fin 2 ⊕ Fin k}` (`NSplitConeTarget k`). The annulus
charts are the child `NSplitConeAnnulusChartsStatementGen` (proved in
`Prop173ConeAnnulusChartsGen`).

Proved here: the polar developing map calculus, the chord rigidity
(`nSplitConeAnnulusChordRigidityGen`, from the buffered lower Lipschitz bound in finite
dimensional normed spaces) and the floor chords over the annulus charts
(`nSplitConeFloorChordsGen_of_charts`).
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

/-! ## The unit annulus, the circle points and the target -/

/-- The closed unit annulus `1/2 ≤ r ≤ 2`, `|u| ≤ 1/2` of the cone product, for all angles. -/
def nSplitConeUnitAnnulus (k : ℕ) : Set (NSplitConeModel k) :=
  {p | 1 / 2 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧ ‖p.2.2‖ ≤ 1 / 2}

/-- The point at angle `j h` on the unit circle `{r = 1, u = 0}`. -/
def nSplitConeCirclePoint (k : ℕ) (h : ℝ) (j : ℕ) : NSplitConeModel k :=
  ((j : ℝ) * h, 1, 0)

/-- The Euclidean target `ℝ² × ℝ^k = ℝ^{Fin 2 ⊕ Fin k}` of the developing map. -/
abbrev NSplitConeTarget (k : ℕ) : Type := EuclideanSpace ℝ (Fin 2 ⊕ Fin k)

theorem finrank_nSplitConeTarget (k : ℕ) : Module.finrank ℝ (NSplitConeTarget k) = k + 2 := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The `ℝ^k` factor of the target. -/
def nSplitConeEmbedU (k : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] NSplitConeTarget k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (Sum.elim (0 : Fin 2 → ℝ) (WithLp.ofLp u))
      map_add' := fun u v => by
        ext i
        rcases i with i | j <;> simp
      map_smul' := fun c u => by
        ext i
        rcases i with i | j <;> simp }

/-- The projection of the target onto its `ℝ^k` factor. -/
def nSplitConeProjU (k : ℕ) : NSplitConeTarget k →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun j => x (Sum.inr j))
      map_add' := fun u v => by
        ext j
        simp
      map_smul' := fun c u => by
        ext j
        simp }

@[simp] theorem nSplitConeEmbedU_inl {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (i : Fin 2) :
    nSplitConeEmbedU k u (Sum.inl i) = 0 := by
  simp [nSplitConeEmbedU]

@[simp] theorem nSplitConeEmbedU_inr {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    nSplitConeEmbedU k u (Sum.inr j) = u j := by
  simp [nSplitConeEmbedU]

@[simp] theorem nSplitConeProjU_apply {k : ℕ} (x : NSplitConeTarget k) (j : Fin k) :
    nSplitConeProjU k x j = x (Sum.inr j) := by
  simp [nSplitConeProjU]

@[simp] theorem nSplitConeProjU_embedU {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    nSplitConeProjU k (nSplitConeEmbedU k u) = u := by
  ext j
  simp

@[simp] theorem nSplitConeProjU_single_inl {k : ℕ} (i : Fin 2) (c : ℝ) :
    nSplitConeProjU k (EuclideanSpace.single (Sum.inl i) c) = 0 := by
  ext j
  simp

theorem nSplitConeTarget_norm_sq {k : ℕ} (x : NSplitConeTarget k) :
    ‖x‖ ^ 2 = x (Sum.inl 0) ^ 2 + x (Sum.inl 1) ^ 2 + ‖nSplitConeProjU k x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq (nSplitConeProjU k x),
    Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [nSplitConeProjU_apply]

/-! ## The polar developing map -/

/-- The polar developing map `(θ, r, u) ↦ ((r cos θ, r sin θ), u)`; a local isometry from the
flat cone metric. -/
def nSplitConeDevelop {k : ℕ} (p : NSplitConeModel k) : NSplitConeTarget k :=
  (p.2.1 * Real.cos p.1) • EuclideanSpace.single (Sum.inl 0) 1 +
    (p.2.1 * Real.sin p.1) • EuclideanSpace.single (Sum.inl 1) 1 + nSplitConeEmbedU k p.2.2

theorem nSplitConeDevelop_apply {k : ℕ} (p : NSplitConeModel k) :
    nSplitConeDevelop p (Sum.inl 0) = p.2.1 * Real.cos p.1 ∧
      nSplitConeDevelop p (Sum.inl 1) = p.2.1 * Real.sin p.1 ∧
      ∀ j, nSplitConeDevelop p (Sum.inr j) = p.2.2 j := by
  refine ⟨?_, ?_, fun j => ?_⟩ <;> simp [nSplitConeDevelop]

@[simp] theorem nSplitConeProjU_develop {k : ℕ} (p : NSplitConeModel k) :
    nSplitConeProjU k (nSplitConeDevelop p) = p.2.2 := by
  simp [nSplitConeDevelop]

/-- The first rotated planar coordinate about the angle `φ`. -/
def nSplitConeRotA {k : ℕ} (φ : ℝ) (x : NSplitConeTarget k) : ℝ :=
  x (Sum.inl 0) * Real.cos φ + x (Sum.inl 1) * Real.sin φ

/-- The second rotated planar coordinate about the angle `φ`. -/
def nSplitConeRotB {k : ℕ} (φ : ℝ) (x : NSplitConeTarget k) : ℝ :=
  x (Sum.inl 1) * Real.cos φ - x (Sum.inl 0) * Real.sin φ

/-- The local inverse of the developing map on the half-space around the angle `φ`. -/
def nSplitConeUndevelop {k : ℕ} (φ : ℝ) (x : NSplitConeTarget k) : NSplitConeModel k :=
  (φ + Real.arctan (nSplitConeRotB φ x / nSplitConeRotA φ x),
    Real.sqrt (nSplitConeRotA φ x ^ 2 + nSplitConeRotB φ x ^ 2), nSplitConeProjU k x)

/-- The center `((cos φ, sin φ), 0)` of the wedge ball. -/
def nSplitConeCenter (k : ℕ) (φ : ℝ) : NSplitConeTarget k :=
  nSplitConeDevelop ((φ, 1, 0) : NSplitConeModel k)

theorem nSplitConeDevelop_undevelop {k : ℕ} {φ : ℝ} {x : NSplitConeTarget k}
    (ha : 0 < nSplitConeRotA φ x) :
    nSplitConeDevelop (nSplitConeUndevelop φ x) = x := by
  set a := nSplitConeRotA φ x with hadef
  set b := nSplitConeRotB φ x with hbdef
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
  obtain ⟨d0, d1, d2⟩ := nSplitConeDevelop_apply (nSplitConeUndevelop φ x)
  have k0 : nSplitConeDevelop (nSplitConeUndevelop φ x) (Sum.inl 0) = x (Sum.inl 0) := by
    rw [d0]
    simp only [nSplitConeUndevelop, ← hadef, ← hbdef]
    rw [Real.cos_add, mul_sub, ← mul_assoc, ← mul_assoc, mul_comm _ (Real.cos φ),
      mul_comm _ (Real.sin φ), mul_assoc, mul_assoc, hc, hsn, hadef, hbdef,
      nSplitConeRotA, nSplitConeRotB]
    linear_combination (x (Sum.inl 0)) * hcs
  have k1 : nSplitConeDevelop (nSplitConeUndevelop φ x) (Sum.inl 1) = x (Sum.inl 1) := by
    rw [d1]
    simp only [nSplitConeUndevelop, ← hadef, ← hbdef]
    rw [Real.sin_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm _ (Real.sin φ),
      mul_comm _ (Real.cos φ), mul_assoc, mul_assoc, hc, hsn, hadef, hbdef,
      nSplitConeRotA, nSplitConeRotB]
    linear_combination (x (Sum.inl 1)) * hcs
  ext i
  rcases i with i | j
  · fin_cases i
    · exact k0
    · exact k1
  · rw [d2 j]
    exact nSplitConeProjU_apply x j

/-- On the unit circle, the local inverse recovers angles within `π/2` of `φ`. -/
theorem nSplitConeUndevelop_develop {k : ℕ} {φ θ : ℝ} (h1 : -(Real.pi / 2) < θ - φ)
    (h2 : θ - φ < Real.pi / 2) :
    nSplitConeUndevelop φ (nSplitConeDevelop ((θ, 1, 0) : NSplitConeModel k)) =
      ((θ, 1, 0) : NSplitConeModel k) := by
  obtain ⟨e0, e1, -⟩ := nSplitConeDevelop_apply ((θ, 1, 0) : NSplitConeModel k)
  have ha : nSplitConeRotA φ (nSplitConeDevelop ((θ, 1, 0) : NSplitConeModel k)) =
      Real.cos (θ - φ) := by
    rw [nSplitConeRotA, e0, e1, Real.cos_sub]
    ring
  have hb : nSplitConeRotB φ (nSplitConeDevelop ((θ, 1, 0) : NSplitConeModel k)) =
      Real.sin (θ - φ) := by
    rw [nSplitConeRotB, e0, e1, Real.sin_sub]
    ring
  simp only [nSplitConeUndevelop, ha, hb, nSplitConeProjU_develop, ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan h1 h2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  ext <;> simp

/-- Unit-circle chords of the developing map. -/
theorem nSplitConeDevelop_chord {k : ℕ} (a b : ℝ) :
    ‖nSplitConeDevelop ((a, 1, 0) : NSplitConeModel k) -
        nSplitConeDevelop ((b, 1, 0) : NSplitConeModel k)‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  obtain ⟨a0, a1, -⟩ := nSplitConeDevelop_apply ((a, 1, 0) : NSplitConeModel k)
  obtain ⟨b0, b1, -⟩ := nSplitConeDevelop_apply ((b, 1, 0) : NSplitConeModel k)
  have hsq : ‖nSplitConeDevelop ((a, 1, 0) : NSplitConeModel k) -
      nSplitConeDevelop ((b, 1, 0) : NSplitConeModel k)‖ ^ 2 =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    rw [nSplitConeTarget_norm_sq]
    simp only [PiLp.sub_apply, map_sub, nSplitConeProjU_develop, a0, a1, b0, b1, sub_self,
      norm_zero, one_mul]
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
theorem nSplitConeDevelop_hasFDerivAt {k : ℕ} (p : NSplitConeModel k) :
    ∃ D' : NSplitConeModel k →L[ℝ] NSplitConeTarget k,
      HasFDerivAt nSplitConeDevelop D' p ∧ ∀ v, ‖D' v‖ ^ 2 = nSplitConeQuadratic p v := by
  let lθ : NSplitConeModel k →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin k))
  let lr : NSplitConeModel k →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin k)))
  let lu : NSplitConeModel k →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin k)))
  have hθ : HasFDerivAt (fun q : NSplitConeModel k => q.1) lθ p := lθ.hasFDerivAt
  have hr : HasFDerivAt (fun q : NSplitConeModel k => q.2.1) lr p := lr.hasFDerivAt
  have hu : HasFDerivAt (fun q : NSplitConeModel k => nSplitConeEmbedU k q.2.2)
      ((nSplitConeEmbedU k).comp lu) p := ((nSplitConeEmbedU k).comp lu).hasFDerivAt
  have hD := (((hr.mul hθ.cos).smul_const
    (EuclideanSpace.single (Sum.inl 0 : Fin 2 ⊕ Fin k) (1 : ℝ))).add
    ((hr.mul hθ.sin).smul_const
      (EuclideanSpace.single (Sum.inl 1 : Fin 2 ⊕ Fin k) (1 : ℝ)))).add hu
  refine ⟨_, hD, fun v => ?_⟩
  rw [nSplitConeTarget_norm_sq]
  simp [lθ, lr, lu, nSplitConeQuadratic]
  linear_combination (v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2) * Real.sin_sq_add_cos_sq p.1

theorem nSplitConeDevelop_differentiable {k : ℕ} :
    Differentiable ℝ (nSplitConeDevelop (k := k)) :=
  fun p => (nSplitConeDevelop_hasFDerivAt p).choose_spec.1.differentiableAt

theorem nSplitConeDevelop_fderiv_norm_sq {k : ℕ} (p v : NSplitConeModel k) :
    ‖fderiv ℝ nSplitConeDevelop p v‖ ^ 2 = nSplitConeQuadratic p v := by
  obtain ⟨D', hD', hn⟩ := nSplitConeDevelop_hasFDerivAt p
  rw [hD'.fderiv, hn]

/-- On `r ≥ 1/2` the flat cone metric dominates a quarter of the square norm. -/
theorem norm_sq_le_four_mul_nSplitConeQuadratic {k : ℕ} {p : NSplitConeModel k}
    (hp : 1 / 2 ≤ p.2.1) (v : NSplitConeModel k) :
    ‖v‖ ^ 2 ≤ 4 * nSplitConeQuadratic p v := by
  have hQ : nSplitConeQuadratic p v = v.2.1 ^ 2 + p.2.1 ^ 2 * v.1 ^ 2 + ‖v.2.2‖ ^ 2 := rfl
  have hp2 : 1 / 4 ≤ p.2.1 ^ 2 := by nlinarith
  have hθ : v.1 ^ 2 ≤ 4 * nSplitConeQuadratic p v := by
    rw [hQ]; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg ‖v.2.2‖]
  have hr : v.2.1 ^ 2 ≤ 4 * nSplitConeQuadratic p v := by
    rw [hQ]; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg ‖v.2.2‖]
  have h1 : ‖v.2.2‖ ^ 2 ≤ 4 * nSplitConeQuadratic p v := by
    rw [hQ]; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg ‖v.2.2‖]
  have hnn : 0 ≤ 4 * nSplitConeQuadratic p v := by
    rw [hQ]; positivity
  have hv : ‖v‖ ≤ Real.sqrt (4 * nSplitConeQuadratic p v) := by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    refine ⟨Real.abs_le_sqrt hθ, Real.abs_le_sqrt hr, ?_⟩
    rw [← abs_norm]
    exact Real.abs_le_sqrt h1
  calc ‖v‖ ^ 2 ≤ Real.sqrt (4 * nSplitConeQuadratic p v) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv 2
    _ = 4 * nSplitConeQuadratic p v := Real.sq_sqrt hnn

/-- The wedge ball of radius `1/2` about `((cos φ, sin φ), 0)` is undeveloped into the unit
annulus, in the half-space where the local inverse is valid. -/
theorem nSplitConeUndevelop_mem_annulus {k : ℕ} {φ : ℝ} {x : NSplitConeTarget k}
    (hx : x ∈ Metric.ball (nSplitConeCenter k φ) (1 / 2)) :
    nSplitConeUndevelop φ x ∈ nSplitConeUnitAnnulus k ∧ 1 / 2 < nSplitConeRotA φ x := by
  obtain ⟨c0, c1, -⟩ := nSplitConeDevelop_apply ((φ, 1, 0) : NSplitConeModel k)
  have hd : ‖x - nSplitConeCenter k φ‖ ^ 2 < 1 / 4 := by
    have := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at this
    nlinarith [norm_nonneg (x - nSplitConeCenter k φ)]
  rw [nSplitConeTarget_norm_sq] at hd
  simp only [nSplitConeCenter, PiLp.sub_apply, map_sub, nSplitConeProjU_develop, c0, c1,
    one_mul, sub_zero] at hd
  have hcs := Real.sin_sq_add_cos_sq φ
  set a := nSplitConeRotA φ x with hadef
  set b := nSplitConeRotB φ x with hbdef
  have hid : (a - 1) ^ 2 + b ^ 2 =
      (x (Sum.inl 0) - Real.cos φ) ^ 2 + (x (Sum.inl 1) - Real.sin φ) ^ 2 := by
    rw [hadef, hbdef, nSplitConeRotA, nSplitConeRotB]
    linear_combination (x (Sum.inl 0) ^ 2 + x (Sum.inl 1) ^ 2 - 1) * hcs
  have hab : (a - 1) ^ 2 + b ^ 2 + ‖nSplitConeProjU k x‖ ^ 2 < 1 / 4 := by linarith
  have ha1 : 1 / 2 < a := by nlinarith [sq_nonneg b, sq_nonneg ‖nSplitConeProjU k x‖]
  have hb : b ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (a - 1), sq_nonneg ‖nSplitConeProjU k x‖]
  have h2 : ‖nSplitConeProjU k x‖ ^ 2 < 1 / 4 := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have ha2 : a < 3 / 2 := by nlinarith [sq_nonneg b, sq_nonneg ‖nSplitConeProjU k x‖]
  refine ⟨⟨?_, ?_, ?_⟩, ha1⟩
  · change 1 / 2 ≤ Real.sqrt (a ^ 2 + b ^ 2)
    calc (1 / 2 : ℝ) ≤ a := ha1.le
      _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  · change Real.sqrt (a ^ 2 + b ^ 2) ≤ 2
    calc Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  · change ‖nSplitConeProjU k x‖ ≤ 1 / 2
    nlinarith [norm_nonneg (nSplitConeProjU k x)]

theorem nSplitConeUndevelop_contDiffOn {k : ℕ} (φ : ℝ) :
    ContDiffOn ℝ 1 (nSplitConeUndevelop (k := k) φ)
      (Metric.ball (nSplitConeCenter k φ) (1 / 2)) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ 1 (fun x : NSplitConeTarget k => x (Sum.inl i)) :=
    fun i => (EuclideanSpace.proj (Sum.inl i) : NSplitConeTarget k →L[ℝ] ℝ).contDiff
  have hA : ContDiff ℝ 1 (nSplitConeRotA (k := k) φ) :=
    ((hp 0).mul contDiff_const).add ((hp 1).mul contDiff_const)
  have hB : ContDiff ℝ 1 (nSplitConeRotB (k := k) φ) :=
    ((hp 1).mul contDiff_const).sub ((hp 0).mul contDiff_const)
  have hpos : ∀ x ∈ Metric.ball (nSplitConeCenter k φ) (1 / 2), 0 < nSplitConeRotA φ x :=
    fun x hx => (one_half_pos).trans (nSplitConeUndevelop_mem_annulus hx).2
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ (nSplitConeProjU k).contDiff.contDiffOn)
  · exact contDiffOn_const.add (Real.contDiff_arctan.comp_contDiffOn
      (hB.contDiffOn.div hA.contDiffOn fun x hx => (hpos x hx).ne'))
  · exact ((hA.pow 2).add (hB.pow 2)).contDiffOn.sqrt fun x hx => by
      have := hpos x hx
      positivity

/-- The derivative of the local inverse is a right inverse of the developing derivative. -/
theorem nSplitConeDevelop_fderiv_undevelop {k : ℕ} {φ : ℝ} {z : NSplitConeTarget k}
    (hz : z ∈ Metric.ball (nSplitConeCenter k φ) (1 / 2)) (w : NSplitConeTarget k) :
    fderiv ℝ nSplitConeDevelop (nSplitConeUndevelop φ z)
      (fderiv ℝ (nSplitConeUndevelop φ) z w) = w := by
  have hdiff : DifferentiableAt ℝ (nSplitConeUndevelop φ) z :=
    ((nSplitConeUndevelop_contDiffOn φ).differentiableOn one_ne_zero z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hev : (nSplitConeDevelop ∘ nSplitConeUndevelop φ) =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
    exact nSplitConeDevelop_undevelop
      ((one_half_pos).trans (nSplitConeUndevelop_mem_annulus hx).2)
  have h1 := (nSplitConeDevelop_differentiable (nSplitConeUndevelop φ z)).hasFDerivAt.comp
    z hdiff.hasFDerivAt
  have h2 : HasFDerivAt (nSplitConeDevelop ∘ nSplitConeUndevelop φ)
      (ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).congr_of_eventuallyEq hev
  have := h1.unique h2
  exact DFunLike.congr_fun this w

/-! ## Chord rigidity -/

/-- **Chord rigidity of almost isometric annulus maps.** For `0 < h ≤ 1/10` and `ε > 0` there
is `η > 0` such that every map of the cone product into `ℝ² × ℝ^k`, `C¹` near the unit annulus
with quadratic distortion at most `η` there, moves the one-step and two-step chord lengths
`2 sin (h/2)` and `2 sin h` of the circle points at angles `j h` by at most `ε`. Port of
`twoSplitConeAnnulusChordRigidity_of_bufferedLower`. -/
theorem nSplitConeAnnulusChordRigidityGen (k : ℕ) {h : ℝ} (hh : 0 < h) (h10 : h ≤ 1 / 10)
    {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ (Ψ : NSplitConeModel k → NSplitConeTarget k) (U : Set (NSplitConeModel k)),
      IsOpen U → nSplitConeUnitAnnulus k ⊆ U → ContDiffOn ℝ 1 Ψ U →
      (∀ p ∈ nSplitConeUnitAnnulus k, ∀ v : NSplitConeModel k,
        |‖fderiv ℝ Ψ p v‖ ^ 2 - nSplitConeQuadratic p v| ≤ η * ‖v‖ ^ 2) →
      ∀ j : ℕ,
        |‖Ψ (nSplitConeCirclePoint k h (j + 1)) - Ψ (nSplitConeCirclePoint k h j)‖ -
            2 * Real.sin (h / 2)| ≤ ε ∧
        |‖Ψ (nSplitConeCirclePoint k h (j + 2)) - Ψ (nSplitConeCirclePoint k h j)‖ -
            2 * Real.sin h| ≤ ε := by
  set κ : ℝ := min (ε / 2) (1 / 10) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ ≤ 1 / 10 := min_le_right _ _
  have hκε : κ ≤ ε / 2 := min_le_left _ _
  refine ⟨κ / 4, by positivity, ?_⟩
  intro Ψ U hU hAU hΨ hdist j
  set φ : ℝ := ((j : ℝ) + 1) * h with hφdef
  set c := nSplitConeCenter k φ with hcdef
  set F : NSplitConeTarget k → NSplitConeTarget k := Ψ ∘ nSplitConeUndevelop φ with hFdef
  set L : ℝ := 1 + κ with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hFC1 : ContDiffOn ℝ 1 F (Metric.ball c (1 / 2)) :=
    hΨ.comp (nSplitConeUndevelop_contDiffOn φ)
      (fun x hx => hAU (nSplitConeUndevelop_mem_annulus hx).1)
  have hRsub : Metric.closedBall c (9 / 20) ⊆ Metric.ball c (1 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hder : ∀ z ∈ Metric.closedBall c (9 / 20), ∀ w : NSplitConeTarget k,
      ‖w‖ ≤ L * ‖fderiv ℝ F z w‖ ∧ ‖fderiv ℝ F z w‖ ≤ L * ‖w‖ := by
    intro z hz w
    have hzb := hRsub hz
    obtain ⟨hpA, -⟩ := nSplitConeUndevelop_mem_annulus hzb
    set p := nSplitConeUndevelop φ z with hpdef
    have hdiffInv : DifferentiableAt ℝ (nSplitConeUndevelop φ) z :=
      ((nSplitConeUndevelop_contDiffOn φ).differentiableOn one_ne_zero z hzb).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzb)
    have hdiffΨ : DifferentiableAt ℝ Ψ p :=
      (hΨ.differentiableOn one_ne_zero p (hAU hpA)).differentiableAt (hU.mem_nhds (hAU hpA))
    set v := fderiv ℝ (nSplitConeUndevelop φ) z w with hvdef
    have hFv : fderiv ℝ F z w = fderiv ℝ Ψ p v := by
      rw [hFdef, fderiv_comp z hdiffΨ hdiffInv]
      rfl
    have hQ : nSplitConeQuadratic p v = ‖w‖ ^ 2 := by
      rw [← nSplitConeDevelop_fderiv_norm_sq, hpdef, hvdef,
        nSplitConeDevelop_fderiv_undevelop hzb]
    have hvQ := norm_sq_le_four_mul_nSplitConeQuadratic hpA.1 v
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
  have hbuf : h + 2 * L ^ 2 * h < 9 / 20 := by
    have : L ^ 2 ≤ 121 / 100 := by rw [hLdef]; nlinarith
    nlinarith
  have hLpos : 0 < L := by linarith
  -- the chord comparison for circle points near the wedge center
  have key : ∀ k₁ k₂ : ℕ, |(k₁ : ℝ) * h - φ| ≤ h → |(k₂ : ℝ) * h - φ| ≤ h →
      |‖Ψ (nSplitConeCirclePoint k h k₁) - Ψ (nSplitConeCirclePoint k h k₂)‖ -
        ‖nSplitConeDevelop (nSplitConeCirclePoint k h k₁) -
          nSplitConeDevelop (nSplitConeCirclePoint k h k₂)‖| ≤ ε := by
    have hmem : ∀ k' : ℕ, |(k' : ℝ) * h - φ| ≤ h →
        nSplitConeDevelop (nSplitConeCirclePoint k h k') ∈ Metric.closedBall c h ∧
          F (nSplitConeDevelop (nSplitConeCirclePoint k h k')) =
            Ψ (nSplitConeCirclePoint k h k') := by
      intro k' hk
      have hpi : h < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor
      · rw [Metric.mem_closedBall, dist_eq_norm, hcdef, nSplitConeCenter,
          nSplitConeCirclePoint, nSplitConeDevelop_chord]
        have := Real.abs_sin_le_abs (x := ((k' : ℝ) * h - φ) / 2)
        rw [abs_div, abs_two] at this
        linarith
      · rw [hFdef, Function.comp_apply, nSplitConeCirclePoint,
          nSplitConeUndevelop_develop (by linarith [(abs_le.mp hk).1])
            (by linarith [(abs_le.mp hk).2])]
    intro k₁ k₂ hk₁ hk₂
    obtain ⟨hx₁, hF₁⟩ := hmem k₁ hk₁
    obtain ⟨hx₂, hF₂⟩ := hmem k₂ hk₂
    set x₁ := nSplitConeDevelop (nSplitConeCirclePoint k h k₁)
    set x₂ := nSplitConeDevelop (nSplitConeCirclePoint k h k₂)
    rw [← hF₁, ← hF₂]
    have hlow := RicciFlow.BufferedLowerLipschitz.norm_sub_le_mul_norm_map_sub
      Metric.isOpen_ball hRsub hFC1 hLpos hh.le hbuf hder hx₁ hx₂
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
  have hc : ∀ a : ℕ, ∀ k' : ℕ, k' ≤ 2 →
      ‖nSplitConeDevelop (nSplitConeCirclePoint k h (a + k')) -
          nSplitConeDevelop (nSplitConeCirclePoint k h a)‖ =
        2 * Real.sin (k' * h / 2) := by
    intro a k' hk
    rw [nSplitConeCirclePoint, nSplitConeCirclePoint, nSplitConeDevelop_chord]
    push_cast
    rw [show ((a : ℝ) + k') * h - a * h = k' * h by ring]
    rw [abs_of_nonneg]
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : (k' : ℝ) ≤ 2 := by exact_mod_cast hk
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

/-! ## The annulus charts child and the assembly -/

/-- **Child (rescaled annulus charts; Ricci flow input), `k` split coordinates.** Bamler III,
proof of `Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7332). As
`TwoSplitConeAnnulusChartsStatement` with `ℝ^k` in place of `ℝ²`, target `ℝ² × ℝ^k`. Proved in
`Prop173ConeAnnulusChartsGen` (`nSplitConeAnnulusChartsGen`). -/
def NSplitConeAnnulusChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = k + 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : NSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α : EuclideanSpace ℝ (Fin k)) (ρ : ℝ), 0 < ρ →
  (∀ p : NSplitConeModel k, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = α →
    ∃ q : ℕ → NSplitConeModel k, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∀ η : ℝ, 0 < η → ∃ Ψ : NSplitConeModel k → NSplitConeTarget k,
    (∀ p : NSplitConeModel k, Ψ (p.1 + C.length, p.2) = Ψ p) ∧
    ∃ U : Set (NSplitConeModel k), IsOpen U ∧ nSplitConeUnitAnnulus k ⊆ U ∧
      ContDiffOn ℝ 1 Ψ U ∧
      ∀ p ∈ nSplitConeUnitAnnulus k, ∀ v : NSplitConeModel k,
        |‖fderiv ℝ Ψ p v‖ ^ 2 - nSplitConeQuadratic p v| ≤ η * ‖v‖ ^ 2

/-- **Floor chords over the annulus charts.** -/
theorem nSplitConeFloorChordsGen_of_charts (n : ℕ)
    (hCharts : NSplitConeAnnulusChartsStatementGen.{u} E (n - 2)) :
    NSplitConeFloorChordsStatementGen.{u} E n := by
  intro hdim hn2 A X δ y hrows t ht C φ hφ α ρ hρ hray
  have hdim' : Module.finrank ℝ E = n - 2 + 2 := by omega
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
      ∀ (Ψ : NSplitConeModel (n - 2) → NSplitConeTarget (n - 2))
        (U : Set (NSplitConeModel (n - 2))),
        IsOpen U → nSplitConeUnitAnnulus (n - 2) ⊆ U → ContDiffOn ℝ 1 Ψ U →
        (∀ p ∈ nSplitConeUnitAnnulus (n - 2), ∀ v : NSplitConeModel (n - 2),
          |‖fderiv ℝ Ψ p v‖ ^ 2 - nSplitConeQuadratic p v| ≤ η * ‖v‖ ^ 2) →
        ∀ j : ℕ,
          |‖Ψ (nSplitConeCirclePoint (n - 2) h (j + 1)) -
              Ψ (nSplitConeCirclePoint (n - 2) h j)‖ -
              2 * Real.sin (h / 2)| ≤ 1 / ((i : ℝ) + 1) ∧
          |‖Ψ (nSplitConeCirclePoint (n - 2) h (j + 2)) -
              Ψ (nSplitConeCirclePoint (n - 2) h j)‖ -
              2 * Real.sin h| ≤ 1 / ((i : ℝ) + 1) :=
    fun i => nSplitConeAnnulusChordRigidityGen (n - 2) hh hh10 (by positivity)
  choose η hη hηspec using hηex
  have hΨex := fun i =>
    hCharts hdim' A X δ y hrows t ht C φ hφ α ρ hρ hray (η i) (hη i)
  choose Ψ hper U hU hAU hsm hdist using hΨex
  have hchord := fun i => hηspec i (Ψ i) (U i) (hU i) (hAU i) (hsm i) (hdist i)
  -- the isometry onto `ℝⁿ`
  have hT : Module.finrank ℝ (NSplitConeTarget (n - 2)) = n := by
    rw [finrank_nSplitConeTarget]; omega
  let e : NSplitConeTarget (n - 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (NSplitConeTarget (n - 2))).reindex (finCongr hT)).repr
  have he : ∀ a b : NSplitConeTarget (n - 2), ‖e a - e b‖ = ‖a - b‖ := fun a b => by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  refine ⟨m, hm, fun i j => e (Ψ i (nSplitConeCirclePoint (n - 2) h j)), ?_, ?_, ?_⟩
  · intro i j
    have : nSplitConeCirclePoint (n - 2) h (j + 2 * m) =
        ((nSplitConeCirclePoint (n - 2) h j).1 + C.length,
          (nSplitConeCirclePoint (n - 2) h j).2) := by
      simp only [nSplitConeCirclePoint]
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
    beta_reduce
    rw [Real.norm_eq_abs, he]
    exact (hchord i j).1
  · intro j
    have hlim : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← hhdef]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim)
    beta_reduce
    rw [Real.norm_eq_abs, he]
    exact (hchord i j).2

end RicciFlow.Bamler.Structure
