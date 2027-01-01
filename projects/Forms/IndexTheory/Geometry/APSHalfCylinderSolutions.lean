import IndexTheory.Analysis.APSHalfLineModel
import IndexTheory.Geometry.OddSignatureKernelBetti3

/-!
# B05: the model operator `∂_u + B` on the half-cylinder `Y × [0, ∞)`

The operator is formulated on coefficient sequences: a `u`-family `f : [0, ∞) → L²(Y)` (in the
`L²` space of even forms) solves `(∂_u + B) f = 0` *mode by mode* when every coefficient
`⟪bᵢ, f u⟫` along the canonical `L²` eigenbasis of `B` satisfies `∂_u ⟪bᵢ, f u⟫ = -λᵢ ⟪bᵢ, f u⟫`
(`IsHalfCylinderSolution`). Smooth families of even forms with `∂_u F = -B F` in `L²` are such
solutions (`isHalfCylinderSolution_of_hasDerivWithinAt`); the converse regularity is not proved.
The `L²` norm on the product cylinder is taken as `∫₀^∞ ‖f u‖²_{L²(Y)} du`.

* Separation of variables: `⟪bᵢ, f u⟫ = e^{-λᵢ u} ⟪bᵢ, f 0⟫`, and every boundary value without
  negative modes is attained (`halfCylinderSolution`).
* `L²` solutions: `∫ ‖f‖² < ∞` iff `f 0` has no component along `λᵢ ≤ 0`.
* Convention: with `u` increasing into the infinite end, square integrability kills the modes
  `λ ≤ 0`. The APS condition `P_{≥0} F(0) = 0` (APS I, with `u ≥ 0` the inward collar
  coordinate of a compact manifold) is square integrability on the *outgoing* cylinder
  `u ≤ 0`; after `s = -u` this is the model with eigenvalues `-λ`
  (`halfCylinderB_lintegral_lt_top_iff_aps`).
* Extended solutions: `f` is bounded iff `f 0` has no component along `λᵢ < 0`; then
  `f u → P₀ f(0)` exponentially, the limit is the image of an element of `ker B`, and every
  element of `ker B` is such a limit (constant solutions). By `OddSignatureKernelBetti3`,
  `dim ker B = kernelDimEven = b₀ + b₂`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace IndexTheory.SpectralEta

/-! ### The half-cylinder model `∂_u + A` on a Hilbert eigenbasis -/

section HalfCylinderModel
variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A `u`-family `f : [0, ∞) → V` solves `(∂_u + A) f = 0` mode by mode, where `A` is diagonal
on the Hilbert basis `b` with eigenvalues `lam`: each coefficient `⟪b i, f u⟫` satisfies
`∂_u ⟪b i, f u⟫ = -lam i ⟪b i, f u⟫` on `[0, ∞)` (one-sided at `0`). -/
def IsHalfCylinderSolution (b : HilbertBasis ι ℝ V) (lam : ι → ℝ) (f : ℝ → V) : Prop :=
  ∀ i, ∀ u ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun s => ⟪b i, f s⟫) (-lam i * ⟪b i, f u⟫) (Ici 0) u

variable {b : HilbertBasis ι ℝ V} {lam : ι → ℝ}

/-- **Separation of variables.** A mode-wise solution is `f(u) = ∑ aᵢ e^{-λᵢ u} bᵢ` with
`aᵢ = ⟪bᵢ, f 0⟫`. -/
theorem IsHalfCylinderSolution.inner_eq {f : ℝ → V} (hf : IsHalfCylinderSolution b lam f)
    (i : ι) {u : ℝ} (hu : 0 ≤ u) :
    ⟪b i, f u⟫ = Real.exp (-lam i * u) * ⟪b i, f 0⟫ := by
  set h : ℝ → ℝ := fun s => Real.exp (lam i * s) * ⟪b i, f s⟫ with hh
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt h 0 (Ici 0) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s => Real.exp (lam i * s))
        (Real.exp (lam i * s) * lam i) (Ici 0) s := by
      have := ((hasDerivAt_id s).const_mul (lam i)).exp
      simpa using this.hasDerivWithinAt
    have h2 := h1.mul (hf i s hs)
    convert h2 using 1
    ring
  have hconst := constant_of_has_deriv_right_zero (f := h) (a := 0) (b := u)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) u ⟨hu, le_rfl⟩
  simp only [hh, mul_zero, Real.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Real.exp_add]
  simp

variable (b) in
/-- Parseval: `‖x‖² = ∑ ⟪bᵢ, x⟫²`. -/
theorem HilbertBasis.norm_sq_eq_tsum_inner_sq (x : V) : ‖x‖ ^ 2 = ∑' i, ⟪b i, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner x x]
  refine tsum_congr fun i => ?_
  rw [sq, real_inner_comm (b i) x]

variable (b) in
theorem HilbertBasis.summable_inner_sq (x : V) : Summable fun i => ⟪b i, x⟫ ^ 2 :=
  (b.summable_inner_mul_inner x x).congr fun i => by rw [sq, real_inner_comm (b i) x]

/-- **The `L²` condition on the half-cylinder.** For a gap spectrum, a mode-wise solution of
`(∂_u + A) f = 0` on `[0, ∞)` has `∫₀^∞ ‖f u‖² du < ∞` iff every coefficient of `f 0` along an
eigenvector with `λᵢ ≤ 0` vanishes, i.e. `f 0` lies in the closed span of the positive modes. -/
theorem IsHalfCylinderSolution.lintegral_norm_sq_lt_top_iff [Countable ι] {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) {f : ℝ → V} (hf : IsHalfCylinderSolution b lam f) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖f u‖ ^ 2)) < ⊤ ↔
      ∀ i, lam i ≤ 0 → ⟪b i, f 0⟫ = 0 := by
  have hcongr : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (‖f u‖ ^ 2) =
      ∑' i, ENNReal.ofReal (Real.exp (-2 * lam i * u) * ⟪b i, f 0⟫ ^ 2) := by
    intro u hu
    have hterm : ∀ i, Real.exp (-2 * lam i * u) * ⟪b i, f 0⟫ ^ 2 = ⟪b i, f u⟫ ^ 2 := by
      intro i
      rw [hf.inner_eq i (le_of_lt hu), mul_pow, sq (Real.exp _), ← Real.exp_add]
      ring_nf
    simp_rw [hterm]
    rw [HilbertBasis.norm_sq_eq_tsum_inner_sq b,
      ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (HilbertBasis.summable_inner_sq b _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  exact lintegral_mode_sum_lt_top_iff lam (fun i => ⟪b i, f 0⟫) hc hgap
    (HilbertBasis.summable_inner_sq b _)

/-- **Extended solutions: boundedness.** A mode-wise solution is bounded on `[0, ∞)` iff every
coefficient of `f 0` along an eigenvector with `λᵢ < 0` vanishes. -/
theorem IsHalfCylinderSolution.bounded_iff {f : ℝ → V} (hf : IsHalfCylinderSolution b lam f) :
    (∃ C, ∀ u, 0 ≤ u → ‖f u‖ ≤ C) ↔ ∀ i, lam i < 0 → ⟪b i, f 0⟫ = 0 := by
  constructor
  · rintro ⟨C, hC⟩ i hi
    by_contra ha
    have hapos : 0 < |⟪b i, f 0⟫| := abs_pos.mpr ha
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
    set u := (C + 1) / (|⟪b i, f 0⟫| * (-lam i)) with hu_def
    have hden : 0 < |⟪b i, f 0⟫| * (-lam i) := mul_pos hapos (by linarith)
    have hu : 0 ≤ u := div_nonneg (by linarith) hden.le
    have h1 : |⟪b i, f u⟫| ≤ C := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 i, one_mul]
      exact hC u hu
    rw [hf.inner_eq i hu, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
    have h2 : 1 + -lam i * u ≤ Real.exp (-lam i * u) := by
      linarith [Real.add_one_le_exp (-lam i * u)]
    have hl0 : lam i ≠ 0 := hi.ne
    have h3 : |⟪b i, f 0⟫| * (-lam i) * u = C + 1 := by
      rw [hu_def]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 hapos.le]
  · intro h
    refine ⟨‖f 0‖, fun u hu => ?_⟩
    have hsq : ‖f u‖ ^ 2 ≤ ‖f 0‖ ^ 2 := by
      rw [HilbertBasis.norm_sq_eq_tsum_inner_sq b (f u),
        HilbertBasis.norm_sq_eq_tsum_inner_sq b (f 0)]
      refine (HilbertBasis.summable_inner_sq b _).tsum_le_tsum (fun i => ?_)
        (HilbertBasis.summable_inner_sq b _)
      rw [hf.inner_eq i hu, mul_pow]
      by_cases hl : lam i < 0
      · rw [h i hl]
        simp
      · have he : Real.exp (-lam i * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have he0 := Real.exp_pos (-lam i * u)
        have he2 : Real.exp (-lam i * u) ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) he2
    nlinarith [norm_nonneg (f u), norm_nonneg (f 0)]

variable (b lam) in
/-- The zero-mode component `P₀ x = ∑_{λᵢ = 0} ⟪bᵢ, x⟫ bᵢ`. -/
def zeroModeProjection (x : V) : V :=
  b.repr.symm ⟨fun i => if lam i = 0 then ⟪b i, x⟫ else 0,
    (lp.memℓp (b.repr x)).mono' fun i => by
      rw [b.repr_apply_apply]
      split_ifs <;> simp⟩

theorem inner_zeroModeProjection (x : V) (i : ι) :
    ⟪b i, zeroModeProjection b lam x⟫ = if lam i = 0 then ⟪b i, x⟫ else 0 := by
  rw [← b.repr_apply_apply, zeroModeProjection, LinearIsometryEquiv.apply_symm_apply]

/-- **Extended solutions: limiting value.** If `f` is bounded (no `λᵢ < 0` modes) and the spectrum
has a gap, then `f u → P₀ f(0)` as `u → ∞`, exponentially fast. -/
theorem IsHalfCylinderSolution.tendsto_zeroModeProjection {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) {f : ℝ → V} (hf : IsHalfCylinderSolution b lam f)
    (hneg : ∀ i, lam i < 0 → ⟪b i, f 0⟫ = 0) :
    Tendsto f atTop (𝓝 (zeroModeProjection b lam (f 0))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ u, 0 ≤ u → ‖f u - zeroModeProjection b lam (f 0)‖ ≤
      Real.exp (-c * u) * ‖f 0‖ := by
    intro u hu
    have hsq : ‖f u - zeroModeProjection b lam (f 0)‖ ^ 2 ≤ (Real.exp (-c * u) * ‖f 0‖) ^ 2 := by
      rw [HilbertBasis.norm_sq_eq_tsum_inner_sq b, mul_pow,
        HilbertBasis.norm_sq_eq_tsum_inner_sq b (f 0), ← tsum_mul_left]
      refine (HilbertBasis.summable_inner_sq b _).tsum_le_tsum (fun i => ?_)
        ((HilbertBasis.summable_inner_sq b _).mul_left _)
      rw [inner_sub_right, inner_zeroModeProjection, hf.inner_eq i hu]
      have hec : 0 ≤ Real.exp (-c * u) ^ 2 := sq_nonneg _
      by_cases h0 : lam i = 0
      · simp [h0]
        positivity
      · simp only [h0, ↓reduceIte, sub_zero, mul_pow]
        rcases lt_or_gt_of_ne h0 with hl | hl
        · rw [hneg i hl]
          simp
        · have hcl : c ≤ lam i := by
            rcases hgap i with h | h
            · exact absurd h h0
            · rwa [abs_of_pos hl] at h
          have he : Real.exp (-lam i * u) ≤ Real.exp (-c * u) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have he0 := Real.exp_pos (-lam i * u)
          have hsqle : Real.exp (-lam i * u) ^ 2 ≤ Real.exp (-c * u) ^ 2 :=
            pow_le_pow_left₀ he0.le he 2
          exact mul_le_mul_of_nonneg_right hsqle (sq_nonneg _)
    have hpos : 0 ≤ Real.exp (-c * u) * ‖f 0‖ := by positivity
    nlinarith [norm_nonneg (f u - zeroModeProjection b lam (f 0))]
  have hlim : Tendsto (fun u => Real.exp (-c * u) * ‖f 0‖) atTop (𝓝 0) := by
    have : Tendsto (fun u : ℝ => Real.exp (-c * u)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      refine h.congr fun u => ?_
      simp [neg_mul]
    simpa using this.mul_const ‖f 0‖
  refine squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with u hu using hbound u hu

variable (b lam) in
/-- The separated solution `u ↦ ∑_{λᵢ ≥ 0} e^{-λᵢ u} ⟪bᵢ, x⟫ bᵢ` (for `u ≥ 0`; negative modes,
which would grow, are dropped). -/
def halfCylinderSolution (x : V) (u : ℝ) : V :=
  b.repr.symm ⟨fun i => if lam i < 0 then 0 else Real.exp (-lam i * max u 0) * ⟪b i, x⟫,
    (lp.memℓp (b.repr x)).mono' fun i => by
      rw [b.repr_apply_apply]
      split_ifs with h
      · simp
      · have h0 : 0 ≤ lam i := not_lt.mp h
        have he : Real.exp (-lam i * max u 0) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [le_max_right u 0])
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) he⟩

theorem inner_halfCylinderSolution (x : V) (u : ℝ) (i : ι) :
    ⟪b i, halfCylinderSolution b lam x u⟫ =
      if lam i < 0 then 0 else Real.exp (-lam i * max u 0) * ⟪b i, x⟫ := by
  rw [← b.repr_apply_apply, halfCylinderSolution, LinearIsometryEquiv.apply_symm_apply]

/-- **Existence.** The separated family solves `(∂_u + A) f = 0` mode by mode. -/
theorem isHalfCylinderSolution_halfCylinderSolution (x : V) :
    IsHalfCylinderSolution b lam (halfCylinderSolution b lam x) := by
  intro i u hu
  simp_rw [inner_halfCylinderSolution]
  by_cases h : lam i < 0
  · simp only [h, ↓reduceIte, mul_zero]
    exact hasDerivWithinAt_const _ _ _
  · simp only [h, ↓reduceIte]
    have hd : HasDerivWithinAt (fun s => Real.exp (-lam i * s) * ⟪b i, x⟫)
        (Real.exp (-lam i * u) * -lam i * ⟪b i, x⟫) (Ici 0) u := by
      have := (((hasDerivAt_id u).const_mul (-lam i)).exp).mul_const ⟪b i, x⟫
      simpa using this.hasDerivWithinAt
    have hu' : max u 0 = u := max_eq_left hu
    refine (hd.congr (fun s hs => by rw [max_eq_left (show (0:ℝ) ≤ s from hs)]) (by rw [hu'])).congr_deriv ?_
    rw [hu']
    ring

/-- If `x` has no negative modes, the separated solution starts at `x`. -/
theorem halfCylinderSolution_zero {x : V} (hx : ∀ i, lam i < 0 → ⟪b i, x⟫ = 0) :
    halfCylinderSolution b lam x 0 = x := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_halfCylinderSolution]
  split_ifs with h
  · exact (hx i h).symm
  · simp

/-- **`L²` boundary values.** For a gap spectrum, `x` is the boundary value of a square-integrable
mode-wise solution on `[0, ∞)` iff its coefficients along all `λᵢ ≤ 0` vanish. -/
theorem exists_halfCylinderSolution_lintegral_lt_top_iff [Countable ι] {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (x : V) :
    (∃ f : ℝ → V, IsHalfCylinderSolution b lam f ∧ f 0 = x ∧
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖f u‖ ^ 2)) < ⊤) ↔
      ∀ i, lam i ≤ 0 → ⟪b i, x⟫ = 0 := by
  constructor
  · rintro ⟨f, hf, rfl, hfin⟩
    exact (hf.lintegral_norm_sq_lt_top_iff hc hgap).mp hfin
  · intro hx
    have h0 := halfCylinderSolution_zero (b := b) (lam := lam) fun i hi => hx i hi.le
    refine ⟨halfCylinderSolution b lam x, isHalfCylinderSolution_halfCylinderSolution x, h0, ?_⟩
    rw [(isHalfCylinderSolution_halfCylinderSolution x).lintegral_norm_sq_lt_top_iff hc hgap, h0]
    exact hx

/-- **APS form (outgoing cylinder).** If `F` solves `(∂_u + A) F = 0` on `u ≤ 0`, then
`f s = F (-s)` solves the model with eigenvalues `-λ`; it is square integrable on the cylinder
iff `P_{≥0} F(0) = 0`, i.e. the coefficients of `f 0` along `λᵢ ≥ 0` vanish. -/
theorem IsHalfCylinderSolution.lintegral_norm_sq_lt_top_iff_aps [Countable ι] {c : ℝ}
    (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) {f : ℝ → V}
    (hf : IsHalfCylinderSolution b (fun i => -lam i) f) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖f u‖ ^ 2)) < ⊤ ↔
      ∀ i, 0 ≤ lam i → ⟪b i, f 0⟫ = 0 := by
  rw [hf.lintegral_norm_sq_lt_top_iff hc (fun i => by simpa [abs_neg] using hgap i)]
  exact forall_congr' fun i => by constructor <;> intro h hi <;> exact h (by linarith)

end HalfCylinderModel

end IndexTheory.SpectralEta

/-! ### The model operator `∂_u + B` on the half-cylinder `Y × [0, ∞)` -/

namespace IndexTheory

section HalfCylinderB
open Bundle Manifold DifferentialGeometry IndexTheory.SpectralEta Module
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The canonical eigenbasis of `B` is countably indexed (finite sublevel sets). -/
theorem countable_evenSigIdx (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    Countable (evenSigIdx g o) := by
  have h : (Set.univ : Set (evenSigIdx g o)) =
      ⋃ n : ℕ, {i | |evenSigEigenvalue g o i| ≤ n} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge |evenSigEigenvalue g o i|
    exact ⟨n, hn⟩
  have hc : (Set.univ : Set (evenSigIdx g o)).Countable := by
    rw [h]
    exact Set.countable_iUnion fun n => ((evenSigEigenvalue_spec g o).2.2.1 n).countable
  exact Set.countable_univ_iff.mp hc

private theorem eta_evenSig_symm5 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    ⟪evenFormToL2 g (evenSignatureOperator3 g o u), evenFormToL2 g v⟫ =
      ⟪evenFormToL2 g u, evenFormToL2 g (evenSignatureOperator3 g o v)⟫ := by
  rw [inner_evenFormToL2, inner_evenFormToL2]
  exact evenSignatureOperator3_symmetric g o u v

private theorem eta_inner_basis_B (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (i : evenSigIdx g o)
    (v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    ⟪evenSigBasis g o i, evenFormToL2 g (evenSignatureOperator3 g o v)⟫ =
      evenSigEigenvalue g o i * ⟪evenSigBasis g o i, evenFormToL2 g v⟫ := by
  have hspec := evenSigEigenvalue_spec g o
  rw [← hspec.1 i, ← eta_evenSig_symm5, hspec.2.1 i, map_smul]
  exact real_inner_smul_left (evenFormToL2 g (evenSigForm g o i)) (evenFormToL2 g v) _

/-- **Strong solutions are mode-wise solutions.** If `F : [0, ∞) → Ω⁰ × Ω²` is a family of smooth
even forms on `Y` whose `L²` image is differentiable in `u` with `∂_u F = -B F`, i.e.
`(∂_u + B) F = 0` on the half-cylinder, then its `L²` image solves the model in the eigenbasis of
`B`. -/
theorem isHalfCylinderSolution_of_hasDerivWithinAt (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (F : ℝ → DifferentialForm I M 0 × DifferentialForm I M 2)
    (hF : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => evenFormToL2 g (F s))
      (-evenFormToL2 g (evenSignatureOperator3 g o (F u))) (Ici 0) u) :
    IsHalfCylinderSolution (evenSigBasis g o) (evenSigEigenvalue g o)
      (fun u => evenFormToL2 g (F u)) := by
  intro i u hu
  have h := (hasDerivWithinAt_const u (Ici (0 : ℝ)) (evenSigBasis g o i)).inner ℝ (hF u hu)
  simp only [inner_zero_left, inner_neg_right, eta_inner_basis_B] at h
  convert h using 1
  ring

/-- **B05, `L²` solutions.** A mode-wise solution of `(∂_u + B) f = 0` on `Y × [0, ∞)` is square
integrable iff `f 0` has no component along eigenforms of `B` with eigenvalue `≤ 0`. -/
theorem halfCylinderB_lintegral_lt_top_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {f : ℝ → evenFormL2 g}
    (hf : IsHalfCylinderSolution (evenSigBasis g o) (evenSigEigenvalue g o) f) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖f u‖ ^ 2)) < ⊤ ↔
      ∀ i, evenSigEigenvalue g o i ≤ 0 → ⟪evenSigBasis g o i, f 0⟫ = 0 := by
  have := countable_evenSigIdx g o
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec g o).2.2.2.1
  exact hf.lintegral_norm_sq_lt_top_iff hc hgap

/-- **B05, APS condition.** For the outgoing cylinder (`f s = F(-s)` with `(∂_u + B) F = 0` on
`u ≤ 0`), square integrability is the APS condition `P_{≥0} F(0) = 0`. -/
theorem halfCylinderB_lintegral_lt_top_iff_aps (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {f : ℝ → evenFormL2 g}
    (hf : IsHalfCylinderSolution (evenSigBasis g o) (fun i => -evenSigEigenvalue g o i) f) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖f u‖ ^ 2)) < ⊤ ↔
      ∀ i, 0 ≤ evenSigEigenvalue g o i → ⟪evenSigBasis g o i, f 0⟫ = 0 := by
  have := countable_evenSigIdx g o
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec g o).2.2.2.1
  exact hf.lintegral_norm_sq_lt_top_iff_aps hc hgap

/-- **B05, extended solutions.** A mode-wise solution of `(∂_u + B) f = 0` on `Y × [0, ∞)` is
bounded iff `f 0` has no component along eigenforms with negative eigenvalue; it then converges
to its zero-mode component `P₀ f(0)`. -/
theorem halfCylinderB_bounded_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {f : ℝ → evenFormL2 g}
    (hf : IsHalfCylinderSolution (evenSigBasis g o) (evenSigEigenvalue g o) f) :
    (∃ C, ∀ u, 0 ≤ u → ‖f u‖ ≤ C) ↔
      ∀ i, evenSigEigenvalue g o i < 0 → ⟪evenSigBasis g o i, f 0⟫ = 0 :=
  hf.bounded_iff

theorem halfCylinderB_tendsto (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {f : ℝ → evenFormL2 g}
    (hf : IsHalfCylinderSolution (evenSigBasis g o) (evenSigEigenvalue g o) f)
    (hneg : ∀ i, evenSigEigenvalue g o i < 0 → ⟪evenSigBasis g o i, f 0⟫ = 0) :
    Tendsto f atTop
      (𝓝 (zeroModeProjection (evenSigBasis g o) (evenSigEigenvalue g o) (f 0))) := by
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec g o).2.2.2.1
  exact hf.tendsto_zeroModeProjection hc hgap hneg

/-- The zero-mode component of any `L²` even form is a smooth harmonic form: it is the image of
an element of `ker B`. -/
theorem exists_mem_ker_zeroModeProjection (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (x : evenFormL2 g) :
    ∃ k ∈ LinearMap.ker (evenSignatureOperator3 g o),
      evenFormToL2 g k = zeroModeProjection (evenSigBasis g o) (evenSigEigenvalue g o) x := by
  classical
  have hspec := evenSigEigenvalue_spec g o
  set b := evenSigBasis g o
  set lam := evenSigEigenvalue g o
  set S := (evenSigEigenvalue_fiber_finite g o 0).toFinset
  have hS : ∀ i, i ∈ S ↔ lam i = 0 := fun i => (Set.Finite.mem_toFinset _).trans Iff.rfl
  refine ⟨∑ i ∈ S, ⟪b i, x⟫ • evenSigForm g o i, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, hspec.2.1 i, (hS i).mp hi, zero_smul, smul_zero]
  · apply b.repr.injective
    ext j
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_zeroModeProjection, map_sum, inner_sum]
    have hon := orthonormal_iff_ite.mp b.orthonormal
    have hterm : ∀ i ∈ S, ⟪b j, evenFormToL2 g (⟪b i, x⟫ • evenSigForm g o i)⟫ =
        if j = i then ⟪b i, x⟫ else 0 := by
      intro i _
      rw [map_smul, hspec.1 i]
      have h := real_inner_smul_right (b j) (b i) ⟪b i, x⟫
      rw [hon j i] at h
      simp only [mul_ite, mul_one, mul_zero] at h
      exact h
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp only [hS]

/-- Every element of `ker B` is the (constant) limiting value of an extended solution. -/
theorem isHalfCylinderSolution_const_of_mem_ker (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {k : DifferentialForm I M 0 × DifferentialForm I M 2}
    (hk : k ∈ LinearMap.ker (evenSignatureOperator3 g o)) :
    IsHalfCylinderSolution (evenSigBasis g o) (evenSigEigenvalue g o)
      (fun _ => evenFormToL2 g k) := by
  intro i u _
  have h := eta_inner_basis_B g o i k
  rw [LinearMap.mem_ker.mp hk, map_zero, inner_zero_right] at h
  rw [neg_mul, ← h, neg_zero]
  exact hasDerivWithinAt_const _ _ _

end HalfCylinderB

end IndexTheory
