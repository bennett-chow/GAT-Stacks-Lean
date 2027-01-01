import IndexTheory.Analysis.APSHalfLineModel
import IndexTheory.Geometry.EtaEven3

/-!
# The APS heat kernels on the half-cylinder `[0, ∞) × Y` (B06)

For a closed oriented Riemannian three-manifold `Y` with the canonical `L²` eigenbasis
`(φ_i, λ_i)` of the even odd signature operator `B`, the APS heat kernels of `D*D` and `DD*`
(`D = ∂_u + B`) on the half-cylinder are the mode expansions
`K_t((u,y),(v,y')) = Σ_i k_{λ_i}(t,u,v) φ_i(y) ⊗ φ_i(y')` (and the adjoint), with the
one-dimensional kernels `apsHeatKernel` / `apsHeatKernelAdj` of `APSHalfLineModel`.

Proved here:
* each mode coefficient solves the heat equation `∂_t k = ∂_u² k - λ_i² k` and the APS
  (resp. adjoint) boundary condition (coefficient level);
* Gaussian bounds `|k_{λ}(t,u,u) - k^adj_{λ}(t,u,u)| ≤ a_λ(t) e^{-u²/t}` with `Σ_i a_{λ_i}(t) < ∞`
  for `t > 0`, hence the diagonal trace density
  `tr[K_t - K_t^adj]((u,y),(u,y)) = Σ_i (k - k^adj)_{λ_i}(t,u,u) |φ_i(y)|²` converges absolutely in
  `L¹([0,∞) × Y)`;
* the trace identity `∫_{[0,∞) × Y} tr[K_t - K_t^adj] = Σ_i -sign₊(λ_i) erfc(|λ_i|√t)/2`, using
  `∫_Y |φ_i|² = 1` (the pointwise norm is the canonical exterior one on `Ω⁰ ⊕ Ω²`, matching the
  `L²` realization `evenFormToL2`);
* under the small-time heat-trace hypothesis of the eta library, the trace tends to
  `-η̄_even(Y)` as `t → 0⁺`.

Not proved: pointwise convergence of the off-diagonal kernel series (no sup-norm bounds on the
eigenforms) and the identification with the heat semigroup on `L²` (only the mode-by-mode heat
equation and boundary conditions).
-/

noncomputable section

open Set Filter Topology Asymptotics MeasureTheory
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators RealInnerProductSpace ENNReal

namespace IndexTheory

open IndexTheory.SpectralEta

/-! ### Gaussian bounds for one mode of the diagonal difference -/

section ModeBounds

private theorem robin_exp_id' (h u : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (2 * h * u) * Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2) =
      Real.exp (-(1 / t) * u ^ 2) * Real.exp (-(h ^ 2) * t) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  rw [hsq]
  ring

private theorem robin_term_le' {h t u : ℝ} (hh : 0 ≤ h) (ht : 0 < t) (hu : 0 ≤ u) :
    h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t) ≤
      2 * h * Real.exp (-(h ^ 2) * t) * Real.exp (-(1 / t) * u ^ 2) := by
  have hg0 : 0 ≤ u / Real.sqrt t + h * Real.sqrt t := by positivity
  calc h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t)
      ≤ h * Real.exp (2 * h * u) * (2 * Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (erfc_le _ hg0) (by positivity)
    _ = 2 * h * (Real.exp (2 * h * u) *
        Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2)) := by ring
    _ = _ := by rw [robin_exp_id' h u ht]; ring

/-- Explicit diagonal of `D*D` minus `DD*` for one mode. -/
theorem apsHeatKernel_sub_diag_eq (lam : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    apsHeatKernel lam t u u - apsHeatKernelAdj lam t u u = apsSign lam *
      (|lam| * Real.exp (2 * |lam| * u) * erfc (u / Real.sqrt t + |lam| * Real.sqrt t) -
        2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(1 / t) * u ^ 2)) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have e1 : (u + u) / (2 * Real.sqrt t) = u / Real.sqrt t := by field_simp; ring
  have e2 : -(u + u) ^ 2 / (4 * t) = -(1 / t) * u ^ 2 := by field_simp; ring
  have hdr : dirichletHeatKernel lam t u u - robinHeatKernel lam t u u =
      |lam| * Real.exp (2 * |lam| * u) * erfc (u / Real.sqrt t + |lam| * Real.sqrt t) -
        2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(1 / t) * u ^ 2) := by
    simp only [dirichletHeatKernel, robinHeatKernel, freeHeatKernel, e1, e2]
    ring_nf
  rw [← hdr]
  by_cases h : 0 ≤ lam
  · simp only [apsHeatKernel, apsHeatKernelAdj, apsSign, h, ↓reduceIte]; ring
  · simp only [apsHeatKernel, apsHeatKernelAdj, apsSign, h, ↓reduceIte]; ring

/-- The diagonal difference of one mode is continuous in `u`. -/
theorem continuous_apsHeatKernel_sub_diag (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous fun u : ℝ => apsHeatKernel lam t u u - apsHeatKernelAdj lam t u u := by
  have e := funext fun u => apsHeatKernel_sub_diag_eq lam ht u
  rw [e]
  exact continuous_const.mul (((continuous_const.mul (by fun_prop)).mul
    (continuous_erfc.comp (by fun_prop))).sub (continuous_const.mul (by fun_prop)))

/-- **Gaussian bound** for one mode of the diagonal difference, for `u ≥ 0`. -/
theorem abs_apsHeatKernel_sub_diag_le (lam : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    |apsHeatKernel lam t u u - apsHeatKernelAdj lam t u u| ≤
      (2 * |lam| + 2 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(1 / t) * u ^ 2) := by
  have hsgn : |apsSign lam| = 1 := by unfold apsSign; split_ifs <;> simp
  have h1 := robin_term_le' (abs_nonneg lam) ht hu
  have h0 : 0 ≤ |lam| * Real.exp (2 * |lam| * u) * erfc (u / Real.sqrt t + |lam| * Real.sqrt t) := by
    have := erfc_nonneg (u / Real.sqrt t + |lam| * Real.sqrt t)
    positivity
  rw [sq_abs] at h1
  have hg : 0 ≤ 2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
      Real.exp (-(1 / t) * u ^ 2) := by positivity
  rw [apsHeatKernel_sub_diag_eq lam ht, abs_mul, hsgn, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h0, abs_of_nonneg hg]
  calc _ ≤ 2 * |lam| * Real.exp (-(lam ^ 2) * t) * Real.exp (-(1 / t) * u ^ 2) +
        2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(1 / t) * u ^ 2) := by linarith
    _ = _ := by ring

/-- **Summability of the Gaussian coefficients** for a gap spectrum with polynomial growth and
finitely many zero modes, for `t > 0`. -/
theorem summable_apsHeatKernel_coeff {ι : Type*} (lam : ι → ℝ) [Finite {i // lam i = 0}]
    {c σ : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|)
    (hσ : Summable fun i => |lam i| ^ (-σ)) {t : ℝ} (ht : 0 < t) :
    Summable fun i => (2 * |lam i| + 2 / Real.sqrt (4 * Real.pi * t)) *
      Real.exp (-(lam i ^ 2) * t) := by
  classical
  have hN := summable_norm_heat_of_gap lam hc hgap hσ ht
  have hK : Summable fun i => (if lam i = 0 then 1 else 0 : ℝ) := by
    apply summable_of_hasFiniteSupport
    have hfin : {i | lam i = 0}.Finite :=
      Set.finite_coe_iff.mp (inferInstanceAs (Finite {i // lam i = 0}))
    refine hfin.subset (fun i hi => ?_)
    by_contra h
    exact hi (by simp only [mem_ofPred_eq] at h; simp [h])
  have hnorm : ∀ i, ‖(lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ)‖ =
      |lam i| * Real.exp (-(lam i ^ 2) * t) := fun i => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.abs_exp]
  have hk : 0 ≤ 2 / Real.sqrt (4 * Real.pi * t) := by positivity
  generalize 2 / Real.sqrt (4 * Real.pi * t) = k at hk ⊢
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((hN.mul_left (2 + k / c)).add (hK.mul_left k))
  simp only [hnorm]
  rcases hgap i with h | h
  · simp [h]
  · have hl : lam i ≠ 0 := abs_pos.mp (hc.trans_le h)
    simp only [hl, ↓reduceIte, mul_zero, add_zero]
    have he := Real.exp_pos (-(lam i ^ 2) * t)
    have h1 : 1 ≤ |lam i| / c := (one_le_div hc).mpr h
    have : k * Real.exp (-(lam i ^ 2) * t) ≤ k / c * (|lam i| * Real.exp (-(lam i ^ 2) * t)) := by
      calc k * Real.exp (-(lam i ^ 2) * t) = k * Real.exp (-(lam i ^ 2) * t) * 1 := by ring
        _ ≤ k * Real.exp (-(lam i ^ 2) * t) * (|lam i| / c) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    nlinarith

end ModeBounds

/-! ### The half-cylinder over a closed oriented Riemannian three-manifold -/

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The pointwise density `|φ_i(y)|²`** of the `i`-th eigenform of `B` on `Ω⁰ ⊕ Ω²` (canonical
exterior norm in each degree). -/
def evenModeDensity (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : evenSigIdx g o) (y : M) : ℝ :=
  metricExteriorInnerAt g y ((evenSigForm g o i).1 y) ((evenSigForm g o i).1 y) +
    metricExteriorInnerAt g y ((evenSigForm g o i).2 y) ((evenSigForm g o i).2 y)

theorem evenModeDensity_nonneg (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : evenSigIdx g o) (y : M) : 0 ≤ evenModeDensity g o i y :=
  add_nonneg (metricExteriorInnerAt_self_nonneg g y _) (metricExteriorInnerAt_self_nonneg g y _)

theorem continuous_evenModeDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (i : evenSigIdx g o) : Continuous (evenModeDensity g o i) :=
  (contMDiff_metricExteriorInnerAt g _ _).continuous.add
    (contMDiff_metricExteriorInnerAt g _ _).continuous

/-- **Normalization** `∫_Y |φ_i|² dV = 1`. -/
theorem integral_evenModeDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (i : evenSigIdx g o) :
    ∫ y, evenModeDensity g o i y ∂riemannianVolumeMeasure (I := I) (M := M) g = 1 := by
  have h := inner_evenFormToL2 g (evenSigForm g o i) (evenSigForm g o i)
  rw [(evenSigEigenvalue_spec g o).1 i, real_inner_self_eq_norm_sq,
    (evenSigBasis g o).orthonormal.1 i, one_pow] at h
  unfold evenModeDensity
  rw [integral_add (integrable_metricExteriorInnerAt g _ _) (integrable_metricExteriorInnerAt g _ _)]
  exact h.symm

/-- **The diagonal trace density of the APS heat kernels on the half-cylinder:**
`tr[K_t - K_t^adj]((u,y),(u,y)) = Σ_i (k_{λ_i} - k^adj_{λ_i})(t,u,u) |φ_i(y)|²`. -/
def apsCylinderTraceDensity (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (t : ℝ) (p : ℝ × M) : ℝ :=
  ∑' i, (apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 -
    apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1) * evenModeDensity g o i p.2

/-- **The mode coefficients of the APS kernels solve the heat equation and the boundary
conditions:** for every eigenvalue `λ_i` of `B`, `∂_t k = ∂_u² k - λ_i² k` for `k = k_{λ_i}` and
`k^adj_{λ_i}`, with the APS condition (`k(t,0,v) = 0` if `λ_i ≥ 0`, `(∂_u + λ_i) k(t,0,v) = 0`
if `λ_i < 0`) and the adjoint one. -/
theorem apsCylinderHeatKernel_mode (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (i : evenSigIdx g o) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    (∃ K₁ : ℝ → ℝ, (∀ x, HasDerivAt (fun y => apsHeatKernel (evenSigEigenvalue g o i) t y v)
        (K₁ x) x) ∧ ∃ K₂ : ℝ, HasDerivAt K₁ K₂ u ∧
          HasDerivAt (fun s => apsHeatKernel (evenSigEigenvalue g o i) s u v)
            (K₂ - evenSigEigenvalue g o i ^ 2 * apsHeatKernel (evenSigEigenvalue g o i) t u v) t) ∧
    (∃ K₁ : ℝ → ℝ, (∀ x, HasDerivAt (fun y => apsHeatKernelAdj (evenSigEigenvalue g o i) t y v)
        (K₁ x) x) ∧ ∃ K₂ : ℝ, HasDerivAt K₁ K₂ u ∧
          HasDerivAt (fun s => apsHeatKernelAdj (evenSigEigenvalue g o i) s u v)
            (K₂ - evenSigEigenvalue g o i ^ 2 *
              apsHeatKernelAdj (evenSigEigenvalue g o i) t u v) t) ∧
    ((0 ≤ evenSigEigenvalue g o i → apsHeatKernel (evenSigEigenvalue g o i) t 0 v = 0) ∧
      (evenSigEigenvalue g o i < 0 →
        HasDerivAt (fun y => apsHeatKernel (evenSigEigenvalue g o i) t y v)
          (-evenSigEigenvalue g o i * apsHeatKernel (evenSigEigenvalue g o i) t 0 v) 0)) ∧
    ((0 ≤ evenSigEigenvalue g o i →
        HasDerivAt (fun y => apsHeatKernelAdj (evenSigEigenvalue g o i) t y v)
          (evenSigEigenvalue g o i * apsHeatKernelAdj (evenSigEigenvalue g o i) t 0 v) 0) ∧
      (evenSigEigenvalue g o i < 0 → apsHeatKernelAdj (evenSigEigenvalue g o i) t 0 v = 0)) :=
  ⟨apsHeatKernel_heat _ ht u v, apsHeatKernelAdj_heat _ ht u v, apsHeatKernel_boundary _ ht v,
    apsHeatKernelAdj_boundary _ ht v⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem countable_of_finite_sublevels {ι : Type*} (lam : ι → ℝ)
    (h : ∀ L : ℝ, {i | |lam i| ≤ L}.Finite) : Countable ι := by
  have hU : (Set.univ : Set ι) = ⋃ n : ℕ, {i | |lam i| ≤ n} := by
    ext i
    simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge (|lam i|)
    exact ⟨n, hn⟩
  have hc : (Set.univ : Set ι).Countable := by
    rw [hU]
    exact countable_iUnion fun n => (h n).countable
  exact Set.countable_univ_iff.mp hc

/-- The product measure `du ⊗ dV_Y` on the half-cylinder `(0, ∞) × Y`. -/
abbrev halfCylinderMeasure (g : SmoothRiemannianMetric I M) : Measure (ℝ × M) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (riemannianVolumeMeasure (I := I) (M := M) g)

/-- **Absolute convergence in `L¹` of the mode expansion of the diagonal trace density**
(`t > 0`): `Σ_i ∫_{(0,∞)×Y} |(k - k^adj)_{λ_i}(t,u,u)| |φ_i(y)|² < ∞`. -/
theorem summable_lintegral_apsCylinder_mode (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    ∑' i, ∫⁻ p, ‖(apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 -
        apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1) * evenModeDensity g o i p.2‖ₑ
      ∂halfCylinderMeasure g ≠ ⊤ := by
  let _ := riemannianVolumeMeasure_sigmaFinite (I := I) g
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  set lam := evenSigEigenvalue g o
  set a : evenSigIdx g o → ℝ := fun i => (2 * |lam i| + 2 / Real.sqrt (4 * Real.pi * t)) *
    Real.exp (-(lam i ^ 2) * t)
  have hasum : Summable a := summable_apsHeatKernel_coeff lam hc hgap hσ ht
  have hgint : Integrable fun u : ℝ => Real.exp (-(1 / t) * u ^ 2) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hgval : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / t) * u ^ 2) = Real.sqrt (Real.pi * t) / 2 := by
    rw [integral_gaussian_Ioi, div_div_eq_mul_div, div_one]
  have hmode : ∀ i, ∫⁻ p, ‖(apsHeatKernel (lam i) t p.1 p.1 -
      apsHeatKernelAdj (lam i) t p.1 p.1) * evenModeDensity g o i p.2‖ₑ ∂halfCylinderMeasure g ≤
      ENNReal.ofReal (a i * (Real.sqrt (Real.pi * t) / 2)) := by
    intro i
    have hsplit : (fun p : ℝ × M => ‖(apsHeatKernel (lam i) t p.1 p.1 -
        apsHeatKernelAdj (lam i) t p.1 p.1) * evenModeDensity g o i p.2‖ₑ) =
        fun p => ‖apsHeatKernel (lam i) t p.1 p.1 - apsHeatKernelAdj (lam i) t p.1 p.1‖ₑ *
          ‖evenModeDensity g o i p.2‖ₑ := by
      funext p; exact enorm_mul _ _
    rw [hsplit, lintegral_prod_mul
      ((continuous_apsHeatKernel_sub_diag (lam i) ht).enorm.aemeasurable)
      ((continuous_evenModeDensity g o i).enorm.aemeasurable)]
    have hY : ∫⁻ y, ‖evenModeDensity g o i y‖ₑ ∂riemannianVolumeMeasure (I := I) (M := M) g = 1 := by
      have hi : Integrable (evenModeDensity g o i)
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
        (integrable_metricExteriorInnerAt g _ _).add (integrable_metricExteriorInnerAt g _ _)
      have he : ∀ y, ‖evenModeDensity g o i y‖ₑ = ENNReal.ofReal (evenModeDensity g o i y) :=
        fun y => by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (evenModeDensity_nonneg g o i y)]
      simp_rw [he]
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (evenModeDensity_nonneg g o i)), integral_evenModeDensity,
        ENNReal.ofReal_one]
    rw [hY, mul_one]
    have hb : ∫⁻ u in Ioi (0 : ℝ), ‖apsHeatKernel (lam i) t u u - apsHeatKernelAdj (lam i) t u u‖ₑ ≤
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (a i * Real.exp (-(1 / t) * u ^ 2)) := by
      refine setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_)
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_apsHeatKernel_sub_diag_le (lam i) ht (le_of_lt hu))
    refine hb.trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hgint.const_mul (a i)).integrableOn)
      (Eventually.of_forall fun u => by positivity), integral_const_mul, hgval]
  have hsum2 : Summable fun i => a i * (Real.sqrt (Real.pi * t) / 2) :=
    hasum.mul_right _
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmode)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum2]
  exact ENNReal.ofReal_ne_top

/-- **The trace identity on the half-cylinder:**
`∫_{(0,∞)×Y} tr[K_t - K_t^adj](z,z) dz = Σ_i -sign₊(λ_i) erfc(|λ_i|√t)/2` for `t > 0`. -/
theorem integral_apsCylinderTraceDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) :
    ∫ p, apsCylinderTraceDensity g o t p ∂halfCylinderMeasure g =
      ∑' i, -apsSign (evenSigEigenvalue g o i) *
        erfc (|evenSigEigenvalue g o i| * Real.sqrt t) / 2 := by
  let _ := riemannianVolumeMeasure_sigmaFinite (I := I) g
  have hcount : Countable (evenSigIdx g o) :=
    countable_of_finite_sublevels _ (evenSigEigenvalue_spec g o).2.2.1
  unfold apsCylinderTraceDensity
  rw [integral_tsum (μ := halfCylinderMeasure g)
    (f := fun i (p : ℝ × M) => (apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 -
      apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1) * evenModeDensity g o i p.2)
    (fun i => (((continuous_apsHeatKernel_sub_diag _ ht).comp
      continuous_fst).mul ((continuous_evenModeDensity g o i).comp continuous_snd)).aestronglyMeasurable)
    (summable_lintegral_apsCylinder_mode g o ht)]
  congr 1
  funext i
  rw [integral_prod_mul (fun u => apsHeatKernel (evenSigEigenvalue g o i) t u u -
    apsHeatKernelAdj (evenSigEigenvalue g o i) t u u) (evenModeDensity g o i),
    integral_evenModeDensity, mul_one, integral_apsHeatKernel_sub _ ht]

/-- **Small-time limit of the half-cylinder trace:** under the small-time heat-trace hypothesis
`Tr(B e^{-tB²}) = O(t^{-b})`, `b < 1/2`, `∫ tr[K_t - K_t^adj] → -η̄_even(Y)` as `t → 0⁺`. -/
theorem tendsto_integral_apsCylinderTraceDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {b : ℝ}
    (hb : signedHeatTrace (evenSigEigenvalue g o) =O[𝓝[>] 0] (· ^ (-b))) (hb' : b < 1 / 2) :
    Tendsto (fun t => ((∫ p, apsCylinderTraceDensity g o t p ∂halfCylinderMeasure g : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-reducedEtaEven g o)) := by
  obtain ⟨-, -, hfinL, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  have hcount : Countable (evenSigIdx g o) := countable_of_finite_sublevels _ hfinL
  have hlim := tendsto_tsum_apsSign_mul_erfc (evenSigEigenvalue g o) hc hgap hσ hb hb'
  rw [reducedEtaEven_eq g o (isEvenSignatureEigenbasis_canonical g o)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [integral_apsCylinderTraceDensity g o ht, Complex.ofReal_tsum]

end Cylinder

end IndexTheory
