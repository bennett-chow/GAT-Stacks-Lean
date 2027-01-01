import IndexTheory.Hodge.CylindricalEndL2Layer
import IndexTheory.Geometry.CollarNeckPush
import IndexTheory.Geometry.HodgeLaplacianTwoForm

/-!
# Weyl's lemma, `L²` bookkeeping (steps W1, W4)

On an oriented Riemannian four-manifold `U` (σ-compact, Hausdorff):

* `isCompact_support_exteriorDerivative`, `…_star…`: `d` and the stars do not enlarge supports.
* `inner_hodgeLaplacian_eq_zero` (W1): an element `w` of the `L²` completion that is weakly closed and
  coclosed annihilates `Δψ` for every compactly supported two-form `ψ`.
* `exists_exhaustion_cutoffs`, `cutoffForm`: smooth compactly supported cutoffs `χₙ ∈ [0,1]`,
  eventually `1` at every point.
* `tendsto_cutoff_sub` (W4): `χₙ v → v` in `L²` for every smooth `L²` two-form `v`.
* `eq_of_inner_compactSupport`: elements of the completion are determined by their pairings with
  compactly supported smooth two-forms.
* `exists_toL2Hilbert_eq_of_pairing`: a smooth two-form `v` whose integral pairings with compactly
  supported two-forms are those of `w` is square integrable and represents `w`.
-/

noncomputable section

open Manifold DifferentialGeometry Set Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped RealInnerProductSpace

namespace Weyl

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-! ### Supports -/

section Support

omit [T2Space U] [SigmaCompactSpace U] in
theorem closure_support_exteriorDerivative_subset {k : ℕ} (α : DifferentialForm 𝓘₄ U k) :
    closure {x | DifferentialForm.exteriorDerivative α x ≠ 0} ⊆ closure {x | α x ≠ 0} := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hn
  apply hx
  refine exteriorDerivative_apply_eq_zero_of_isOpen isClosed_closure.isOpen_compl
    (fun z hz => ?_) hn
  by_contra h
  exact hz (subset_closure h)

omit [T2Space U] [SigmaCompactSpace U] in
theorem isCompact_support_exteriorDerivative {k : ℕ} {α : DifferentialForm 𝓘₄ U k}
    (hα : IsCompact (closure {x | α x ≠ 0})) :
    IsCompact (closure {x | DifferentialForm.exteriorDerivative α x ≠ 0}) :=
  hα.of_isClosed_subset isClosed_closure (closure_support_exteriorDerivative_subset α)

omit [T2Space U] [SigmaCompactSpace U] in
theorem isCompact_support_star2 (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) {α : DifferentialForm 𝓘₄ U 2}
    (hα : IsCompact (closure {x | α x ≠ 0})) :
    IsCompact (closure {x | metricHodgeStarTwoForm g o α x ≠ 0}) :=
  hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx (by
    rw [← metricExteriorInnerAt_self_eq_zero g x, metricExteriorInnerAt_hodgeStarTwoForm, h0,
      metricExteriorInnerAt_zero_left]))

omit [T2Space U] [SigmaCompactSpace U] in
theorem isCompact_support_star3 (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) {α : DifferentialForm 𝓘₄ U 3}
    (hα : IsCompact (closure {x | α x ≠ 0})) :
    IsCompact (closure {x | metricHodgeStarThreeForm g o α x ≠ 0}) :=
  hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx (by
    rw [← metricExteriorInnerAt_self_eq_zero g x, metricExteriorInnerAt_hodgeStarThreeForm, h0,
      metricExteriorInnerAt_zero_left]))

omit [T2Space U] [SigmaCompactSpace U] in
theorem isCompact_support_neg {k : ℕ} {α : DifferentialForm 𝓘₄ U k}
    (hα : IsCompact (closure {x | α x ≠ 0})) : IsCompact (closure {x | (-α) x ≠ 0}) :=
  hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx (by
    simp [DifferentialForm.neg_apply, h0]))

end Support

/-! ### W1: weak harmonicity against the Hodge Laplacian -/

section Laplacian

variable (g : SmoothRiemannianMetric 𝓘₄ U)

theorem toL2Hilbert_congr {v v' : DifferentialForm 𝓘₄ U 2} (h : v = v') (hv : v ∈ l2TwoForms g)
    (hv' : v' ∈ l2TwoForms g) : toL2Hilbert g v hv = toL2Hilbert g v' hv' := by
  subst h
  rfl

theorem toL2Hilbert_add {v v' : DifferentialForm 𝓘₄ U 2} (hv : v ∈ l2TwoForms g)
    (hv' : v' ∈ l2TwoForms g) (hvv : v + v' ∈ l2TwoForms g) :
    toL2Hilbert g (v + v') hvv = toL2Hilbert g v hv + toL2Hilbert g v' hv' := by
  unfold toL2Hilbert
  rw [← UniformSpace.Completion.coe_add]
  rfl

variable (o : ManifoldOrientation 𝓘₄ U 4)

/-- **W1.** A weakly closed and coclosed `L²` element annihilates `Δψ` for every compactly
supported smooth two-form `ψ`. -/
theorem inner_hodgeLaplacian_eq_zero (w : L2TwoFormHilbert g)
    (hco : ∀ φ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | φ p ≠ 0}) →
      ∀ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g, ⟪w, toL2Hilbert g _ hd⟫ = 0)
    (hcl : ∀ θ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | θ p ≠ 0}) →
      ∀ hd : metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) ∈ l2TwoForms g,
        ⟪w, toL2Hilbert g _ hd⟫ = 0)
    {ψ : DifferentialForm 𝓘₄ U 2} (hψ : IsCompact (closure {x | ψ x ≠ 0}))
    (hL : metricHodgeLaplacianTwoForm g o ψ ∈ l2TwoForms g) :
    ⟪w, toL2Hilbert g _ hL⟫ = 0 := by
  set φ : DifferentialForm 𝓘₄ U 1 := metricCodifferentialTwoForm g o ψ with hφ
  set θ : DifferentialForm 𝓘₄ U 1 :=
    -metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative ψ) with hθ
  have hφc : IsCompact (closure {p | φ p ≠ 0}) := by
    rw [hφ, metricCodifferentialTwoForm_apply]
    exact isCompact_support_neg (isCompact_support_star3 g o
      (isCompact_support_exteriorDerivative (isCompact_support_star2 g o hψ)))
  have hθc : IsCompact (closure {p | θ p ≠ 0}) :=
    isCompact_support_neg (isCompact_support_star3 g o (isCompact_support_exteriorDerivative hψ))
  have hsplit : metricHodgeLaplacianTwoForm g o ψ = DifferentialForm.exteriorDerivative φ +
      metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) := by
    have hdn : DifferentialForm.exteriorDerivative
        (-metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative ψ)) =
        -DifferentialForm.exteriorDerivative
          (metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative ψ)) :=
      (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓘₄) (M := U) 1).map_neg _
    rw [metricHodgeLaplacianTwoForm_apply, metricCodifferentialThreeForm_apply, hθ, hdn, map_neg]
  have h1 : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g :=
    mem_l2TwoForms_of_isCompact g (isCompact_support_exteriorDerivative hφc)
  have h2 : metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) ∈ l2TwoForms g :=
    mem_l2TwoForms_of_isCompact g (isCompact_support_star2 g o
      (isCompact_support_exteriorDerivative hθc))
  rw [toL2Hilbert_congr g hsplit hL (add_mem h1 h2), toL2Hilbert_add g h1 h2, inner_add_right,
    hco φ hφc h1, hcl θ hθc h2, add_zero]

end Laplacian

/-! ### W4: cutoffs, density and identification -/

section Cutoff

/-- Smooth compactly supported cutoffs exhausting `U`. -/
theorem exists_exhaustion_cutoffs :
    ∃ χ : ℕ → U → ℝ, (∀ n, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (χ n)) ∧ (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, IsCompact (tsupport (χ n))) ∧ ∀ x, ∀ᶠ n in atTop, χ n x = 1 := by
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) U
  let K : CompactExhaustion U := CompactExhaustion.choice U
  have hd : ∀ n, Disjoint (interior (K (n + 1)))ᶜ (K n) := fun n =>
    disjoint_compl_left_iff_subset.mpr (K.subset_interior_succ n)
  choose f hf0 hf1 hf01 using fun n => exists_contMDiffMap_zero_one_of_isClosed 𝓘₄
    (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl (K.isCompact n).isClosed (hd n)
  refine ⟨fun n => f n, fun n => (f n).contMDiff, fun n x => hf01 n x, fun n => ?_, fun x => ?_⟩
  · refine (K.isCompact (n + 1)).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) (K.isCompact (n + 1)).isClosed
    by_contra hn
    exact hx (hf0 n (fun hi => hn (interior_subset hi)))
  · obtain ⟨N, hN⟩ := K.exists_mem x
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hf1 n (K.subset hn hN)

/-- A smooth cutoff of a two-form. -/
def cutoffForm (χ : U → ℝ) (hχ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ χ) (v : DifferentialForm 𝓘₄ U 2) :
    DifferentialForm 𝓘₄ U 2 :=
  ⟨fun x => χ x • v x, fun x => (hχ x).smul_section (v.contMDiff x)⟩

omit [T2Space U] [SigmaCompactSpace U] in
theorem cutoffForm_apply (χ : U → ℝ) (hχ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ χ)
    (v : DifferentialForm 𝓘₄ U 2) (x : U) : cutoffForm χ hχ v x = χ x • v x := rfl

omit [T2Space U] [SigmaCompactSpace U] in
theorem isCompact_support_cutoffForm (χ : U → ℝ) (hχ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ χ)
    (hc : IsCompact (tsupport χ)) (v : DifferentialForm 𝓘₄ U 2) :
    IsCompact (closure {x | cutoffForm χ hχ v x ≠ 0}) :=
  hc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx (by
    rw [cutoffForm_apply, show χ x = 0 from h0, zero_smul]))

variable (g : SmoothRiemannianMetric 𝓘₄ U)

omit [T2Space U] [SigmaCompactSpace U] in
theorem metricExteriorInnerAt_smul_smul (a b : ℝ) (x : U)
    (v w : TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (a • v) (b • w) = a * b * metricExteriorInnerAt g x v w := by
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x v (b • w),
    metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x w v]
  ring

/-- **W4: cutoffs converge in `L²`.** -/
theorem tendsto_cutoff_sub {χ : ℕ → U → ℝ} (hχ : ∀ n, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (χ n))
    (h01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1) (h1 : ∀ x, ∀ᶠ n in atTop, χ n x = 1)
    {v : DifferentialForm 𝓘₄ U 2} (hv : v ∈ l2TwoForms g) :
    Tendsto (fun n => metricFormL2Inner g (cutoffForm (χ n) (hχ n) v - v)
      (cutoffForm (χ n) (hχ n) v - v)) atTop (𝓝 0) := by
  have hpt : ∀ n x, metricExteriorInnerAt g x ((cutoffForm (χ n) (hχ n) v - v) x)
      ((cutoffForm (χ n) (hχ n) v - v) x) =
        (χ n x - 1) ^ 2 * metricExteriorInnerAt g x (v x) (v x) := by
    intro n x
    rw [DifferentialForm.sub_apply, cutoffForm_apply, ← add_smul, metricExteriorInnerAt_smul_smul]
    ring
  unfold metricFormL2Inner
  simp_rw [hpt]
  have hlim : ∫ x, (0 : ℝ) ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0 := integral_zero _ _
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence
    (fun x => metricExteriorInnerAt g x (v x) (v x)) (fun n => ?_) hv (fun n => ?_) ?_
  · exact ((((hχ n).continuous.sub continuous_const).pow 2).mul
      (contMDiff_metricExteriorInnerAt g v v).continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    have hx := h01 n x
    have hnn := metricExteriorInnerAt_self_nonneg g x (v x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    have hs : (χ n x - 1) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith
  · refine Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1 x] with n hn
    rw [hn]
    ring

end Cutoff

section Identify

variable (g : SmoothRiemannianMetric 𝓘₄ U)

theorem inner_toL2Hilbert_sub {v v' : DifferentialForm 𝓘₄ U 2} (hv : v ∈ l2TwoForms g)
    (hv' : v' ∈ l2TwoForms g) :
    ‖toL2Hilbert g v hv - toL2Hilbert g v' hv'‖ ^ 2 =
      metricFormL2Inner g (v - v') (v - v') := by
  have hs : v - v' ∈ l2TwoForms g := sub_mem hv hv'
  have he : toL2Hilbert g v hv - toL2Hilbert g v' hv' = toL2Hilbert g (v - v') hs := by
    have := toL2Hilbert_add g hs hv' (by simpa using hv)
    rw [toL2Hilbert_congr g (sub_add_cancel v v') (by simpa using hv) hv] at this
    rw [this]
    abel
  rw [he, ← real_inner_self_eq_norm_sq, inner_toL2Hilbert]

/-- Elements of the `L²` completion are determined by their pairings with compactly supported
smooth two-forms. -/
theorem eq_of_inner_compactSupport {w₁ w₂ : L2TwoFormHilbert g}
    (h : ∀ ψ : DifferentialForm 𝓘₄ U 2, IsCompact (closure {x | ψ x ≠ 0}) →
      ∀ hψ : ψ ∈ l2TwoForms g, ⟪w₁, toL2Hilbert g ψ hψ⟫ = ⟪w₂, toL2Hilbert g ψ hψ⟫) :
    w₁ = w₂ := by
  obtain ⟨χ, hχ, h01, hc, h1⟩ := exists_exhaustion_cutoffs (U := U)
  set d := w₁ - w₂
  have hd : ∀ ψ : DifferentialForm 𝓘₄ U 2, IsCompact (closure {x | ψ x ≠ 0}) →
      ∀ hψ : ψ ∈ l2TwoForms g, ⟪d, toL2Hilbert g ψ hψ⟫ = 0 := fun ψ hψc hψ => by
    rw [inner_sub_left, h ψ hψc hψ, sub_self]
  -- `d` is orthogonal to every smooth `L²` form
  have hsm : ∀ x : L2TwoForm g, ⟪d, (x : L2TwoFormHilbert g)⟫ = 0 := by
    intro x
    set v := L2TwoForm.form g x
    have hv : v ∈ l2TwoForms g := L2TwoForm.form_mem g x
    have hxv : (x : L2TwoFormHilbert g) = toL2Hilbert g v hv := rfl
    have hcm : ∀ n, cutoffForm (χ n) (hχ n) v ∈ l2TwoForms g := fun n =>
      mem_l2TwoForms_of_isCompact g (isCompact_support_cutoffForm _ _ (hc n) v)
    have hT := tendsto_cutoff_sub g hχ h01 h1 hv
    have hconv : Tendsto (fun n => toL2Hilbert g _ (hcm n)) atTop (𝓝 (toL2Hilbert g v hv)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n => ‖toL2Hilbert g _ (hcm n) - toL2Hilbert g v hv‖ ^ 2) atTop
          (𝓝 0) := by
        simp_rw [inner_toL2Hilbert_sub]
        exact hT
      have := hsq.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    have hlim : Tendsto (fun n => ⟪d, toL2Hilbert g _ (hcm n)⟫) atTop
        (𝓝 ⟪d, toL2Hilbert g v hv⟫) := tendsto_const_nhds.inner hconv
    rw [hxv]
    refine tendsto_nhds_unique hlim ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (hd _ (isCompact_support_cutoffForm _ _ (hc n) v) (hcm n)).symm
  have hall : ∀ y : L2TwoFormHilbert g, ⟪d, y⟫ = 0 := by
    intro y
    refine UniformSpace.Completion.induction_on y
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hsm
  have hd0 : d = 0 := inner_self_eq_zero.mp (hall d)
  exact sub_eq_zero.mp hd0

/-- **W4: identification.** A smooth two-form whose integral pairings with compactly supported
two-forms are those of `w` is square integrable and represents `w`. -/
theorem exists_toL2Hilbert_eq_of_pairing (w : L2TwoFormHilbert g) (v : DifferentialForm 𝓘₄ U 2)
    (h : ∀ ψ : DifferentialForm 𝓘₄ U 2, IsCompact (closure {x | ψ x ≠ 0}) →
      ∀ hψ : ψ ∈ l2TwoForms g, ⟪w, toL2Hilbert g ψ hψ⟫ = metricFormL2Inner g v ψ) :
    ∃ hv : v ∈ l2TwoForms g, toL2Hilbert g v hv = w := by
  obtain ⟨χ, hχ, h01, hc, h1⟩ := exists_exhaustion_cutoffs (U := U)
  set μ := riemannianVolumeMeasure (I := 𝓘₄) (M := U) g
  let c2 : ℕ → U → ℝ := fun n x => χ n x * χ n x
  have hc2 : ∀ n, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (c2 n) := fun n => (hχ n).mul (hχ n)
  have hc2c : ∀ n, IsCompact (tsupport (c2 n)) := fun n =>
    (hc n).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_left (f := χ n) (g := χ n))
  have hc201 : ∀ n x, 0 ≤ c2 n x ∧ c2 n x ≤ 1 := fun n x => by
    have := h01 n x
    exact ⟨mul_nonneg this.1 this.1, by nlinarith [this.1, this.2]⟩
  set ψ : ℕ → DifferentialForm 𝓘₄ U 2 := fun n => cutoffForm (c2 n) (hc2 n) v
  have hψc : ∀ n, IsCompact (closure {x | ψ n x ≠ 0}) := fun n =>
    isCompact_support_cutoffForm _ _ (hc2c n) v
  have hψL : ∀ n, ψ n ∈ l2TwoForms g := fun n => mem_l2TwoForms_of_isCompact g (hψc n)
  have hχL : ∀ n, cutoffForm (χ n) (hχ n) v ∈ l2TwoForms g := fun n =>
    mem_l2TwoForms_of_isCompact g (isCompact_support_cutoffForm _ _ (hc n) v)
  set F : U → ℝ := fun x => metricExteriorInnerAt g x (v x) (v x)
  have hF0 : ∀ x, 0 ≤ F x := fun x => metricExteriorInnerAt_self_nonneg g x (v x)
  have hFc : Continuous F := (contMDiff_metricExteriorInnerAt g v v).continuous
  set a : ℕ → ℝ := fun n => ∫ x, c2 n x * F x ∂μ
  have hint : ∀ n, Integrable (fun x => c2 n x * F x) μ := fun n =>
    (hχL n).congr (Eventually.of_forall fun x => by
      show metricExteriorInnerAt g x (χ n x • v x) (χ n x • v x) = c2 n x * F x
      rw [metricExteriorInnerAt_smul_smul])
  have hint2 : ∀ n, Integrable (fun x => c2 n x * c2 n x * F x) μ := fun n =>
    (hψL n).congr (Eventually.of_forall fun x => by
      show metricExteriorInnerAt g x (c2 n x • v x) (c2 n x • v x) = c2 n x * c2 n x * F x
      rw [metricExteriorInnerAt_smul_smul])
  have ha0 : ∀ n, 0 ≤ a n := fun n =>
    integral_nonneg fun x => mul_nonneg (hc201 n x).1 (hF0 x)
  have ha : ∀ n, a n ≤ ‖w‖ ^ 2 := by
    intro n
    have hpair : a n = ⟪w, toL2Hilbert g (ψ n) (hψL n)⟫ := by
      rw [h _ (hψc n) (hψL n)]
      unfold metricFormL2Inner
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show c2 n x * F x = metricExteriorInnerAt g x (v x) (c2 n x • v x)
      rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left,
        metricExteriorInnerAt_symm]
    set s := ‖toL2Hilbert g (ψ n) (hψL n)‖
    have hs2 : s ^ 2 ≤ a n := by
      rw [← real_inner_self_eq_norm_sq, inner_toL2Hilbert]
      unfold metricFormL2Inner
      have he : ∀ x, metricExteriorInnerAt g x (ψ n x) (ψ n x) = c2 n x * c2 n x * F x :=
        fun x => metricExteriorInnerAt_smul_smul g _ _ x _ _
      simp_rw [he]
      refine integral_mono (hint2 n) (hint n) fun x => ?_
      have hcx := hc201 n x
      have hFx := hF0 x
      show c2 n x * c2 n x * F x ≤ c2 n x * F x
      nlinarith [mul_nonneg (mul_nonneg hcx.1 hFx) (sub_nonneg.mpr hcx.2)]
    have hle : a n ≤ ‖w‖ * s := by
      rw [hpair]
      exact real_inner_le_norm _ _
    have hs0 : 0 ≤ s := norm_nonneg _
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    rcases (ha0 n).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have e1 : a n * a n ≤ (‖w‖ * s) * (‖w‖ * s) := mul_self_le_mul_self (ha0 n) hle
      have e2 : ‖w‖ ^ 2 * s ^ 2 ≤ ‖w‖ ^ 2 * a n := mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
      have e3 : a n * a n ≤ ‖w‖ ^ 2 * a n :=
        e1.trans (by rw [show (‖w‖ * s) * (‖w‖ * s) = ‖w‖ ^ 2 * s ^ 2 by ring]; exact e2)
      exact le_of_mul_le_mul_right e3 hpos
  -- Fatou
  have hlin : ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≤ ENNReal.ofReal (‖w‖ ^ 2) := by
    have hpt : ∀ x, liminf (fun n => ENNReal.ofReal (c2 n x * F x)) atTop =
        ENNReal.ofReal (F x) := fun x => by
      refine (tendsto_const_nhds.congr' ?_).liminf_eq
      filter_upwards [h1 x] with n hn
      show ENNReal.ofReal (F x) = ENNReal.ofReal (χ n x * χ n x * F x)
      rw [hn, one_mul, one_mul]
    calc ∫⁻ x, ENNReal.ofReal (F x) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (c2 n x * F x)) atTop ∂μ := by
          simp_rw [hpt]
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (c2 n x * F x) ∂μ) atTop :=
          lintegral_liminf_le' fun n =>
            (((hc2 n).continuous.mul hFc).measurable.ennreal_ofReal).aemeasurable
      _ ≤ ENNReal.ofReal (‖w‖ ^ 2) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
            (Eventually.of_forall fun x => mul_nonneg (hc201 n x).1 (hF0 x))]
          exact ENNReal.ofReal_le_ofReal (ha n)
  have hvL : v ∈ l2TwoForms g := by
    show Integrable F μ
    refine ⟨hFc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hvL, eq_of_inner_compactSupport g fun φ hφc hφ => ?_⟩
  rw [inner_toL2Hilbert, h φ hφc hφ]

end Identify

end Weyl

end IndexTheory

end
