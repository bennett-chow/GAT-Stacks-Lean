import IndexTheory.Geometry.CollarCartan
import IndexTheory.Geometry.CollarProductStar
import IndexTheory.Geometry.APSHalfCylinderSolutions
import IndexTheory.Analysis.TimeDependentFormL2

/-!
# Closed (anti-)self-dual two-forms on the half-cylinder

For a closed oriented Riemannian three-manifold `(Y, h)` and the product `Y × ℝ` with metric
`h + du²` and the time-first orientation:

* `contMDiff_sliceFamily`, `hasDerivAt_slice`: the slices `u ↦ w|_u` of a form form a jointly
  smooth time-dependent form on `Y`, with the Cartan time derivative as alternating maps;
* `hasDerivAt_sliceL2_of_closed`: for `w` closed, `u ↦ [w|_u] ∈ L²(Y)` is differentiable with
  derivative `[(d ι_{∂u} w)|_u]`;
* `isHalfCylinderSolution_antiSelfDual` / `_selfDual`: for a closed anti-self-dual (self-dual)
  two-form, `(0, w|_u)` solves `(∂_u + B) f = 0` (`(∂_u - B) f = 0`) mode by mode;
* `lintegral_slice_lt_top_iff_asd` / `_sd`: `∫₀^∞ ‖w|_u‖²_{L²(Y)} du < ∞` iff the initial slice
  has no component along eigenvalues `≤ 0` (`≥ 0`) of `B`;
* `exists_slice_decay_antiSelfDual` / `_selfDual`: square integrable such forms decay like
  `e^{-cu}` in `L²(Y)`, with `c` the spectral gap of `B`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry Set
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section SliceFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [I.Boundaryless]

/-- **The slices of a form on `Y × ℝ` form a jointly smooth time-dependent form on `Y`.** -/
theorem contMDiff_sliceFamily {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × Y => (⟨z.2, slice z.1 w z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) := by
  intro z₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiff_snd.contMDiffAt, ?_⟩
  set y₀ := z₀.2
  set s₀ := z₀.1
  let G : ℝ × Y → E [⋀^Fin k]→L[ℝ] ℝ := fun z =>
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)
      (localRep w ((y₀, s₀) : Y × ℝ) (extChartAt I y₀ z.2, z.1))
  have hsrc : ∀ᶠ z in 𝓝 z₀, z.2 ∈ (chartAt H y₀).source :=
    (continuous_snd.continuousAt (x := z₀)).preimage_mem_nhds
      ((chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀))
  have heq : (fun z : ℝ × Y => (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial Y ℝ))
      y₀ ⟨z.2, slice z.1 w z.2⟩).2) =ᶠ[𝓝 z₀] G := by
    filter_upwards [hsrc] with z hz
    rw [continuousAlternatingMap_trivializationAt_apply]
    have ha : extChartAt I y₀ z.2 ∈ (extChartAt I y₀).target :=
      (extChartAt I y₀).map_source (by rw [extChartAt_source]; exact hz)
    have hsymm : (extChartAt I y₀).symm (extChartAt I y₀ z.2) = z.2 :=
      (extChartAt I y₀).left_inv (by rw [extChartAt_source]; exact hz)
    simp only [G]
    rw [localRep_prod w y₀ s₀ ha z.1, hsymm]
    ext v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, slice_apply_apply]
    rfl
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ heq)
  have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E × ℝ) ∞
      (fun z : ℝ × Y => (extChartAt I y₀ z.2, z.1)) z₀ :=
    ((contMDiffAt_extChartAt (I := I) (x := y₀)).comp z₀ contMDiffAt_snd).prodMk_space
      contMDiffAt_fst
  have hloc : ContDiffAt ℝ ∞ (localRep w ((y₀, s₀) : Y × ℝ)) (extChartAt I y₀ y₀, s₀) := by
    have hmem : ((y₀, s₀) : Y × ℝ) ∈ (extChartAt (I.prod 𝓘(ℝ, ℝ)) ((y₀, s₀) : Y × ℝ)).source :=
      mem_extChartAt_source _
    have ht := (extChartAt (I.prod 𝓘(ℝ, ℝ)) ((y₀, s₀) : Y × ℝ)).map_source hmem
    rw [prod_extChartAt_apply] at ht
    exact (DifferentialForm.localRep_contDiffOn w ((y₀, s₀) : Y × ℝ)).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds ht)
  have hg : ContDiffAt ℝ ∞ (fun a : E × ℝ => ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.inl ℝ E ℝ) (localRep w ((y₀, s₀) : Y × ℝ) a))
      (extChartAt I y₀ y₀, s₀) :=
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k) (F := ℝ)
      (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.contDiffAt.comp _ hloc :)
  exact ContDiffAt.comp_contMDiffAt (f := fun z : ℝ × Y => (extChartAt I y₀ z.2, z.1))
    (x := z₀) hg hin

omit [I.Boundaryless] in
theorem symmL_trivializationAt_self (y : Y) (v : E) :
    (trivializationAt E (TangentSpace I) y).symmL ℝ y v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H y)]
  exact tangentCoordChange_self (I := I) (mem_extChartAt_source y)

/-- At a fixed point, the slices of a form are a smooth curve of alternating maps. -/
theorem differentiableAt_slice {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
    (y : Y) (t : ℝ) :
    DifferentiableAt ℝ (fun r => (slice r w y : E [⋀^Fin k]→L[ℝ] ℝ)) t := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun r : ℝ => (⟨y, slice r w y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) t :=
    (contMDiff_sliceFamily w).contMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod I) t
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 := (contMDiffAt_totalSpace.mp h1).2
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun r => @id (E [⋀^Fin k]→L[ℝ] ℝ) (slice r w y)) t := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    refine (ContinuousAlternatingMap.ext fun v => ?_)
    have hT := continuousAlternatingMap_trivializationAt_apply (IM := I) (M := Y) k y y
      (slice r w y)
    refine Eq.trans ?_ (congrArg (fun L => L v) hT).symm
    show slice r w y v = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact (symmL_trivializationAt_self y (v i)).symm
  exact (contMDiffAt_iff_contDiffAt.mp h3).differentiableAt (by simp)

/-- **Time derivative of slices as alternating maps** (Cartan's formula along the collar). -/
theorem hasDerivAt_slice {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1))
    (y : Y) (t : ℝ) :
    HasDerivAt (fun r => (slice r w y : E [⋀^Fin (k + 1)]→L[ℝ] ℝ))
      ((slice t (normal (DifferentialForm.exteriorDerivative w)) y +
        DifferentialForm.exteriorDerivative (slice t (normal w)) y :
          E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) t := by
  have hd := (differentiableAt_slice w y t).hasDerivAt
  convert hd using 1
  ext u
  have h1 := hasDerivAt_slice_apply w y t u
  have h2 := (ContinuousAlternatingMap.apply ℝ E ℝ u).hasFDerivAt.comp_hasDerivAt t hd
  exact h1.unique h2

end SliceFamily

section SliceL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem slice_zero' (t : ℝ) {k : ℕ} :
    slice t (0 : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) = 0 := by
  have h := slice_smul t 0 (0 : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
  rwa [zero_smul, zero_smul] at h

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem normal_zero' {k : ℕ} :
    normal (0 : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) = 0 := by
  apply ContMDiffSection.ext
  intro p
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]

variable [T2Space Y] [CompactSpace Y]

/-- **`L²` time derivative of the slices of a closed form.** For a closed form `w` on `Y × ℝ`
(`Y` compact), `t ↦ [w|_t] ∈ L²(Y)` is differentiable with derivative `[(d ι_{∂t} w)|_t]`. -/
theorem hasDerivAt_sliceL2_of_closed (g : SmoothRiemannianMetric I Y) {k : ℕ}
    {w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)}
    (hw : DifferentialForm.exteriorDerivative w = 0) (t : ℝ) :
    HasDerivAt (fun r => Analysis.smoothFormToAlternatingL2 g (k + 1) (slice r w))
      (Analysis.smoothFormToAlternatingL2 g (k + 1)
        (slice t (DifferentialForm.exteriorDerivative (normal w)))) t := by
  refine Analysis.hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn g (fun r => slice r w)
    (fun r => slice r (DifferentialForm.exteriorDerivative (normal w))) isOpen_univ
    (contMDiff_sliceFamily _).contMDiffOn (fun s _ y => ?_) (mem_univ t)
  have h := hasDerivAt_slice w y s
  rw [hw, normal_zero', slice_zero', ← slice_exteriorDerivative] at h
  convert h using 1
  exact (zero_add _).symm

end SliceL2

section HalfCylinder
open DifferentialGeometry.Integral.L2 IndexTheory.Analysis IndexTheory.SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

omit [CompactSpace Y] in
/-- For a closed anti-self-dual two-form, `B (0, w|_t) = (0, -(d ι_{∂t} w)|_t)`. -/
theorem evenSigOp_slice_antiSelfDual (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hasd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = -w) (t : ℝ) :
    evenSignatureOperator3 h o (0, slice t w) =
      (0, -slice t (DifferentialForm.exteriorDerivative (normal w))) := by
  obtain ⟨h1, h2⟩ := antiSelfDual_closed_collar_equation h o hd hasd t
  refine Prod.ext h1 ?_
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have h3 := hasDerivAt_slice_of_closed hd y t u
  have h4 := (h2 y u).unique h3
  rw [← slice_exteriorDerivative] at h4
  show _ = (-slice t (DifferentialForm.exteriorDerivative (normal w))) y u
  rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  linarith

omit [CompactSpace Y] in
/-- For a closed self-dual two-form, `B (0, w|_t) = (0, (d ι_{∂t} w)|_t)`. -/
theorem evenSigOp_slice_selfDual (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hsd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = w) (t : ℝ) :
    evenSignatureOperator3 h o (0, slice t w) =
      (0, slice t (DifferentialForm.exteriorDerivative (normal w))) := by
  obtain ⟨h1, h2⟩ := selfDual_closed_collar_equation h o hd hsd t
  refine Prod.ext h1 ?_
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have h3 := hasDerivAt_slice_of_closed hd y t u
  have h4 := (h2 y u).unique h3
  rw [← slice_exteriorDerivative] at h4
  exact h4

theorem hasDerivAt_sliceL2_two (h : SmoothRiemannianMetric (𝓡 3) Y)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0) (u : ℝ) :
    HasDerivAt (fun r => smoothFormToAlternatingL2 h 2 (slice r w))
      (smoothFormToAlternatingL2 h 2
        (slice u (DifferentialForm.exteriorDerivative (normal w)))) u :=
  hasDerivAt_sliceL2_of_closed h (k := 1) hd u

theorem inner_evenSigBasis_zero_pair (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h o) (β : DifferentialForm (𝓡 3) Y 2) :
    inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, β)) =
      metricFormL2Inner h (evenSigForm h o i).2 β := by
  rw [← (evenSigEigenvalue_spec h o).1 i, inner_evenFormToL2]
  simp

/-- **Mode-wise time derivative of the slices of a closed two-form.** -/
theorem hasDerivAt_inner_evenSigBasis_slice (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h o)
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0) (u : ℝ) :
    HasDerivAt (fun s => inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, slice s w)))
      (inner ℝ (evenSigBasis h o i)
        (evenFormToL2 h (0, slice u (DifferentialForm.exteriorDerivative (normal w))))) u := by
  have hL := (hasDerivAt_const u (smoothFormToAlternatingL2 h 2 (evenSigForm h o i).2)).inner ℝ
    (hasDerivAt_sliceL2_two h hd u)
  have hfac : ∀ β : DifferentialForm (𝓡 3) Y 2,
      inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, β)) =
        (1 / 2 : ℝ) * inner ℝ (smoothFormToAlternatingL2 h 2 (evenSigForm h o i).2)
          (smoothFormToAlternatingL2 h 2 β) := by
    intro β
    rw [inner_evenSigBasis_zero_pair, smoothFormToAlternatingL2_inner]
    simp only [Nat.factorial]
    push_cast
    ring
  simp only [inner_zero_left, add_zero] at hL
  simp only [hfac]
  exact hL.const_mul (1 / 2 : ℝ)

omit [CompactSpace Y] in
private theorem inner_evenSigBasis_B [CompactSpace Y] (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h o)
    (v : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    inner ℝ (evenSigBasis h o i) (evenFormToL2 h (evenSignatureOperator3 h o v)) =
      evenSigEigenvalue h o i * inner ℝ (evenSigBasis h o i) (evenFormToL2 h v) := by
  have hspec := evenSigEigenvalue_spec h o
  have hsym : inner ℝ (evenFormToL2 h (evenSignatureOperator3 h o (evenSigForm h o i)))
      (evenFormToL2 h v) = inner ℝ (evenFormToL2 h (evenSigForm h o i))
        (evenFormToL2 h (evenSignatureOperator3 h o v)) := by
    rw [inner_evenFormToL2, inner_evenFormToL2]
    exact evenSignatureOperator3_symmetric h o _ v
  rw [← hspec.1 i, ← hsym, hspec.2.1 i, map_smul]
  exact real_inner_smul_left (evenFormToL2 h (evenSigForm h o i)) (evenFormToL2 h v) _

/-- **Closed anti-self-dual two-forms on the half-cylinder solve `(∂_u + B) f = 0`.** -/
theorem isHalfCylinderSolution_antiSelfDual (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hasd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = -w) :
    IsHalfCylinderSolution (evenSigBasis h o) (evenSigEigenvalue h o)
      (fun u => evenFormToL2 h (0, slice u w)) := by
  intro i u _
  have h1 := (hasDerivAt_inner_evenSigBasis_slice h o i hd u).hasDerivWithinAt
    (s := Ici (0 : ℝ))
  have hneg : ((0 : DifferentialForm (𝓡 3) Y 0),
      slice u (DifferentialForm.exteriorDerivative (normal w))) =
      -evenSignatureOperator3 h o (0, slice u w) := by
    rw [evenSigOp_slice_antiSelfDual h o hd hasd u, Prod.neg_mk, neg_zero, neg_neg]
  rw [hneg, map_neg, inner_neg_right, inner_evenSigBasis_B] at h1
  convert h1 using 1
  ring

/-- **Closed self-dual two-forms on the half-cylinder solve `(∂_u - B) f = 0`**, i.e. the
model with eigenvalues `-λ`. -/
theorem isHalfCylinderSolution_selfDual (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hsd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = w) :
    IsHalfCylinderSolution (evenSigBasis h o) (fun i => -evenSigEigenvalue h o i)
      (fun u => evenFormToL2 h (0, slice u w)) := by
  intro i u _
  have h1 := (hasDerivAt_inner_evenSigBasis_slice h o i hd u).hasDerivWithinAt
    (s := Ici (0 : ℝ))
  rw [← evenSigOp_slice_selfDual h o hd hsd u, inner_evenSigBasis_B] at h1
  convert h1 using 1
  ring

end HalfCylinder

section Decay
open IndexTheory.SpectralEta
variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {b : HilbertBasis ι ℝ V} {lam : ι → ℝ}

/-- **Exponential decay on the half-cylinder.** If a mode-wise solution has no initial
component along modes with `λᵢ < c`, then `‖f u‖² ≤ e^{-2cu} ‖f 0‖²` for `u ≥ 0`. -/
theorem halfCylinder_norm_sq_le_exp {f : ℝ → V} (hf : IsHalfCylinderSolution b lam f)
    {c : ℝ} (hc : ∀ i, lam i < c → inner ℝ (b i) (f 0) = 0) {u : ℝ} (hu : 0 ≤ u) :
    ‖f u‖ ^ 2 ≤ Real.exp (-2 * c * u) * ‖f 0‖ ^ 2 := by
  rw [HilbertBasis.norm_sq_eq_tsum_inner_sq b, HilbertBasis.norm_sq_eq_tsum_inner_sq b,
    ← tsum_mul_left]
  have hterm : ∀ i, inner ℝ (b i) (f u) ^ 2 ≤ Real.exp (-2 * c * u) * inner ℝ (b i) (f 0) ^ 2 := by
    intro i
    rw [hf.inner_eq i hu, mul_pow, sq (Real.exp _), ← Real.exp_add]
    by_cases hi : lam i < c
    · rw [hc i hi]
      simp
    · push Not at hi
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith
  exact Summable.tsum_le_tsum hterm (HilbertBasis.summable_inner_sq b _)
    ((HilbertBasis.summable_inner_sq b _).mul_left _)

end Decay

section HalfCylinderL2
open DifferentialGeometry.Integral.L2 IndexTheory.Analysis IndexTheory.SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

theorem norm_sq_evenFormToL2_zero_pair (h : SmoothRiemannianMetric (𝓡 3) Y)
    (β : DifferentialForm (𝓡 3) Y 2) :
    ‖evenFormToL2 h (0, β)‖ ^ 2 = metricFormL2Inner h β β := by
  rw [← real_inner_self_eq_norm_sq, inner_evenFormToL2]
  simp

/-- **`L²` closed anti-self-dual forms on the half-cylinder.** For a closed anti-self-dual
two-form `w` on `Y × ℝ`, `∫₀^∞ ‖w|_u‖²_{L²(Y)} du < ∞` iff `w|_0` has no component along the
eigenforms of `B` with eigenvalue `≤ 0`. -/
theorem lintegral_slice_lt_top_iff_asd (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hasd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = -w) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (metricFormL2Inner h (slice u w) (slice u w))) < ⊤ ↔
      ∀ i, evenSigEigenvalue h o i ≤ 0 →
        inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, slice 0 w)) = 0 := by
  simp_rw [← norm_sq_evenFormToL2_zero_pair]
  exact halfCylinderB_lintegral_lt_top_iff h o (isHalfCylinderSolution_antiSelfDual h o hd hasd)

/-- **`L²` closed self-dual forms on the half-cylinder.** For a closed self-dual two-form,
square integrability is the vanishing of the components along eigenvalues `≥ 0`. -/
theorem lintegral_slice_lt_top_iff_sd (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hsd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = w) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (metricFormL2Inner h (slice u w) (slice u w))) < ⊤ ↔
      ∀ i, 0 ≤ evenSigEigenvalue h o i →
        inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, slice 0 w)) = 0 := by
  have := countable_evenSigIdx h o
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec h o).2.2.2.1
  have hgap' : ∀ i, -evenSigEigenvalue h o i = 0 ∨ c ≤ |-evenSigEigenvalue h o i| := by
    intro i
    rcases hgap i with h0 | h0
    · left
      rw [h0, neg_zero]
    · right
      rwa [abs_neg]
  simp_rw [← norm_sq_evenFormToL2_zero_pair]
  rw [(isHalfCylinderSolution_selfDual h o hd hsd).lintegral_norm_sq_lt_top_iff hc hgap']
  simp only [neg_nonpos]

/-- **Exponential decay of `L²` closed anti-self-dual forms.** With `c > 0` the spectral gap of
`B`, `‖w|_u‖²_{L²(Y)} ≤ e^{-2cu} ‖w|_0‖²_{L²(Y)}` for `u ≥ 0`. -/
theorem exists_slice_decay_antiSelfDual (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hasd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = -w)
    (hL2 : (∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (metricFormL2Inner h (slice u w) (slice u w))) < ⊤) :
    ∃ c > 0, ∀ u, 0 ≤ u → metricFormL2Inner h (slice u w) (slice u w) ≤
      Real.exp (-2 * c * u) * metricFormL2Inner h (slice 0 w) (slice 0 w) := by
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec h o).2.2.2.1
  have hmodes := (lintegral_slice_lt_top_iff_asd h o hd hasd).mp hL2
  refine ⟨c, hc, fun u hu => ?_⟩
  rw [← norm_sq_evenFormToL2_zero_pair, ← norm_sq_evenFormToL2_zero_pair]
  refine halfCylinder_norm_sq_le_exp (isHalfCylinderSolution_antiSelfDual h o hd hasd)
    (fun i hi => ?_) hu
  apply hmodes i
  rcases hgap i with h0 | h0
  · exact h0.le
  · by_contra hpos
    push Not at hpos
    rw [abs_of_pos hpos] at h0
    linarith

/-- **Exponential decay of `L²` closed self-dual forms.** -/
theorem exists_slice_decay_selfDual (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hsd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = w)
    (hL2 : (∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (metricFormL2Inner h (slice u w) (slice u w))) < ⊤) :
    ∃ c > 0, ∀ u, 0 ≤ u → metricFormL2Inner h (slice u w) (slice u w) ≤
      Real.exp (-2 * c * u) * metricFormL2Inner h (slice 0 w) (slice 0 w) := by
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec h o).2.2.2.1
  have hmodes := (lintegral_slice_lt_top_iff_sd h o hd hsd).mp hL2
  refine ⟨c, hc, fun u hu => ?_⟩
  rw [← norm_sq_evenFormToL2_zero_pair, ← norm_sq_evenFormToL2_zero_pair]
  refine halfCylinder_norm_sq_le_exp (isHalfCylinderSolution_selfDual h o hd hsd)
    (fun i hi => ?_) hu
  apply hmodes i
  rcases hgap i with h0 | h0
  · exact h0.ge
  · by_contra hneg
    push Not at hneg
    rw [abs_of_neg hneg] at h0
    linarith

end HalfCylinderL2

end Collar

end IndexTheory
