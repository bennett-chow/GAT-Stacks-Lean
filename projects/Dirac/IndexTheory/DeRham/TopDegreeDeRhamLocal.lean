import IndexTheory.DeRham.TopDegreeDeRham
import IndexTheory.DeRham.DeRhamTheoremSkeleton
import IndexTheory.DeRham.DeRhamStarShaped

/-! # Top-degree de Rham cohomology of a compact connected oriented manifold

* `exists_extDeriv_eq_of_integral_eq_zero_linear`: the compactly supported Poincaré lemma in top
  degree on a (sup-norm) ball of a linear coordinate system `L : E ≃ ℝ^{k+1}`;
* `chartTransport`: the chart expression of a form through `chartDiffeomorph`, extended by zero,
  and `exists_exteriorDerivative_eq_of_chartTransport`: a compactly supported primitive in the
  chart glues back to a primitive on `M` (Mayer–Vietoris gluing);
* `exists_exteriorDerivative_eq_of_chartBall`: the local Poincaré lemma on chart balls, for the
  manifold integral `integralTopForm` (comparison with the coordinate integral by a linear algebra
  argument: both functionals vanish on exact forms, so they have the same kernel);
* `deRhamCohomologyTopEquiv g o : H^{n+1}_{dR}(M) ≃ₗ[ℝ] ℝ` for a compact connected oriented
  boundaryless `M`, sending the class of a closed form to its integral, and
  `finrank_deRhamCohomology_top` (`= 1`).
-/

noncomputable section

namespace IndexTheory.DeRham

section ModelBall

open MeasureTheory Set Filter
open scoped ContDiff Topology

theorem openBox_neg_eq_ball (k : ℕ) {r : ℝ} (hr : 0 < r) :
    openBox k (-r) r = Metric.ball (0 : Fin k → ℝ) r := by
  rw [ball_pi _ hr]
  ext z
  simp [Real.ball_eq_Ioo]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compactly supported Poincaré lemma in top degree on a ball of a linear coordinate
system**: for a linear isomorphism `L : E ≃ ℝ^{k+1}` and the sup-norm ball `B(c, r)`, a smooth top
form on `E` with compact support in `L⁻¹ B(c, r)` and vanishing coordinate integral is the
exterior derivative of a smooth form with compact support in `L⁻¹ B(c, r)`. -/
theorem exists_extDeriv_eq_of_integral_eq_zero_linear (k : ℕ)
    (L : E ≃L[ℝ] (Fin (k + 1) → ℝ)) (c : Fin (k + 1) → ℝ) {r : ℝ} (hr : 0 < r)
    (A : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) (K : Set E) (hK : IsCompact K)
    (hKB : K ⊆ L ⁻¹' Metric.ball c r) (hsupp : Function.support A ⊆ K)
    (hint : ∫ z, A (L.symm (z + c)) (fun i => L.symm (stdBasis (k + 1) i)) = 0) :
    ∃ (η : E → E [⋀^Fin k]→L[ℝ] ℝ) (K' : Set E), ContDiff ℝ ∞ η ∧ IsCompact K' ∧
      K' ⊆ L ⁻¹' Metric.ball c r ∧ Function.support η ⊆ K' ∧ extDeriv η = A := by
  set f : (Fin (k + 1) → ℝ) → E := fun z => L.symm (z + c) with hf_def
  set g : E → (Fin (k + 1) → ℝ) := fun y => L y - c with hg_def
  have hf : ContDiff ℝ ∞ f := L.symm.contDiff.comp (contDiff_id.add contDiff_const)
  have hg : ContDiff ℝ ∞ g := L.contDiff.sub contDiff_const
  have hfd : ∀ z, fderiv ℝ f z = (L.symm : (Fin (k + 1) → ℝ) →L[ℝ] E) := fun z => by
    have h : HasFDerivAt f (((L.symm : (Fin (k + 1) → ℝ) →L[ℝ] E)).comp
        (ContinuousLinearMap.id ℝ (Fin (k + 1) → ℝ))) z :=
      (L.symm : (Fin (k + 1) → ℝ) →L[ℝ] E).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const c)
    rw [h.fderiv, ContinuousLinearMap.comp_id]
  have hgd : ∀ y, fderiv ℝ g y = (L : E →L[ℝ] (Fin (k + 1) → ℝ)) := fun y =>
    ((L : E →L[ℝ] (Fin (k + 1) → ℝ)).hasFDerivAt.sub_const c).fderiv
  have hfg : ∀ y, f (g y) = y := fun y => by simp [hf_def, hg_def]
  have hgf : ∀ z, g (f z) = z := fun z => by simp [hf_def, hg_def]
  set ϖ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    fun z => (A (f z)).compContinuousLinearMap (fderiv ℝ f z) with hϖ_def
  have hϖ : ContDiff ℝ ∞ ϖ := contDiffOn_univ.1
    (DifferentialGeometry.DifferentialForm.contDiffOn_pullback_infty f A hf.contDiffOn
      hA.contDiffOn (mapsTo_univ _ _) isOpen_univ)
  have hKz : IsCompact (g '' K) := hK.image hg.continuous
  have hKzB : g '' K ⊆ openBox (k + 1) (-r) r := by
    rw [openBox_neg_eq_ball _ hr]
    rintro _ ⟨y, hy, rfl⟩
    have h1 : L y ∈ Metric.ball c r := hKB hy
    rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
    simpa [hg_def] using h1
  have hϖsupp : Function.support ϖ ⊆ g '' K := by
    intro z hz
    refine ⟨f z, hsupp fun h0 => hz ?_, hgf z⟩
    show (A (f z)).compContinuousLinearMap (fderiv ℝ f z) = 0
    rw [h0]
    rfl
  have hϖint : ∫ z, ϖ z (stdBasis (k + 1)) = 0 := by
    simp only [hϖ_def, ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd]
    exact hint
  obtain ⟨η, K'', hη, hK'', hK''B, hηsupp, hext⟩ :=
    exists_extDeriv_eq_of_integral_eq_zero (a := -r) (b := r) (by linarith) k ϖ hϖ _ hKz hKzB
      hϖsupp hϖint
  refine ⟨fun y => (η (g y)).compContinuousLinearMap (fderiv ℝ g y), f '' K'', ?_,
    hK''.image hf.continuous, ?_, ?_, ?_⟩
  · exact contDiffOn_univ.1
      (DifferentialGeometry.DifferentialForm.contDiffOn_pullback_infty g η hg.contDiffOn
        hη.contDiffOn (mapsTo_univ _ _) isOpen_univ)
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := hK''B hz
    rw [openBox_neg_eq_ball _ hr, Metric.mem_ball, dist_zero_right] at h1
    show L (f z) ∈ Metric.ball c r
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [hf_def] using h1
  · intro y hy
    refine ⟨g y, hηsupp fun h0 => hy ?_, hfg y⟩
    show (η (g y)).compContinuousLinearMap (fderiv ℝ g y) = 0
    rw [h0]
    rfl
  · funext y
    rw [extDeriv_pullback ((hη.differentiable (by simp)) (g y)) hg.contDiffAt (by simp),
      congrFun hext (g y)]
    ext v
    simp only [hϖ_def, ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd, hgd, hfg,
      ContinuousLinearEquiv.coe_coe]
    congr 1
    funext i
    exact L.symm_apply_apply (v i)

end ModelBall

section ChartTransfer

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}

omit [I.Boundaryless] in
theorem extendByZero_of_not_mem' {W : Opens M} (α : DifferentialForm I W m) {x : M}
    (h : x ∉ W) : extendByZero I α x = 0 :=
  dite_eq_right h

theorem compContinuousLinearMap_add_neg_one_smul {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (X Y : W [⋀^Fin m]→L[ℝ] ℝ) (D : V →L[ℝ] W) (t : ℝ) :
    (X + (-1 : ℝ) • (t • Y)).compContinuousLinearMap D =
      X.compContinuousLinearMap D - t • Y.compContinuousLinearMap D := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  ring

/-- The coordinate expression on `E` of a form on `M`, through the chart at `p` restricted to
`U`, extended by zero outside the chart image. -/
def chartTransport (p : M) (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H p).source)
    (α : DifferentialForm I M m) : E → E [⋀^Fin m]→L[ℝ] ℝ :=
  extendByZero 𝓘(ℝ, E) (pullback (chartDiffeomorph I p U hU).symm
    (chartDiffeomorph I p U hU).symm.contMDiff (restrictOpens I U m α))

variable {I} {p : M} {U : Opens M} {hU : (U : Set M) ⊆ (chartAt H p).source}

theorem chartTransport_of_mem (α : DifferentialForm I M m) {y : E}
    (hy : y ∈ chartImage I p U) :
    chartTransport I p U hU α y =
      (α ((chartDiffeomorph I p U hU).symm ⟨y, hy⟩ : M)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) I (chartDiffeomorph I p U hU).symm ⟨y, hy⟩) := by
  rw [chartTransport, extendByZero_of_mem _ _ hy, pullback_apply, restrictOpens_apply]
  rfl

theorem chartTransport_sub_smul (α β : DifferentialForm I M m) (t : ℝ) (y : E) :
    chartTransport I p U hU (α - t • β) y =
      chartTransport I p U hU α y - t • chartTransport I p U hU β y := by
  by_cases hy : y ∈ chartImage I p U
  · rw [chartTransport_of_mem _ hy, chartTransport_of_mem _ hy, chartTransport_of_mem _ hy]
    rw [DifferentialForm.sub_apply, DifferentialForm.smul_apply]
    exact compContinuousLinearMap_add_neg_one_smul _ _ _ _
  · rw [chartTransport, chartTransport, chartTransport, extendByZero_of_not_mem' _ _ hy,
      extendByZero_of_not_mem' _ _ hy, extendByZero_of_not_mem' _ _ hy, smul_zero, sub_zero]

theorem support_chartTransport_subset (α : DifferentialForm I M m) :
    Function.support (chartTransport I p U hU α) ⊆ extChartAt I p '' formTSupport α := by
  intro y hy
  by_cases hyW : y ∈ chartImage I p U
  · have hne : α ((chartDiffeomorph I p U hU).symm ⟨y, hyW⟩ : M) ≠ 0 := by
      intro h0
      apply hy
      rw [chartTransport_of_mem _ hyW, h0]
      rfl
    refine ⟨_, subset_closure hne, ?_⟩
    show extChartAt I p ((extChartAt I p).symm y) = y
    exact (extChartAt I p).right_inv hyW.1
  · exact absurd (by rw [chartTransport, extendByZero_of_not_mem' _ _ hyW]) hy

theorem image_formTSupport_subset_chartImage (hU : (U : Set M) ⊆ (chartAt H p).source)
    (α : DifferentialForm I M m) (hα : formTSupport α ⊆ U) : extChartAt I p '' formTSupport α ⊆ chartImage I p U := by
  rintro _ ⟨x, hx, rfl⟩
  have hxU := hα hx
  have hxs : x ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact hU hxU
  refine ⟨(extChartAt I p).map_source hxs, ?_⟩
  show (extChartAt I p).symm (extChartAt I p x) ∈ U
  rw [(extChartAt I p).left_inv hxs]
  exact hxU

omit [I.Boundaryless] in
theorem isCompact_image_formTSupport [CompactSpace M] (hU : (U : Set M) ⊆ (chartAt H p).source)
    (α : DifferentialForm I M m) (hα : formTSupport α ⊆ U) : IsCompact (extChartAt I p '' formTSupport α) :=
  (isClosed_closure.isCompact).image_of_continuousOn
    ((continuousOn_extChartAt p).mono (by
      rw [extChartAt_source]
      exact hα.trans hU))

theorem contDiff_chartTransport [CompactSpace M] (α : DifferentialForm I M m)
    (hα : formTSupport α ⊆ U) : ContDiff ℝ ∞ (chartTransport I p U hU α) := by
  have hKc := isCompact_image_formTSupport hU α hα
  have hKW := image_formTSupport_subset_chartImage hU α hα
  have hon : ContDiffOn ℝ ∞ (chartTransport I p U hU α) (chartImage I p U) :=
    contDiffOn_extendByZero_modelSpace (chartImage I p U) _
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ chartImage I p U
  · exact hon.contDiffAt ((chartImage I p U).isOpen.mem_nhds hy)
  · have hyK : y ∉ extChartAt I p '' formTSupport α := fun h => hy (hKW h)
    have hev : chartTransport I p U hU α =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hyK] with z hz
      by_contra hne
      exact hz (support_chartTransport_subset α hne)
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **Chart transfer of exactness.** If the chart expression of a top-degree-like form `α` on
`M` (with closed support in `U`) is `extDeriv η` for a smooth `η` with compact support inside the
chart image, then `α` is exact on `M`. -/
theorem exists_exteriorDerivative_eq_of_chartTransport [T2Space M] {k : ℕ}
    (α : DifferentialForm I M (k + 1)) (hα : formTSupport α ⊆ U)
    (η : E → E [⋀^Fin k]→L[ℝ] ℝ) (hη : ContDiff ℝ ∞ η) (K' : Set E) (hK' : IsCompact K')
    (hK'W : K' ⊆ chartImage I p U) (hηsupp : Function.support η ⊆ K')
    (hext : extDeriv η = chartTransport I p U hU α) :
    ∃ γ : DifferentialForm I M k, exteriorDerivative γ = α := by
  set φ := chartDiffeomorph I p U hU with hφ
  set αU := restrictOpens I U (k + 1) α with hαU
  set β := pullback φ.symm φ.symm.contMDiff αU with hβ
  set ζ := ofModelForm (chartImage I p U) η hη.contDiffOn with hζ
  have hdζ : exteriorDerivative ζ = β := by
    apply ContMDiffSection.ext
    intro q
    rw [hζ, exteriorDerivative_ofModelForm_apply, congrFun hext q]
    exact extendByZero_val 𝓘(ℝ, E) β q
  set γU := pullback φ φ.contMDiff ζ with hγU_def
  have hdγU : exteriorDerivative γU = αU := by
    rw [hγU_def, ← exteriorDerivative_pullback, hdζ, hβ, ← pullback_comp]
    apply ContMDiffSection.ext
    intro q
    rw [pullback_apply]
    have hid : (φ.symm ∘ φ : U → U) = id := funext fun q => φ.symm_apply_apply q
    rw [hid, mfderiv_id]
    ext v
    rfl
  set C : Set M := (extChartAt I p).symm '' K' with hC_def
  have hγU : ∀ q : U, (q : M) ∉ C → γU q = 0 := by
    intro q hq
    rw [hγU_def, pullback_apply]
    have h0 : ζ (φ q) = 0 := by
      rw [hζ, ofModelForm_apply]
      by_contra hne
      refine hq ⟨(φ q : E), hηsupp hne, ?_⟩
      have hqs : (q : M) ∈ (extChartAt I p).source := by
        rw [extChartAt_source]
        exact hU q.2
      exact (extChartAt I p).left_inv hqs
    rw [h0]
    rfl
  have hC : IsCompact C := hK'.image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono fun y hy => (hK'W hy).1)
  have hCU : C ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hK'W hy).2
  set V : Opens M := ⟨(formTSupport α ∪ C)ᶜ, (isClosed_closure.union hC.isClosed).isOpen_compl⟩
    with hV_def
  have hUV : U ⊔ V = ⊤ := by
    rw [eq_top_iff]
    intro x _
    show x ∈ ((U ⊔ V : Opens M) : Set M)
    rw [Opens.coe_sup]
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr fun h => hx (h.elim (fun h1 => hα h1) (fun h2 => hCU h2))
  have hx0 : mvDifference I U V k (γU, 0) = 0 := by
    apply ContMDiffSection.ext
    intro q
    rw [mvDifference_apply, restrictIncl_apply, restrictIncl_apply]
    have hqU : (q : M) ∈ U := q.2.1
    have h1 : extendByZero I γU (q : M) = 0 := by
      rw [extendByZero_of_mem I γU hqU]
      exact hγU _ fun h => q.2.2 (Or.inr h)
    have h2 : extendByZero I (0 : DifferentialForm I V k) (q : M) = 0 := by
      by_cases hqV : (q : M) ∈ V
      · rw [extendByZero_of_mem I _ hqV]
        rfl
      · exact extendByZero_of_not_mem' I _ hqV
    rw [h1, h2]
    exact add_neg_one_smul_self _
  obtain ⟨γ, hγ⟩ := exists_mvRestrict_eq I U V hUV k (γU, 0) hx0
  refine ⟨γ, mvRestrict_injective I U V hUV (k + 1) ?_⟩
  have hγ1 : restrictOpens I U k γ = γU := congrArg Prod.fst hγ
  have hγ2 : restrictOpens I V k γ = 0 := congrArg Prod.snd hγ
  refine Prod.ext ?_ ?_
  · show restrictOpens I U (k + 1) (exteriorDerivative γ) = restrictOpens I U (k + 1) α
    rw [← exteriorDerivative_restrictOpens, hγ1, hdγU]
  · show restrictOpens I V (k + 1) (exteriorDerivative γ) = restrictOpens I V (k + 1) α
    rw [← exteriorDerivative_restrictOpens, hγ2]
    have hd0 : exteriorDerivative (0 : DifferentialForm I V k) = 0 :=
      map_zero (exteriorDerivativeLinearMap (IM := I) (M := V) k)
    rw [hd0]
    apply ContMDiffSection.ext
    intro q
    rw [restrictOpens_apply]
    show 0 = α q
    by_contra hne
    exact q.2 (Or.inl (subset_closure (Ne.symm hne)))

end ChartTransfer

section TopEquiv

open Set Filter TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

/-- A linear identification of the model space with `ℝ^{n+1}`. -/
def coordEquiv (o : ManifoldOrientation I M (n + 1)) : E ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [o.dimension_eq, Module.finrank_fin_fun])

omit [Nontrivial E] [T2Space M] [CompactSpace M] in
/-- The chart preimage of a sup-norm ball (in the linear coordinates `L`) around the chart image
of `p`. -/
def chartBallSet (L : E ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : M) (r : ℝ) : Opens M :=
  ⟨(chartAt H p).source ∩ extChartAt I p ⁻¹' (L ⁻¹' Metric.ball (L (extChartAt I p p)) r), by
    rw [← extChartAt_source (I := I)]
    exact (continuousOn_extChartAt (I := I) p).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) p)
      ((Metric.isOpen_ball (x := L (extChartAt I p p)) (ε := r)).preimage L.continuous)⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] in
theorem chartBallSet_subset_source (L : E ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : M) (r : ℝ) :
    ((chartBallSet (I := I) L p r : Opens M) : Set M) ⊆ (chartAt H p).source :=
  inter_subset_left

omit [FiniteDimensional ℝ E] [Nontrivial E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] in
theorem mem_chartBallSet_self (L : E ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : M) {r : ℝ} (hr : 0 < r) :
    p ∈ chartBallSet (I := I) L p r :=
  ⟨mem_chart_source H p, Metric.mem_ball_self hr⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
theorem exists_ball_subset_target (L : E ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : M) :
    ∃ r > 0, L ⁻¹' Metric.ball (L (extChartAt I p p)) r ⊆ (extChartAt I p).target := by
  have hT : L.symm ⁻¹' (extChartAt I p).target ∈ 𝓝 (L (extChartAt I p p)) := by
    apply L.symm.continuous.continuousAt.preimage_mem_nhds
    rw [L.symm_apply_apply]
    exact (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hT
  refine ⟨r, hr, fun y hy => ?_⟩
  have h := hball hy
  simpa using h

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem exact_of_chartBall_integral_zero (L : E ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : M) {r : ℝ}
    (hr : 0 < r)
    (hrT : L ⁻¹' Metric.ball (L (extChartAt I p p)) r ⊆ (extChartAt I p).target)
    (α : DifferentialForm I M (n + 1)) (hα : formTSupport α ⊆ chartBallSet (I := I) L p r)
    (hℓ : ∫ z, chartTransport I p (chartBallSet (I := I) L p r) (chartBallSet_subset_source L p r) α
      (L.symm (z + L (extChartAt I p p))) (fun i => L.symm (stdBasis (n + 1) i)) = 0) :
    ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α := by
  set U := chartBallSet (I := I) L p r with hU_def
  have hsub := chartBallSet_subset_source (I := I) L p r
  have hK := isCompact_image_formTSupport hsub α hα
  have hKB : extChartAt I p '' formTSupport α ⊆ L ⁻¹' Metric.ball (L (extChartAt I p p)) r := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hα hx).2
  have hA := contDiff_chartTransport (hU := hsub) α hα
  obtain ⟨η, K', hη, hK', hK'B, hηsupp, hext⟩ :=
    exists_extDeriv_eq_of_integral_eq_zero_linear n L (L (extChartAt I p p)) hr
      (chartTransport I p U hsub α) hA _ hK hKB (support_chartTransport_subset α) hℓ
  have hK'W : K' ⊆ chartImage I p U := by
    intro y hy
    have hyT := hrT (hK'B hy)
    refine ⟨hyT, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [← extChartAt_source (I := I)]
      exact (extChartAt I p).map_target hyT
    · show extChartAt I p ((extChartAt I p).symm y) ∈ L ⁻¹' Metric.ball (L (extChartAt I p p)) r
      rw [(extChartAt I p).right_inv hyT]
      exact hK'B hy
  exact exists_exteriorDerivative_eq_of_chartTransport α hα η hη K' hK' hK'W hηsupp hext

omit [FiniteDimensional ℝ E] [Nontrivial E] [T2Space M] in
theorem integrable_chartTransport (L : E ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : M) (r : ℝ)
    (β : DifferentialForm I M (n + 1)) (hβ : formTSupport β ⊆ chartBallSet (I := I) L p r) :
    Integrable fun z => chartTransport I p (chartBallSet (I := I) L p r)
      (chartBallSet_subset_source L p r) β (L.symm (z + L (extChartAt I p p)))
      (fun i => L.symm (stdBasis (n + 1) i)) := by
  have hsub := chartBallSet_subset_source (I := I) L p r
  have hc : Continuous fun z => chartTransport I p (chartBallSet (I := I) L p r) hsub β
      (L.symm (z + L (extChartAt I p p))) := (contDiff_chartTransport (hU := hsub) β hβ).continuous.comp
    (L.symm.continuous.comp (continuous_id.add continuous_const))
  refine Continuous.integrable_of_hasCompactSupport
    ((ContinuousAlternatingMap.apply ℝ E ℝ (fun i => L.symm (stdBasis (n + 1) i))).continuous.comp
      hc) ?_
  refine HasCompactSupport.intro
    (K := (fun y => L y - L (extChartAt I p p)) '' (extChartAt I p '' formTSupport β))
    ((isCompact_image_formTSupport hsub β hβ).image
      (L.continuous.sub (continuous_const (y := L (extChartAt I p p))))) fun z hz => ?_
  by_contra hne
  apply hz
  have h1 : chartTransport I p (chartBallSet (I := I) L p r) hsub β (L.symm (z + L (extChartAt I p p))) ≠ 0 :=
    fun h0 => hne (by simp only [h0]; rfl)
  refine ⟨_, support_chartTransport_subset β h1, ?_⟩
  simp

/-- **Local Poincaré lemma on chart balls**: a top form with closed support in a chart ball and
zero integral is exact. -/
theorem exists_exteriorDerivative_eq_of_chartBall (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) (L : E ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : M) {r : ℝ}
    (hr : 0 < r)
    (hrT : L ⁻¹' Metric.ball (L (extChartAt I p p)) r ⊆ (extChartAt I p).target)
    (α : DifferentialForm I M (n + 1)) (hα : formTSupport α ⊆ chartBallSet (I := I) L p r)
    (h0 : integralTopForm g o α = 0) :
    ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α := by
  set U := chartBallSet (I := I) L p r with hU_def
  have hsub := chartBallSet_subset_source (I := I) L p r
  set ℓ : DifferentialForm I M (n + 1) → ℝ := fun β => ∫ z, chartTransport I p U hsub β
    (L.symm (z + L (extChartAt I p p))) (fun i => L.symm (stdBasis (n + 1) i)) with hℓ_def
  obtain ⟨ω₀, hω₀U, hω₀pos⟩ := exists_form_formTSupport_subset_integral_pos g o U.isOpen
    ⟨p, mem_chartBallSet_self L p hr⟩
  have hℓω₀ : ℓ ω₀ ≠ 0 := by
    intro h
    obtain ⟨γ, hγ⟩ := exact_of_chartBall_integral_zero L p hr hrT ω₀ hω₀U h
    have h1 := integralTopForm_exteriorDerivative_eq_zero g o γ
    rw [hγ] at h1
    linarith
  set t := ℓ α / ℓ ω₀ with ht
  have hβU : formTSupport (α - t • ω₀) ⊆ U :=
    (formsSupportedIn I M (n + 1) (U : Set M)).sub_mem hα
      ((formsSupportedIn I M (n + 1) (U : Set M)).smul_mem t hω₀U)
  have hℓβ : ℓ (α - t • ω₀) = 0 := by
    have hiα := integrable_chartTransport L p r α hα
    have hiω := integrable_chartTransport L p r ω₀ hω₀U
    simp only [hℓ_def, chartTransport_sub_smul, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [integral_sub hiα (hiω.const_mul t), integral_const_mul]
    change ℓ α - t * ℓ ω₀ = 0
    rw [ht, div_mul_cancel₀ _ hℓω₀, sub_self]
  obtain ⟨γ, hγ⟩ := exact_of_chartBall_integral_zero L p hr hrT (α - t • ω₀) hβU hℓβ
  have hint : integralTopForm g o (α - t • ω₀) = 0 := by
    rw [← hγ]
    exact integralTopForm_exteriorDerivative_eq_zero g o γ
  have hlin : integralTopForm g o (α - t • ω₀) =
      integralTopForm g o α - t * integralTopForm g o ω₀ := by
    have h1 := map_sub (integralTopFormLinear g o) α (t • ω₀)
    rw [map_smul] at h1
    exact h1
  rw [hlin, h0, zero_sub, neg_eq_zero] at hint
  have ht0 : t = 0 := (mul_eq_zero.1 hint).resolve_right hω₀pos.ne'
  have hℓα : ℓ α = 0 := by
    rw [ht] at ht0
    exact (div_eq_zero_iff.1 ht0).resolve_right hℓω₀
  exact exact_of_chartBall_integral_zero L p hr hrT α hα hℓα

variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))

/-- On a compact connected oriented boundaryless manifold, integration is injective on
top-degree de Rham cohomology. -/
theorem integralDeRham_injective [ConnectedSpace M] :
    Function.Injective (integralDeRham (I := I) (M := M) g o) := by
  set L := coordEquiv o
  choose r hr0 hrT using fun p : M => exists_ball_subset_target (I := I) L p
  refine integralDeRham_injective_of_openCover g o
    (fun p => ((chartBallSet (I := I) L p (r p) : Opens M) : Set M))
    (fun p => (chartBallSet (I := I) L p (r p)).isOpen)
    (fun p => ⟨p, mem_chartBallSet_self L p (hr0 p)⟩) ?_
    (fun p α hα h0 => exists_exteriorDerivative_eq_of_chartBall g o L p (hr0 p) (hrT p) α hα h0)
  exact eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, mem_chartBallSet_self L p (hr0 p)⟩

/-- **Top-degree de Rham cohomology of a compact connected oriented boundaryless manifold**:
integration of top forms is a linear isomorphism `H^{n+1}_{dR}(M) ≃ ℝ`. -/
def deRhamCohomologyTopEquiv [ConnectedSpace M] :
    deRhamCohomology (IM := I) (M := M) (n + 1) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (integralDeRham g o)
    ⟨integralDeRham_injective g o, integralDeRham_surjective g o⟩

/-- The isomorphism sends the class of a closed top form to its integral. -/
theorem deRhamCohomologyTopEquiv_closedFormToDeRham [ConnectedSpace M]
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker) :
    deRhamCohomologyTopEquiv g o (closedFormToDeRham (n + 1) α) =
      integralTopForm g o (α : DifferentialForm I M (n + 1)) :=
  integralDeRham_closedFormToDeRham g o α

theorem finiteDimensional_deRhamCohomology_top [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1)) :
    FiniteDimensional ℝ (deRhamCohomology (IM := I) (M := M) (n + 1)) :=
  LinearEquiv.finiteDimensional (deRhamCohomologyTopEquiv g o).symm

theorem finrank_deRhamCohomology_top [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1)) :
    Module.finrank ℝ (deRhamCohomology (IM := I) (M := M) (n + 1)) = 1 := by
  rw [(deRhamCohomologyTopEquiv g o).finrank_eq, Module.finrank_self]

end TopEquiv

end IndexTheory.DeRham
