import IndexTheory.Index.ExteriorCoordinateBound
import IndexTheory.Index.MetricCotangentFiniteWordBounds
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricExteriorLocalFormula4
open Bundle Filter Set DifferentialGeometry
open MetricComplexCotangent Spin4 Spin4.VariationWeitzenbock4
open HermitianSectionChartL2 SmoothDPlus4 ExteriorCoordinateBound
open scoped Manifold ContDiff Topology
local notation "E" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- Actual scalar projection of the metric C4 coordinate, with the inherited
real structure on the complex coordinate space. -/
def realComponent (r : Fin 4) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)

def scalarComponent (b : M) (ρ : M → ℝ)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) : M → ℝ :=
  fun x => realComponent r (cutoffCoordinates I b ρ (Q.fromRealForm α) x)

theorem scalarComponent_contMDiff (b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hb : tsupport ρ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) :
    ContMDiff I 𝓘(ℝ) ∞ (scalarComponent Q b ρ α r) :=
  (realComponent r).contDiff.contMDiff.comp
    (contMDiff_cutoffCoordinates I b hρ hb (Q.fromRealForm α))

theorem scalarComponent_apply (b : M) (ρ : M → ℝ)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) {x : M}
    (hx : x ∈ Q.baseSet (Q.indexAt b)) :
    scalarComponent Q b ρ α r x = ρ x * α x
      (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) := by
  have hx' : x ∈ (trivializationAt C4 Q.complexCore.Fiber b).baseSet := hx
  unfold scalarComponent cutoffCoordinates
  rw [(trivializationAt C4 Q.complexCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hx']
  change ((ρ x • (Q.complexCore.localTriv (Q.indexAt b) ⟨x,Q.fromRealForm α x⟩).2).ofLp r).re = _
  simp only [PiLp.smul_apply,Complex.real_smul,Q.localTriv_fromRealForm,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem coframe_contMDiffOn (i : ι) (r : Fin 4) :
    ContMDiffOn I (I.prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
      (fun x => (⟨x,(EuclideanSpace.proj r).comp
        ((Q.coframe i x).toContinuousLinearEquiv g).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x)))
      (Q.baseSet i) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g (Q.coframe i)
  · intro j
    exact (Q.contMDiffOn_inverse i (EuclideanSpace.single j 1)).contMDiffAt
      ((Q.isOpen_baseSet i).mem_nhds hx)
  · intro j
    have he : (fun y => (EuclideanSpace.proj r)
        (((Q.coframe i y).toContinuousLinearEquiv g)
          (((Q.coframe i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)))) =
        fun _ : M => (EuclideanSpace.proj r) (EuclideanSpace.single j 1) := by
      funext y
      rw [ContinuousLinearEquiv.apply_symm_apply]
    change ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (EuclideanSpace.proj r)
      (((Q.coframe i y).toContinuousLinearEquiv g)
        (((Q.coframe i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)))) x
    rw [he]
    exact contMDiffAt_const

/-- A fixed smooth supported extension of each genuine metric coframe
covector. The extension is constructed before the variable input form. -/
def extendedCoframe (b : M) (η : C^∞⟮I, M; ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b)) (r : Fin 4) :
    SmoothRealOneForm (I := I) (M := M) :=
  ⟨fun x => η x • (EuclideanSpace.proj r).comp
      ((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).toContinuousLinearMap,
    (η.contMDiff.contMDiffOn).smul_section_of_tsupport (Q.isOpen_baseSet _) hη
      (coframe_contMDiffOn Q _ r)⟩

private theorem cotangent_basis {x : M} (p : MetricTangentCoframe g x)
    (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    α v = ∑ r : Fin 4, α ((p.toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1)) * (p.toContinuousLinearEquiv g v) r := by
  have hv : (p.toContinuousLinearEquiv g) v = ∑ r : Fin 4,
      ((p.toContinuousLinearEquiv g) v) r • EuclideanSpace.single r 1 := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr ((p.toContinuousLinearEquiv g) v)).symm
  have hh := congrArg (fun z => α ((p.toContinuousLinearEquiv g).symm z)) hv
  simpa only [ContinuousLinearEquiv.symm_apply_apply,map_sum,map_smul,smul_eq_mul,mul_comm]
    using hh

/-- Exact whole-function decomposition of the cutoff original covector.
Every cutoff derivative is retained when this equality is differentiated. -/
theorem cutoff_decomposition (b : M) (ρ η : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (ρ • α) x = ∑ r : Fin 4,
      scalarComponent Q b ρ α r x • extendedCoframe Q b η hη r x := by
  ext v
  by_cases hx : ρ x = 0
  · have hc (r : Fin 4) : scalarComponent Q b ρ α r x = 0 := by
      change realComponent r (ρ x • _) = 0
      rw [hx,zero_smul,map_zero]
    simp only [hc,zero_smul,Finset.sum_const_zero,zero_apply]
    change (ρ x • α x) v = 0
    rw [hx,zero_smul,zero_apply]
  · have hs := subset_tsupport (ρ : M → ℝ) hx
    have hxb : x ∈ Q.baseSet (Q.indexAt b) := hb hs
    simp only [sum_apply,smul_apply]
    change ρ x * α x v = ∑ r : Fin 4,
      scalarComponent Q b ρ α r x * (η x * (EuclideanSpace.proj r)
        (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g) v))
    simp only [scalarComponent_apply Q b ρ α _ hxb,hηone x hs,one_mul]
    rw [cotangent_basis (Q.coframe (Q.indexAt b) x) (α x) v,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change ρ x * (_ * _) = ρ x * _ * _
    exact (mul_assoc _ _ _).symm

/-- A genuine smooth buffer equals one on the entire cutoff support and has
support inside the same actual cotangent trivialization. It precedes α. -/
theorem exists_coframe_buffer [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
    (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ η : C^∞⟮I, M; ℝ⟯,
      tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b) ∧
      ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1 := by
  obtain ⟨η,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    (Q.isOpen_baseSet (Q.indexAt b)).isClosed_compl (isClosed_tsupport (ρ : M → ℝ))
    (Set.disjoint_left.mpr fun x hx hρ => hx (hb hρ)) (n := ⊤)
  refine ⟨η,?_,fun x hx => hone.self_of_nhdsSet x hx⟩
  intro x hx
  by_contra hn
  have he : (η : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hn)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

/-- The same whole-function identity in actual tangent coordinates, before
any differentiation. It holds on the total coordinate functions, not only AE. -/
theorem coordinate_cutoff_decomposition (c b : M) (ρ η : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    coordinateOneForm c (ρ • α) = fun y => ∑ r : Fin 4,
      scalarComponent Q b ρ α r ((extChartAt I c).symm y) •
        coordinateOneForm c (extendedCoframe Q b η hη r) y := by
  funext y
  ext v
  simp only [coordinateOneForm,continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,DifferentialForm.ofCotangent_apply,
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply]
  have he := congrArg (fun L : TangentSpace I ((extChartAt I c).symm y) →L[ℝ] ℝ =>
    L ((trivializationAt E (TangentSpace I) c).symmL ℝ ((extChartAt I c).symm y) (v 0)))
    (cutoff_decomposition Q b ρ η hb hη hηone α ((extChartAt I c).symm y))
  simpa only [sum_apply,smul_apply,Function.comp_apply] using he

local notation "A1" => E [⋀^Fin 1]→L[ℝ] ℝ
local notation "A2" => E [⋀^Fin 2]→L[ℝ] ℝ

private theorem extDeriv_scalar_product (f : E → ℝ) (θ : E → A1) (y : E)
    (hf : DifferentiableAt ℝ f y) (hθ : DifferentiableAt ℝ θ y) :
    extDeriv (fun z => f z • θ z) y = f y • extDeriv θ y +
      ∑ i : Fin 4, fderiv ℝ f y (EuclideanSpace.single i 1) • exteriorCoefficient i (θ y) := by
  rw [extDeriv_eq_sum]
  simp only [fderiv_fun_smul hf hθ,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,map_add,map_smul,Finset.sum_add_distrib]
  rw [← Finset.smul_sum,← extDeriv_eq_sum]

private theorem extDeriv_sum {T : Type*} [Fintype T]
    (f : T → E → A1) (y : E) (hf : ∀ t, DifferentiableAt ℝ (f t) y) :
    extDeriv (fun z => ∑ t, f t z) y = ∑ t, extDeriv (f t) y := by
  unfold extDeriv
  rw [fderiv_fun_sum (fun t _ => hf t)]
  exact map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) _ _

private theorem scalarCoordinate_differentiable [I.Boundaryless]
    (c b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) (y : E)
    (hy : y ∈ (extChartAt I c).target) :
    DifferentiableAt ℝ (fun z => scalarComponent Q b ρ α r ((extChartAt I c).symm z)) y := by
  have h := (scalarComponent_contMDiff Q b ρ.contMDiff hb α r).contMDiffAt.comp y
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := c)).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy))
  exact h.contDiffAt.differentiableAt (by simp)

private theorem oneFormCoordinate_differentiable [I.Boundaryless]
    (c : M) (α : SmoothRealOneForm (I := I) (M := M)) (y : E)
    (hy : y ∈ (extChartAt I c).target) :
    DifferentiableAt ℝ (coordinateOneForm c α) y :=
  ((DifferentialForm.localRep_contDiffOn
    (DifferentialForm.ofCotangent (fun z => α z) α.contMDiff) c).contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy)).differentiableAt (by simp)

/-- Genuine local first-order formula for the cutoff covector. Its four
fixed coframe fields and their derivatives precede α. The input scalar
components contain the cutoff, so its derivative terms are retained. -/
theorem realExterior_cutoff_firstOrder [BoundarylessManifold I M] [I.Boundaryless]
    (c b : M) (ρ η : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∈ (extChartAt I c).source) :
    (trivializationAt A2
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) c ⟨x, realExterior (ρ • α) x⟩).2 =
      ∑ r : Fin 4,
        (scalarComponent Q b ρ α r x •
          extDeriv (coordinateOneForm c (extendedCoframe Q b η hη r)) ((extChartAt I c) x) +
        ∑ i : Fin 4,
          fderiv ℝ (fun z => scalarComponent Q b ρ α r ((extChartAt I c).symm z))
            ((extChartAt I c) x) (EuclideanSpace.single i 1) •
          exteriorCoefficient i (coordinateOneForm c (extendedCoframe Q b η hη r)
            ((extChartAt I c) x))) := by
  let y := (extChartAt I c) x
  have hy : y ∈ (extChartAt I c).target := (extChartAt I c).map_source hx
  have hf r := scalarCoordinate_differentiable Q c b ρ hb α r y hy
  have hθ r := oneFormCoordinate_differentiable c (extendedCoframe Q b η hη r) y hy
  rw [realExterior_chart (ρ • α) c x hx]
  change extDeriv (coordinateOneForm c (ρ • α)) y = _
  rw [coordinate_cutoff_decomposition Q c b ρ η hb hη hηone α]
  have hp (r : Fin 4) : DifferentiableAt ℝ (fun z =>
      scalarComponent Q b ρ α r ((extChartAt I c).symm z) •
        coordinateOneForm c (extendedCoframe Q b η hη r) z) y :=
    (hf r).smul (hθ r)
  rw [extDeriv_sum _ y hp]
  apply Finset.sum_congr rfl
  intro r _
  exact (extDeriv_scalar_product _ _ y (hf r) (hθ r)).trans (by
    rw [show (extChartAt I c).symm y = x from (extChartAt I c).left_inv hx])
theorem scalarComponent_pushed (c b : M) (ρ : M → ℝ)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) :
    pushed I c (scalarComponent Q b ρ α r) =
      fun y => realComponent r (chartCoordinatesLinear I c b ρ (Q.fromRealForm α) y) := by
  funext y
  by_cases hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c
  · rw [pushed_apply_of_mem I c _ hy]
    change realComponent r (cutoffCoordinates I b ρ (Q.fromRealForm α) _) =
      realComponent r (pushed I c (cutoffCoordinates I b ρ (Q.fromRealForm α)) y)
    rw [pushed_apply_of_mem I c _ hy]
  · rw [pushed_apply_of_notMem I c _ hy]
    change 0 = realComponent r (pushed I c (cutoffCoordinates I b ρ (Q.fromRealForm α)) y)
    rw [pushed_apply_of_notMem I c _ hy,map_zero]

private theorem realComponent_norm_le_one (r : Fin 4) : ‖realComponent r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  change ‖(z r).re‖ ≤ 1 * ‖z‖
  rw [one_mul]
  exact (Complex.abs_re_le_norm (z r)).trans (PiLp.norm_apply_le z r)

section OriginalH4
open MetricCotangentFiniteWordBounds FiniteWordEmbeddings
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a d : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hd : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (d j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact scalar inputs in the geometric first-order formula satisfy a
single fourth-word bound from the ORIGINAL cotangent H4 graph norm. The
constant is chosen before α and before the component index. -/
theorem exists_scalarComponent_H4_word_bound (c b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4),
      WordL2Bound 4 (pushed I c (scalarComponent Q b ρ α r))
        (K * originalSmoothH4Size Q σ a d ha hd (Q.fromRealForm α)) := by
  obtain ⟨K,hK,hbound⟩ := exists_actual_word_bound Q σ a d ha hd c b ρ.contMDiff hc hb
  refine ⟨K,hK,?_⟩
  intro α r
  rw [scalarComponent_pushed]
  have h := FiniteMixedProducts.wordL2Bound_clm (realComponent r)
    (chartCoordinates_contDiff I c b ρ.contMDiff hc hb (Q.fromRealForm α))
    (chartCoordinates_hasCompactSupport I c b hc (Q.fromRealForm α))
    (hbound (Q.fromRealForm α))
  intro k hk w
  exact (h k hk w).trans (by
    have hN : 0 ≤ K * originalSmoothH4Size Q σ a d ha hd (Q.fromRealForm α) :=
      mul_nonneg hK (norm_nonneg _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (realComponent_norm_le_one r) hN)
end OriginalH4
end IndexTheory.Index.MetricExteriorLocalFormula4
