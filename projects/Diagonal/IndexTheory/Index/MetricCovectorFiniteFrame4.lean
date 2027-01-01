import IndexTheory.Index.MetricRealCovectorTest4
import IndexTheory.Index.CodifferentialLocalH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricCovectorFiniteFrame4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4 HermitianSectionChartL2
open scoped Manifold ContDiff Topology BigOperators
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- A cutoff of one actual metric covector-frame element, on the original Hom fiber. -/
def cutoffFrameValue (b : M) (η : C^∞⟮I,M;ℝ⟯) (r : Fin 4) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  η x • (EuclideanSpace.proj r).comp
    ((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).toContinuousLinearMap

/-- The cutoff frame is smooth because its support lies in the genuine metric
coframe patch. No global smooth frame is assumed. -/
theorem cutoffFrameValue_contMDiff (b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b)) (r : Fin 4) :
    ContMDiff I (I.prod 𝓘(ℝ,R4 →L[ℝ] ℝ)) ∞ (fun x =>
      (⟨x,cutoffFrameValue Q b η r x⟩ : TotalSpace (R4 →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))) := by
  intro x
  by_cases hx : x ∈ tsupport (η : M → ℝ)
  · apply BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g
      (Q.coframe (Q.indexAt b)) (cutoffFrameValue Q b η r)
    · intro j
      exact (Q.contMDiffOn_inverse (Q.indexAt b) (EuclideanSpace.single j 1)).contMDiffAt
        ((Q.isOpen_baseSet (Q.indexAt b)).mem_nhds (hη hx))
    · intro j
      have he : (fun y => cutoffFrameValue Q b η r y
          (((Q.coframe (Q.indexAt b) y).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single j 1))) =
          fun y => η y * (EuclideanSpace.single j (1:ℝ)) r := by
        funext y
        change η y * (((Q.coframe (Q.indexAt b) y).toContinuousLinearEquiv g)
          (((Q.coframe (Q.indexAt b) y).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single j 1))) r = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [he]
      exact η.contMDiff.contMDiffAt.mul contMDiffAt_const
  · apply (0 : SmoothRealOneForm (I := I) (M := M)).contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    congr 1
    change cutoffFrameValue Q b η r y = 0
    simp only [cutoffFrameValue,hy,Pi.zero_apply,zero_smul]

/-- Constructed smooth original real covector-frame section. -/
def cutoffFrameForm (b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b)) (r : Fin 4) :
    SmoothRealOneForm (I := I) (M := M) :=
  ⟨cutoffFrameValue Q b η r,cutoffFrameValue_contMDiff Q b η hη r⟩

private def realComponent (r : Fin 4) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)

/-- Genuine smooth scalar coefficients of a defining cutoff in the original
metric cotangent trivialization. -/
def cutoffCoefficient (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) : C^∞⟮I,M;ℝ⟯ :=
  ⟨fun x => realComponent r (cutoffCoordinates I b ρ (Q.fromRealForm α) x),
    (realComponent r).contDiff.contMDiff.comp
      (contMDiff_cutoffCoordinates I b ρ.contMDiff hb (Q.fromRealForm α))⟩

theorem cutoffCoefficient_apply (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) {x : M}
    (hx : x ∈ Q.baseSet (Q.indexAt b)) :
    cutoffCoefficient Q b ρ hb α r x = ρ x * α x
      (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) := by
  have hx' : x ∈ (trivializationAt C4 Q.complexCore.Fiber b).baseSet := hx
  change realComponent r (cutoffCoordinates I b ρ (Q.fromRealForm α) x) = _
  unfold cutoffCoordinates
  rw [(trivializationAt C4 Q.complexCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hx']
  change ((ρ x • (Q.complexCore.localTriv (Q.indexAt b) ⟨x,Q.fromRealForm α x⟩).2).ofLp r).re = _
  simp only [PiLp.smul_apply,Complex.real_smul,Q.localTriv_fromRealForm,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- Exact reconstruction of the defining cutoff covector by four constructed
smooth scalar coefficients and four cutoff metric frame sections. -/
theorem cutoff_reconstruction (b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ρ • α = ∑ r : Fin 4, cutoffCoefficient Q b ρ hb α r • cutoffFrameForm Q b η hη r := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.finset_sum_apply]
  ext X
  simp only [sum_apply]
  by_cases hx : ρ x=0
  · have hc (r : Fin 4) : cutoffCoefficient Q b ρ hb α r x=0 := by
      change realComponent r (ρ x • _) = 0
      rw [hx,zero_smul,map_zero]
    change ρ x * α x X = ∑ r : Fin 4,
      cutoffCoefficient Q b ρ hb α r x * cutoffFrameForm Q b η hη r x X
    simp only [hx,hc,zero_mul,Finset.sum_const_zero]
  · have hρ := subset_tsupport (ρ : M → ℝ) hx
    have hxb : x ∈ Q.baseSet (Q.indexAt b) := hb hρ
    change ρ x * α x X = ∑ r : Fin 4,
      cutoffCoefficient Q b ρ hb α r x * (η x *
        (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g) X) r)
    simp only [cutoffCoefficient_apply Q b ρ hb α _ hxb,hηone x hρ,one_mul]
    let e := (Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g
    have hv := congrArg e.symm ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (e X))
    rw [ContinuousLinearEquiv.symm_apply_apply] at hv
    have hf := congrArg (α x) hv
    simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,smul_eq_mul] at hf
    have hm := congrArg (fun t : ℝ => ρ x*t) hf
    rw [Finset.mul_sum] at hm
    exact hm.symm.trans (by apply Finset.sum_congr rfl; intro r _; dsimp [e]; ring)

/-- The outer frame cutoff is constructed from the actual support containment. -/
theorem exists_outer_cutoff [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
    (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ Q.baseSet (Q.indexAt b)) :
    ∃ η : C^∞⟮I,M;ℝ⟯, tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b) ∧
      ∀ x ∈ tsupport (ρ : M → ℝ), η x=1 := by
  obtain ⟨η,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    (Q.isOpen_baseSet (Q.indexAt b)).isClosed_compl (isClosed_tsupport (ρ : M → ℝ))
    (Set.disjoint_left.mpr fun x hx hρ => hx (hb hρ)) (n := ⊤)
  refine ⟨η,?_,fun x hx => hone.self_of_nhdsSet x hx⟩
  intro x hx
  by_contra hn
  have he : (η : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hn)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

end IndexTheory.Index.MetricCovectorFiniteFrame4
#lint- only unusedArguments simpNF synTaut
