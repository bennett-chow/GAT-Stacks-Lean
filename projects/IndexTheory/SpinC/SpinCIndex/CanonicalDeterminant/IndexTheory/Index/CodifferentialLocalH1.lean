import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.SmoothRealCodifferential4
import IndexTheory.Index.SpinorConnectionH1Equivalence4
import IndexTheory.Index.MetricCotangentH1Real

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CodifferentialLocalH1
open Bundle Filter Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open MetricComplexCotangent SmoothRealCovectorSharp4 SmoothRealCodifferential4
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DiracChartEstimate4
open HermitianSectionChartL2 HermitianSectionH1
open scoped Manifold ContDiff Topology

private def realComponent (r : Fin 4) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)

private theorem norm_realComponent_le (r : Fin 4) (z : C4) :
    ‖realComponent r z‖ ≤ ‖z‖ :=
  (Complex.abs_re_le_norm (z r)).trans (PiLp.norm_apply_le z r)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

private def component (b : M) (ρ : M → ℝ)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) : M → ℝ :=
  fun x => realComponent r (cutoffCoordinates I b ρ (Q.fromRealForm α) x)

private theorem component_contMDiff (b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hb : tsupport ρ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) :
    ContMDiff I 𝓘(ℝ) ∞ (component Q b ρ α r) :=
  (realComponent r).contDiff.contMDiff.comp (contMDiff_cutoffCoordinates I b hρ hb (Q.fromRealForm α))

private theorem component_apply (b : M) (ρ : M → ℝ)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) {x : M}
    (hx : x ∈ Q.baseSet (Q.indexAt b)) :
    component Q b ρ α r x = ρ x * α x
      (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)) := by
  have hx' : x ∈ (trivializationAt C4 Q.complexCore.Fiber b).baseSet := hx
  unfold component cutoffCoordinates
  rw [(trivializationAt C4 Q.complexCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hx']
  change ((ρ x • (Q.complexCore.localTriv (Q.indexAt b) ⟨x,Q.fromRealForm α x⟩).2).ofLp r).re = _
  simp only [PiLp.smul_apply, Complex.real_smul, Q.localTriv_fromRealForm, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private def extendedFrame (b : M) (η : C^∞⟮I, M; ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b)) (r : Fin 4) :
    ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _) :=
  ⟨fun x => η x • ((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1),
    (η.contMDiff.contMDiffOn).smul_section_of_tsupport (Q.isOpen_baseSet _) hη
      (Q.contMDiffOn_inverse _ _)⟩

private theorem exists_outer [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
    (b : M) {ρ : M → ℝ}
    (hb : tsupport ρ ⊆ Q.baseSet (Q.indexAt b)) :
    ∃ η : C^∞⟮I, M; ℝ⟯,
      tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b) ∧
      ∀ x ∈ tsupport ρ, η x = 1 := by
  obtain ⟨η,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    (Q.isOpen_baseSet (Q.indexAt b)).isClosed_compl (isClosed_tsupport ρ)
    (Set.disjoint_left.mpr fun x hx hρ => hx (hb hρ)) (n := ⊤)
  refine ⟨η,?_,fun x hx => hone.self_of_nhdsSet x hx⟩
  intro x hx
  by_contra hn
  have he : (η : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hn)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

private theorem sharp_cutoff_decomposition (b : M) (ρ η : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    sharpSection Q (ρ • α) = ∑ r : Fin 4,
      smoothSmul (component Q b ρ α r) (component_contMDiff Q b ρ.contMDiff hb α r)
        (extendedFrame Q b η hη r) := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.finset_sum_apply]
  change metricCovectorSharp g x ((ρ • α) x) = ∑ r : Fin 4,
    component Q b ρ α r x • (η x • _)
  by_cases hx : ρ x = 0
  · have hcomp (r : Fin 4) : component Q b ρ α r x = 0 := by
      change realComponent r (ρ x • _) = 0
      rw [hx, zero_smul, map_zero]
    simp only [hcomp,zero_smul,Finset.sum_const_zero]
    apply metricFlatLinear_injective g x
    ext X
    change g.inner x (metricCovectorSharp g x ((ρ • α) x)) X = g.inner x 0 X
    rw [metricCovectorSharp_inner, map_zero, zero_apply]
    change (ρ x • α x) X = 0
    rw [hx,zero_smul,zero_apply]
  · have hρ := subset_tsupport (ρ : M → ℝ) hx
    have hxb : x ∈ Q.baseSet (Q.indexAt b) := hb hρ
    rw [metricCovectorSharp_eq_sum x ((ρ • α) x) (Q.coframe (Q.indexAt b) x)]
    apply Finset.sum_congr rfl
    intro r _
    rw [component_apply Q b ρ α r hxb, hηone x hρ, one_smul]
    rfl

private theorem divergence_sum [I.Boundaryless] {κ : Type*} (s : Finset κ)
    (Y : κ → ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _)) (x : M) :
    divergenceG g (∑ r ∈ s, Y r) x = ∑ r ∈ s, divergenceG g (Y r) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, divergence_g_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divergence_g_add, ih]

/-- Genuine first-order formula for a defining cutoff, using compactly
extended actual coframe vector fields. No coordinate PDE is assumed. -/
theorem exists_cutoff_divergence_formula [I.Boundaryless] [T2Space M]
    [CompactSpace M] [SigmaCompactSpace M]
    (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ Y : Fin 4 → ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _),
      ∀ (α : SmoothRealOneForm (I := I) (M := M)) (x : M),
        delta0 Q (ρ • α) x = -∑ r : Fin 4,
          ((realComponent r (cutoffCoordinates I b ρ (Q.fromRealForm α) x)) *
            divergenceG g (Y r) x +
            tangentSectionAction (Y r)
              (fun z => realComponent r (cutoffCoordinates I b ρ (Q.fromRealForm α) z)) x) := by
  obtain ⟨η,hη,hηone⟩ := exists_outer Q b hb
  refine ⟨fun r => extendedFrame Q b η hη r,?_⟩
  intro α x
  rw [delta0_eq_neg_divergence, sharp_cutoff_decomposition Q b ρ η hb hη hηone α,
    divergence_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact divergence_g_smoothSmul g (component Q b ρ α r)
    (component_contMDiff Q b ρ.contMDiff hb α r) (extendedFrame Q b η hη r) x


private def coefficientBound (a : M)
    (Y : Fin 4 → ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _)) (x : M) : ℝ :=
  ∑ r : Fin 4, (‖divergenceG g (Y r) x‖ +
    ‖toEuclidean (chartESectionRepr (I := I) a (Y r) x)‖)

private theorem exists_coefficientBound [I.Boundaryless] [T2Space M]
    (a : M) (Y : Fin 4 → ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _))
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, coefficientBound (g := g) a Y x ≤ C := by
  have hc : ContinuousOn (coefficientBound (g := g) a Y) K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro r _
    apply ContinuousAt.add
    · exact (divergence_g_contMDiff g (Y r)).continuous.continuousAt.norm
    · apply ContinuousAt.norm
      have hbase : x ∈ (trivializationAt R4 (TangentSpace I) a).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
      have hy := (contMDiffAt_section_iff_chartE I a _ hbase).mp (Y r).contMDiff.contMDiffAt
      exact toEuclidean.continuous.continuousAt.comp hy.continuousAt
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc
  exact ⟨max C 0,le_max_right _ _,fun x hx =>
    (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

private theorem action_eq [I.Boundaryless]
    (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4)
    (Y : ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _))
    {x : M} (hx : x ∈ (chartAt H a).source) :
    tangentSectionAction Y (component Q b ρ α r) x =
      realComponent r (fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α))
        (toEuclidean (extChartAt I a x)) (toEuclidean (chartESectionRepr (I := I) a Y x))) := by
  have hc := (contMDiff_cutoffCoordinates I b ρ.contMDiff hb (Q.fromRealForm α)).mdifferentiableAt
    (by simp) (x := x)
  calc
    _ = mvfderiv I (component Q b ρ α r) x (Y x) :=
      (mvfderiv_real_eq_mfderiv I _ x (Y x)).symm
    _ = realComponent r (mvfderiv I (cutoffCoordinates I b ρ (Q.fromRealForm α)) x (Y x)) :=
      DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply (realComponent r) hc (Y x)
    _ = _ := congrArg (realComponent r) (mvfderiv_eq_fderiv_pushed a hx hc Y)

private theorem formula_bound [I.Boundaryless]
    (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (Y : Fin 4 → ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _))
    (α : SmoothRealOneForm (I := I) (M := M)) {x : M}
    (hx : x ∈ (chartAt H a).source)
    (hformula : delta0 Q (ρ • α) x = -∑ r : Fin 4,
      (component Q b ρ α r x * divergenceG g (Y r) x +
        tangentSectionAction (Y r) (component Q b ρ α r) x)) :
    ‖delta0 Q (ρ • α) x‖ ≤ coefficientBound (g := g) a Y x *
      (‖cutoffCoordinates I b ρ (Q.fromRealForm α) x‖ +
      ∑ k : Fin (Module.finrank ℝ R4),
        ‖fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α))
          (toEuclidean (extChartAt I a x)) (EuclideanSpace.single k 1)‖) := by
  let L := fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α))
    (toEuclidean (extChartAt I a x))
  let w := cutoffCoordinates I b ρ (Q.fromRealForm α) x
  let v (r : Fin 4) := toEuclidean (chartESectionRepr (I := I) a (Y r) x)
  have hsum : 0 ≤ ∑ k : Fin (Module.finrank ℝ R4), ‖L (EuclideanSpace.single k 1)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  rw [hformula,norm_neg]
  calc
    _ ≤ ∑ r : Fin 4,
        ‖component Q b ρ α r x * divergenceG g (Y r) x +
          tangentSectionAction (Y r) (component Q b ρ α r) x‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin 4, (‖divergenceG g (Y r) x‖ + ‖v r‖) *
        (‖w‖ + ∑ k : Fin (Module.finrank ℝ R4), ‖L (EuclideanSpace.single k 1)‖) := by
      apply Finset.sum_le_sum
      intro r _
      rw [action_eq Q a b ρ hb α r (Y r) hx]
      have hv := (norm_realComponent_le r (L (v r))).trans
        (norm_apply_le_norm_mul_sum_coordinate L (v r))
      have hw : ‖component Q b ρ α r x‖ ≤ ‖w‖ := norm_realComponent_le r w
      have ht := (norm_add_le (component Q b ρ α r x * divergenceG g (Y r) x)
        (realComponent r (L (v r)))).trans (add_le_add
          ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) hv)
      nlinarith only [ht, mul_nonneg (norm_nonneg (divergenceG g (Y r) x)) hsum,
        mul_nonneg (norm_nonneg (v r)) (norm_nonneg w)]
    _ = _ := by rw [← Finset.sum_mul]; rfl

private theorem delta0_cutoff_tsupport [I.Boundaryless]
    (ρ : C^∞⟮I, M; ℝ⟯) (α : SmoothRealOneForm (I := I) (M := M)) :
    tsupport (delta0 Q (ρ • α)) ⊆ tsupport (ρ : M → ℝ) := by
  apply (tsupport_neg _).le.trans
  apply (tsupport_divergence_g_subset g (sharpSection Q (ρ • α))).trans
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hr := image_eq_zero_of_notMem_tsupport hn
  apply hx
  apply metricFlatLinear_injective g x
  ext X
  change g.inner x (metricCovectorSharp g x ((ρ • α) x)) X = g.inner x 0 X
  rw [metricCovectorSharp_inner, map_zero, zero_apply]
  change (ρ x • α x) X = 0
  rw [hr,zero_smul,zero_apply]


variable [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual scalar L2 estimate for a defining cutoff. The constant is chosen
before the original smooth covector and uses only its defining first jets. -/
theorem exists_cutoff_L2_bound (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖smoothDeltaL2 Q (ρ • α)‖ ≤ C *
      (‖smoothChartL2 I g a b ρ.contMDiff ha hb (Q.fromRealForm α)‖ +
        ∑ k : Fin (Module.finrank ℝ R4),
          ‖derivativeL2Linear I a b ρ.contMDiff ha hb (EuclideanSpace.single k 1)
            (Q.fromRealForm α)‖) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨Y,hY⟩ := exists_cutoff_divergence_formula Q b ρ hb
  obtain ⟨B,hB,hbound⟩ := exists_coefficientBound (g := g) a Y hK ha
  obtain ⟨D,hD,hreverse⟩ := ConnectionH1ReverseComparison4.exists_eLpNorm_le_pushed_of_continuous
    I g a hK ha
  refine ⟨D * B,mul_nonneg hD.le hB,?_⟩
  intro α
  let u := delta0 Q (ρ • α)
  let v := cutoffCoordinates I b ρ (Q.fromRealForm α)
  let w (k : Fin (Module.finrank ℝ R4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α)) y (EuclideanSpace.single k 1)
  have hu : Continuous u := (delta0_contMDiff Q (ρ • α)).continuous
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) := delta0_cutoff_tsupport Q ρ α
  have hpm : AEStronglyMeasurable (pushed I a u) volume :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_measurable (I := I) a
      hu.measurable).aestronglyMeasurable
  have hpoint : ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    exact (formula_bound Q a b ρ hb Y α (ha hx) (hY α x)).trans
      (mul_le_mul_of_nonneg_right (hbound x hx)
        (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb (Q.fromRealForm α)
  have hw (k : Fin (Module.finrank ℝ R4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb (Q.fromRealForm α)
      (EuclideanSpace.single k 1)
  have hlocal := eLpNorm_le_of_norm_le_add_sum hB hpm hv hw hpoint
  have hglobal := (hreverse u hu huK).trans (mul_le_mul' le_rfl hlocal)
  have hsum : (∑ k, eLpNorm (w k) 2 volume) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun k _ => (hw k).ne)
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.mpr ⟨hv.ne,hsum⟩))) hglobal
  simpa only [smoothDeltaL2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal hB, ENNReal.toReal_add hv.ne hsum,
    ENNReal.toReal_sum (fun k _ => (hw k).ne), smoothChartL2, derivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, mul_assoc, HermitianSectionL2.toSection, u,v,w] using ht

/-- Uniform estimate on the literal original real-H1 norm. It is derived
from the defining value/first-jet graph, without any H4 estimate or norm replacement. -/
theorem exists_original_H1_bound {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖smoothDeltaL2 Q α‖ ≤ C * ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := by
  classical
  choose B hB hbound using fun j => exists_cutoff_L2_bound Q (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ R4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N,Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN),?_⟩
  intro α
  let s := Q.fromRealForm α
  have hnorm : ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ =
      ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := rfl
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ R4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) s‖ ≤
        N * ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := by
    have hv := HermitianSectionRellich.graph_coordinate_norm_le (F := C4)
      (V := Q.complexCore.Fiber) I g ρ a b ha hb s (j, none)
    have hd (k : Fin (Module.finrank ℝ R4)) :=
      HermitianSectionRellich.graph_coordinate_norm_le (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a b ha hb s (j, some k)
    calc
      _ ≤ ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ +
          ∑ _k : Fin (Module.finrank ℝ R4),
            ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ :=
        add_le_add hv (Finset.sum_le_sum (fun k _ => hd k))
      _ = _ := by
        rw [hnorm]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,N]
        ring
  have hsum : (∑ j, ρ j • α) = α := sum_partition_smul ρ α
  calc
    _ = ‖∑ j, smoothDeltaL2 Q (ρ j • α)‖ := by rw [← map_sum, hsum]
    _ ≤ ∑ j, ‖smoothDeltaL2 Q (ρ j • α)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (B j * N) * ‖MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb α‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j α).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

end IndexTheory.Index.CodifferentialLocalH1
