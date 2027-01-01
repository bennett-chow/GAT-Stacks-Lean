import IndexTheory.Index.StrongCoulombCurrent4
import IndexTheory.Index.HermitianNonzeroH4Chart
import IndexTheory.Index.SpinorReal4GlobalZero4
import IndexTheory.Index.TangentBallPropagation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.StrongCoulombGlobal4
private theorem kill_recovered_current {X Y L V : Type*} [Zero X] [Zero L] [Zero V] [Zero Y]
    {D : X → Y} {N : V → Prop} {ell : L → Y → ℝ} {R : Y → V → ℝ}
    {T : X → V → Prop} {K : X → L → Prop}
    (hrec : ∀ x, D x = 0 → ∀ l, (∀ y, ell l (D y) = 0) → K x l →
      ∃ v, N v ∧ (∀ y, ell l y = R y v) ∧ T x v)
    (hz : ∀ x, x ≠ 0 → ∀ v, N v → T x v → v = 0)
    (hR0 : ∀ y, R y 0 = 0)
    (hsep : ∀ l, (∀ y, ell l y = 0) → l = 0) :
    ∀ x, x ≠ 0 → D x = 0 → ∀ l, (∀ y, ell l (D y) = 0) → K x l → l = 0 := by
  intro x hx hDx l hD hK
  obtain ⟨v,hv,hr,ht⟩ := hrec x hDx l hD hK
  have hv0 := hz x hx v hv ht
  apply hsep l
  intro y
  exact (hr y).trans ((congrArg (R y) hv0).trans (hR0 y))

private theorem inner_re_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : F) {z : F} (hz : z = 0) : (inner ℂ x z).re = 0 :=
  (congrArg (fun t => (inner ℂ x t).re) hz).trans
    (congrArg Complex.re (inner_zero_right x))

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd





open HermitianChartZeroConverse
open DifferentialGeometry.Analysis.Sobolev.Chart
open Spin4.RealCurrentSeparation4 Spin4.RealCurrentVanishing4
open Spin4.Real4ConditionalGlobalZero4
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
private local instance : MeasurableSpace R4 := borel R4
private local instance : BorelSpace R4 := ⟨rfl⟩
variable [ConnectedSpace M]

private theorem ae_comp_toEuclidean_symm {P : R4 → Prop}
    (h : ∀ᵐ z ∂modelHaar (E := R4), P z) :
    ∀ᵐ y ∂(volume : Measure EuStd), P (toEuclidean.symm y) := by
  rw [← map_toEuclidean_modelHaar_eq_volume (E := R4)]
  apply (toEuclidean (E := R4)).toHomeomorph.measurableEmbedding.ae_map_iff.mpr
  change ∀ᵐ x ∂modelHaar (E := R4), P (toEuclidean.symm (toEuclidean x))
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

/-- The actual opposite original-H1 kernel is zero from all normalized smooth
pairings with a nonzero original-H4 input. The ONLY analytic premise is the
existing ordinary real-four local UCP statement. No nonzero chart is supplied. -/
private theorem opposite_zero_from_chart
    (β : realH4Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g)
    (hchart : ∃ j : K, ∃ Ω : Set EuStd, ∃ w : EuStd → positiveSpinors,
      IsOpen Ω ∧ Ω.Nonempty ∧ Ω ⊆ chartTargetEuclid (I := I) (c j) ∧
      HermitianChartZeroConverse.inverseChartImage I (c j) Ω ⊆ C.baseSet (C.indexAt (d j)) ∧
      ContinuousOn w Ω ∧ (∀ y ∈ Ω, w y ≠ 0) ∧
      (∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
        w y = HermitianSectionLocalL2.localL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I (riemannianVolumeMeasure I M g) (d j) u
          ((extChartAt I (c j)).symm (toEuclidean.symm y))))
    (v : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hv : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd
      (realToH3 Q ρ a b ha hb β) v = 0)
    (hUCP : Real4ScalarPrincipalLocalUCP)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      (inner ℂ (positiveVariationL2 g q hm hq γ
        u)
        (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re = 0) :
    v = 0 := by
  obtain ⟨j,Ω,w,hΩ,hne,ht,hchartbase,_,hw,hAE⟩ := hchart
  obtain ⟨y,hy⟩ := hne
  let inv : EuStd → M := fun z => (extChartAt I (c j)).symm (toEuclidean.symm z)
  let p₀ : M := inv y
  let T : Set EuStd := Ω ∩ inv ⁻¹' Q.baseSet (Q.indexAt p₀)
  have hT : IsOpen T := ((continuousOn_symm_toEuclideanSymm (I := I) (c j)).mono ht).isOpen_inter_preimage
    hΩ (Q.isOpen_baseSet (Q.indexAt p₀))
  have hTne : T.Nonempty := ⟨y,hy,Q.mem_baseSet_at p₀⟩
  have hTt : T ⊆ chartTargetEuclid (I := I) (c j) := inter_subset_left.trans ht
  have hTb : inverseChartImage I (c j) T ⊆ C.baseSet (C.indexAt (d j)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hchartbase ⟨z,hz.1,rfl⟩
  have hsep := Spin4.RealCurrentSeparation4.positive_opposite_zero_on_nonzero_input
    g q hm hq Q (c j) (d j) p₀
    u
    (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)
    (fun γ _ => hann γ)
  have hzero : (HermitianSectionLocalL2.localL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I (riemannianVolumeMeasure I M g) (d j)
      (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v) : M → negativeSpinors)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict (inverseChartImage I (c j) T)] 0 := by
    apply ae_inverseChartImage_of_ae_chart I g (c j) hT hTt
    filter_upwards [ae_comp_toEuclidean_symm hsep,hAE] with z hz hza
    intro hzT
    have hzn : HermitianSectionLocalL2.localL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (riemannianVolumeMeasure I M g) (d j)
      u
      ((extChartAt I (c j)).symm (toEuclidean.symm z)) ≠ 0 :=
        fun hzero => hw z hzT.1 ((hza hzT.1).trans hzero)
    apply hz ?_ hzn
    refine ⟨?_,hzT.2,hTb ⟨z,hzT,rfl⟩⟩
    simpa only [chartTargetEuclid_eq_preimage_symm,mem_preimage] using hTt hzT
  exact Spin4.Real4ConditionalGlobalZero4.negative_kernel_eq_zero_of_real4_UCP
    g q hm hq η c d hc hd Q ρ a b ha hb β v hv hUCP (d j)
    (inverseChartImage_isOpen I (c j) hT hTt) (hTne.image _) hTb hzero

/-- The actual nonzero original H4 input supplies its own nonempty open chart;
only the ordinary analytic UCP premise remains for the opposite H1 kernel. -/
abbrev opposite_kernel_zero_of_smooth_pairings
    (β : realH4Subspace Q ρ a b ha hb)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hu : u ≠ 0) :=
  opposite_zero_from_chart Q ρ a b ha hb q hm hq η c d hc hd β
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)
    (HermitianNonzeroH4Chart.exists_nonzero_continuous_chart
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (by simp) u hu)

/-- Every actual strong original-H3 real functional annihilating the SAME named
Dirac range and actual Coulomb K4 directions at a nonzero original H4 kernel
spinor is zero, conditional only on the ordinary real-four local UCP premise. -/
abbrev positive_strong_annihilator_eq_zero
    (β : realH4Subspace Q ρ a b ha hb) (hUCP : Real4ScalarPrincipalLocalUCP) :=
  kill_recovered_current
    (StrongCoulombCurrent4.exists_opposite_kernel_and_all_smooth_pairings
      Q ρ a b ha hb q hm hq η c d hc hd β)
    (fun u hu v hv ht => opposite_kernel_zero_of_smooth_pairings
      Q ρ a b ha hb q hm hq η c d hc hd β u hu v hv hUCP ht)
    (fun y => inner_re_zero
      (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd y)
      (map_zero (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)))
    (fun _l hl => ContinuousLinearMap.ext hl)

/-- The narrower tangent-ball continuation premise suffices via the already
proved ordinary topological propagation adapter. -/
abbrev positive_strong_annihilator_eq_zero_of_tangent_ball
    (β : realH4Subspace Q ρ a b ha hb)
    (hTangent : Spin4.TangentBallKernel4.Real4TangentBallContinuation) :=
  positive_strong_annihilator_eq_zero Q ρ a b ha hb q hm hq η c d hc hd β
    (Spin4.TangentBallKernel4.real4_localUCP_of_tangent_ball hTangent)

end IndexTheory.Index.StrongCoulombGlobal4
