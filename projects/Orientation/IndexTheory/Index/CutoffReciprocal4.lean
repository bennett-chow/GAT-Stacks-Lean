import IndexTheory.Index.SpinorWeakKernelBuffer4
import IndexTheory.Index.CutoffPrincipal4
import IndexTheory.Index.ReciprocalFirstOrder
import IndexTheory.Index.SpinorMixedFrameCutoffVariation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.CutoffReciprocal4
open Bundle Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionChartAE
open WeakLocalization4 VariationCompact4 VariationWeitzenbock4 ZeroOrderH1Four ChartCoefficients4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open CutoffSymbolChart4 CutoffPrincipal4 MixedFrameCutoffVariation4 MixedFrameSmoothness4
open MetricComplexCotangent
open FirstOrderGraphMollification ReciprocalFirstOrder
variable {κ : Type*} (Q : MetricCoframeCover g κ)

/-- Reciprocal removal of the actual cutoff, retaining the SAME original L2
input, SAME continuous correction and genuine unextended Dirac expression.
The i/2 determinant potential is unchanged. -/
theorem positive_uncut_equation (A : SpinCConnectionForms4 C) (a b e : M)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (u : PositiveL2Space C g) (f : EuStd → positiveSpinors) (α : EuStd → MetricComplexCotangent.C4)
    (s : EuStd → negativeSpinors) (hf : ContDiff ℝ 2 f) (hs : Continuous s)
    (hfAE : f =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hχ hχa hχb u : EuStd → positiveSpinors))
    (hsAE : s =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hη hηa hηb (positiveCutoffSymbolL2 g q hm hq hχ u) : EuStd → negativeSpinors))
    (Ω : Set EuStd)
    (heq : EqOn (fun y => WeakChartTranspose4.positiveChartExpression A g q a b
      (f ∘ toEuclidean) (toEuclidean.symm y) - s y +
      (Complex.I / 2 : ℂ) • chiralSymbolPlus
        (chartMixedCovector (C := C) g Q q a b e y (α y)) (f y)) 0 Ω) :
    let w : EuStd → positiveSpinors := fun y => (χ (chartInverse (I := I) a y))⁻¹ • f y
    ContDiffOn ℝ 2 w (nonzeroCutoffDomain (C := C) (χ := χ) a b) ∧
    (∀ᵐ y ∂(volume : Measure EuStd), y ∈ nonzeroCutoffDomain (C := C) (χ := χ) a b →
      w y = HermitianSectionLocalL2.localL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y)) ∧
    EqOn (fun y => WeakChartTranspose4.positiveChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) +
      (Complex.I / 2 : ℂ) • chiralSymbolPlus
        (chartMixedCovector (C := C) g Q q a b e y (α y)) (w y)) 0
      (Ω ∩ nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
  let w : EuStd → positiveSpinors := fun y => (χ (chartInverse (I := I) a y))⁻¹ • f y
  have hc : ContDiffOn ℝ 2 (fun y => χ (chartInverse (I := I) a y))
      (nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
    intro y hy
    exact ((contDiffAt_chartInverse_comp (C := C) a b hχ.contMDiffOn hy.1).of_le
      (by norm_num)).contDiffWithinAt
  have hw : ContDiffOn ℝ 2 w (nonzeroCutoffDomain (C := C) (χ := χ) a b) :=
    (hc.inv (fun _ hy => hy.2)).smul hf.contDiffOn
  refine ⟨hw,?_,?_⟩
  · filter_upwards [hfAE,chartL2_ae (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hχ hχa hχb u] with y hfy hraw
    intro hy
    have ht : y ∈ chartTargetEuclid (I := I) a := by
      rcases hy.1 with ⟨z,hz,rfl⟩
      exact ⟨z,hz.1,rfl⟩
    rw [pushed_apply_of_mem I a _ ht] at hraw
    change _ = χ (chartInverse (I := I) a y) • _ at hraw
    change (χ (chartInverse (I := I) a y))⁻¹ • f y = _
    rw [hfy,hraw,smul_smul,inv_mul_cancel₀ hy.2,one_smul]
    rfl
  · intro y hy
    have hcorrection := positive_same_witness_correction g q hm hq hχ a b hχa hχb
      hη hηa hηb hηone u f s hf.continuous hs hfAE hsAE hy.2
    have hprincipal := positiveCutoffMatrix_eq_principal g q hχ a b hy.2.1
      ((χ (chartInverse (I := I) a y))⁻¹ • f y)
    let V : EuStd → positiveSpinors →L[ℝ] negativeSpinors := fun z =>
      (Complex.I / 2 : ℂ) •
        (chiralSymbolPlus (chartMixedCovector (C := C) g Q q a b e z (α z))).toContinuousLinearMap.restrictScalars ℝ
    have hres : firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) (fun j => EuclideanSpace.single j 1) f y - s y + V y (f y) = 0 := by
      have hh := heq hy.1
      change WeakChartTranspose4.positiveChartExpression A g q a b
        (f ∘ toEuclidean) (toEuclidean.symm y) - s y + V y (f y) = 0 at hh
      rw [positiveChartExpression_eq_coefficients A g q a b f hy.2.1] at hh
      exact hh
    have hh := reciprocal_cancellation (positivePrincipalCoefficient (C := C) g q a b)
      (positiveZerothCoefficient A g q a b) V (fun j => EuclideanSpace.single j 1) (s y)
      ((contDiffAt_chartInverse_comp (C := C) a b hχ.contMDiffOn hy.2.1).differentiableAt (by simp))
      ((hf.differentiable (by norm_num)) y) hy.2.2 (hcorrection.trans hprincipal) hres
    change WeakChartTranspose4.positiveChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) + V y (w y) = 0
    rw [positiveChartExpression_eq_coefficients A g q a b w hy.2.1]
    exact hh

/-- Reciprocal removal of the actual cutoff, retaining the SAME original L2
input, SAME continuous correction and genuine unextended Dirac expression.
The i/2 determinant potential is unchanged. -/
theorem negative_uncut_equation (A : SpinCConnectionForms4 C) (a b e : M)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (u : NegativeL2Space C g) (f : EuStd → negativeSpinors) (α : EuStd → MetricComplexCotangent.C4)
    (s : EuStd → positiveSpinors) (hf : ContDiff ℝ 2 f) (hs : Continuous s)
    (hfAE : f =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hχ hχa hχb u : EuStd → negativeSpinors))
    (hsAE : s =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hη hηa hηb (negativeCutoffSymbolL2 g q hm hq hχ u) : EuStd → positiveSpinors))
    (Ω : Set EuStd)
    (heq : EqOn (fun y => WeakChartTranspose4.negativeChartExpression A g q a b
      (f ∘ toEuclidean) (toEuclidean.symm y) - s y +
      (Complex.I / 2 : ℂ) • chiralSymbolMinus
        (chartMixedCovector (C := C) g Q q a b e y (α y)) (f y)) 0 Ω) :
    let w : EuStd → negativeSpinors := fun y => (χ (chartInverse (I := I) a y))⁻¹ • f y
    ContDiffOn ℝ 2 w (nonzeroCutoffDomain (C := C) (χ := χ) a b) ∧
    (∀ᵐ y ∂(volume : Measure EuStd), y ∈ nonzeroCutoffDomain (C := C) (χ := χ) a b →
      w y = HermitianSectionLocalL2.localL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I (riemannianVolumeMeasure I M g) b u (chartInverse (I := I) a y)) ∧
    EqOn (fun y => WeakChartTranspose4.negativeChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) +
      (Complex.I / 2 : ℂ) • chiralSymbolMinus
        (chartMixedCovector (C := C) g Q q a b e y (α y)) (w y)) 0
      (Ω ∩ nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
  let w : EuStd → negativeSpinors := fun y => (χ (chartInverse (I := I) a y))⁻¹ • f y
  have hc : ContDiffOn ℝ 2 (fun y => χ (chartInverse (I := I) a y))
      (nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
    intro y hy
    exact ((contDiffAt_chartInverse_comp (C := C) a b hχ.contMDiffOn hy.1).of_le
      (by norm_num)).contDiffWithinAt
  have hw : ContDiffOn ℝ 2 w (nonzeroCutoffDomain (C := C) (χ := χ) a b) :=
    (hc.inv (fun _ hy => hy.2)).smul hf.contDiffOn
  refine ⟨hw,?_,?_⟩
  · filter_upwards [hfAE,chartL2_ae (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hχ hχa hχb u] with y hfy hraw
    intro hy
    have ht : y ∈ chartTargetEuclid (I := I) a := by
      rcases hy.1 with ⟨z,hz,rfl⟩
      exact ⟨z,hz.1,rfl⟩
    rw [pushed_apply_of_mem I a _ ht] at hraw
    change _ = χ (chartInverse (I := I) a y) • _ at hraw
    change (χ (chartInverse (I := I) a y))⁻¹ • f y = _
    rw [hfy,hraw,smul_smul,inv_mul_cancel₀ hy.2,one_smul]
    rfl
  · intro y hy
    have hcorrection := negative_same_witness_correction g q hm hq hχ a b hχa hχb
      hη hηa hηb hηone u f s hf.continuous hs hfAE hsAE hy.2
    have hprincipal := negativeCutoffMatrix_eq_principal g q hχ a b hy.2.1
      ((χ (chartInverse (I := I) a y))⁻¹ • f y)
    let V : EuStd → negativeSpinors →L[ℝ] positiveSpinors := fun z =>
      (Complex.I / 2 : ℂ) •
        (chiralSymbolMinus (chartMixedCovector (C := C) g Q q a b e z (α z))).toContinuousLinearMap.restrictScalars ℝ
    have hres : firstOrder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZerothCoefficient A g q a b) (fun j => EuclideanSpace.single j 1) f y - s y + V y (f y) = 0 := by
      have hh := heq hy.1
      change WeakChartTranspose4.negativeChartExpression A g q a b
        (f ∘ toEuclidean) (toEuclidean.symm y) - s y + V y (f y) = 0 at hh
      rw [negativeChartExpression_eq_coefficients A g q a b f hy.2.1] at hh
      exact hh
    have hh := reciprocal_cancellation (negativePrincipalCoefficient (C := C) g q a b)
      (negativeZerothCoefficient A g q a b) V (fun j => EuclideanSpace.single j 1) (s y)
      ((contDiffAt_chartInverse_comp (C := C) a b hχ.contMDiffOn hy.2.1).differentiableAt (by simp))
      ((hf.differentiable (by norm_num)) y) hy.2.2 (hcorrection.trans hprincipal) hres
    change WeakChartTranspose4.negativeChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) + V y (w y) = 0
    rw [negativeChartExpression_eq_coefficients A g q a b w hy.2.1]
    exact hh

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Every genuinely nonzero cutoff point lies inside the SAME compact buffer
and the genuine common cotangent/spin/base chart domain. -/
theorem nonzeroCutoffDomain_subset_buffer (a b e : M)
    (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt e)) {K U : Set EuStd}
    (hχK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport χ ⊆ K)
    (hKU : K ⊆ U) :
    nonzeroCutoffDomain (C := C) (χ := χ) a b ⊆
      U ∩ mixedFrameDomain (C := C) g Q a b e := by
  intro y hy
  obtain ⟨hz,hb⟩ := (mem_chartCoefficientDomain (C := C) a b y).mp hy.1
  have hx := subset_tsupport χ hy.2
  have hky : y ∈ K := by
    apply hχK
    refine ⟨chartInverse (I := I) a y,hx,?_⟩
    simp only [chartInverse, (extChartAt I a).right_inv hz,
      ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hKU hky,(mem_mixedFrameDomain (C := C) g Q a b e y).mpr ⟨hz,hb,hχQ hx⟩⟩

private theorem enrich_kernel_buffer {V F A S O E : Type*}
    {P Q : V → Prop} {R : V → F → A → S → O → Prop}
    {L T : V → F → A → S → O → Set E → Prop}
    (h : ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U, L v f a s o U)
    (ht : ∀ v f a s o, R v f a s o → ∀ U, L v f a s o U → T v f a s o U) :
    ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U, L v f a s o U ∧ T v f a s o U := by
  obtain ⟨v,hp,hq,f,a,s,o,hr,U,hU⟩ := h
  exact ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht v f a s o hr U hU⟩

open HermitianSectionH1 BundleDiracComposition4 MetricCotangentH4Real
open SpinorVariationH3Bound4
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
private local instance positiveH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance positiveH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

/-- The original H1 kernel constructs its SAME faithful H5 lift, SAME complete
buffer tuple, and actual uncut equation on the open nonzero-cutoff domain. -/
abbrev exists_positive_weak_kernel_uncut
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (j : J) (e : M) (ξ η : C^∞⟮I, M; ℝ⟯)
    (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)))
    (hχQ : tsupport ((ξ * ρ j) : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    (hηQ : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) (a j) (b j))
    (hχK : (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport ((ξ * ρ j) : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport ((ξ * ρ j) : M → ℝ), η x = 1)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  enrich_kernel_buffer
    (WeakKernelBuffer4.exists_positive_weak_kernel_buffer
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
      j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u hu)
    (fun v f α s o hall U hU => by
      have hraw := hall.1
      have hcorrection := positive_same_witness_correction g q hm hq (ξ * ρ j).contMDiff
        (a j) (b j) (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        η.contMDiff hηa hηb he
        (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v)
        f s hraw.1.continuous hraw.2.2.1 hraw.2.2.2.2.1 hraw.2.2.2.2.2.2.1
      have huncut := positive_uncut_equation g q hm hq (ξ * ρ j).contMDiff Q
        (geometricForms (C := C) g q hm hq) (a j) (b j) e
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        η.contMDiff hηa hηb he
        (HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v)
        f α s hraw.1 hraw.2.2.1 hraw.2.2.2.2.1 hraw.2.2.2.2.2.2.1
        (U ∩ mixedFrameDomain (C := C) g Q (a j) (b j) e) hU.2.2.2
      have hsub := nonzeroCutoffDomain_subset_buffer (C := C) g Q (a j) (b j) e hχQ hχK hU.2.1
      exact And.intro (isOpen_nonzeroCutoffDomain (C := C) (ξ * ρ j).contMDiff (a j) (b j))
        (And.intro hcorrection (And.intro huncut.1 (And.intro huncut.2.1
          (huncut.2.2.mono (s₁ := nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j))
            (fun y hy => And.intro (hsub hy) hy))))))

/-- The original H1 kernel constructs its SAME faithful H5 lift, SAME complete
buffer tuple, and actual uncut equation on the open nonzero-cutoff domain. -/
abbrev exists_negative_weak_kernel_uncut
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (j : J) (e : M) (ξ η : C^∞⟮I, M; ℝ⟯)
    (hξa : tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H (a j)).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)))
    (hχQ : tsupport ((ξ * ρ j) : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    (hηQ : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt e))
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) (a j) (b j))
    (hχK : (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport ((ξ * ρ j) : M → ℝ) ⊆ K)
    (he : ∀ x ∈ tsupport ((ξ * ρ j) : M → ℝ), η x = 1)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  enrich_kernel_buffer
    (WeakKernelBuffer4.exists_negative_weak_kernel_buffer
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀
      j e ξ η hξa hηa hηb hχQ hηQ hK hKΩ hχK he β u hu)
    (fun v f α s o hall U hU => by
      have hraw := hall.1
      have hcorrection := negative_same_witness_correction g q hm hq (ξ * ρ j).contMDiff
        (a j) (b j) (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        η.contMDiff hηa hηb he
        (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v)
        f s hraw.1.continuous hraw.2.2.1 hraw.2.2.2.2.1 hraw.2.2.2.2.2.2.1
      have huncut := negative_uncut_equation g q hm hq (ξ * ρ j).contMDiff Q
        (geometricForms (C := C) g q hm hq) (a j) (b j) e
        (tsupport_mul_subset_right.trans (ha j)) (tsupport_mul_subset_right.trans (hb j))
        η.contMDiff hηa hηb he
        (HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v)
        f α s hraw.1 hraw.2.2.1 hraw.2.2.2.2.1 hraw.2.2.2.2.2.2.1
        (U ∩ mixedFrameDomain (C := C) g Q (a j) (b j) e) hU.2.2.2
      have hsub := nonzeroCutoffDomain_subset_buffer (C := C) g Q (a j) (b j) e hχQ hχK hU.2.1
      exact And.intro (isOpen_nonzeroCutoffDomain (C := C) (ξ * ρ j).contMDiff (a j) (b j))
        (And.intro hcorrection (And.intro huncut.1 (And.intro huncut.2.1
          (huncut.2.2.mono (s₁ := nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j))
            (fun y hy => And.intro (hsub hy) hy))))))

end IndexTheory.Index.Spin4.CutoffReciprocal4
#lint- only unusedArguments simpNF synTaut
