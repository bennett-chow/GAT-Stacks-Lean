import IndexTheory.Index.RealScalarSystem4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.KernelRealScalarSystem4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
open WeakDirac4 WeakLocalization4 H1Dirac4 H1ChartDerivatives4
open ChartCoefficientExtension4 ChartCoefficients4 CompletedH1Chart4
open BundleDiracComposition4 MetricComplexCotangent MetricCotangentH4Real
open SpinorVariationH3Bound4 MixedFrameCutoffVariation4 MixedFrameSmoothness4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


variable {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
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

open CutoffReciprocal4 CutoffSymbolChart4 GeometricKernelSquare4
open DifferentialGeometry.Analysis.Sobolev.Chart

open GeometricKernelBound4
private theorem map_cutoffs {J X Y : Type*} {P : J → X → Y → Prop}
    {T T' : ∀ j x y, P j x y → Prop}
    (h : ∃ j x y, ∃ hp : P j x y, T j x y hp)
    (ht : ∀ j x y (hp : P j x y), T j x y hp → T' j x y hp) :
    ∃ j x y, ∃ hp : P j x y, T' j x y hp := by
  obtain ⟨j,x,y,hp,hT⟩ := h
  exact ⟨j,x,y,hp,ht j x y hp hT⟩

open RealScalarSystem4 CoordinateCometricBounds4
open scoped BigOperators NNReal

private theorem enrich_bound {P1 P2 : ℝ → Prop} {P3 : ℝ → ℝ → ℝ → Prop}
    {Old New : ℝ → ℝ → Prop}
    (h : ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      P1 r ∧ P2 r ∧ P3 r ell upper ∧ Old k r)
    (hn : ∀ k, 0 ≤ k → ∀ r ell upper, P1 r → P2 r → P3 r ell upper → Old k r → New k r) :
    ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      P1 r ∧ P2 r ∧ P3 r ell upper ∧ Old k r ∧ New k r := by
  obtain ⟨k,hk,r,hr,ell,hell,upper,hu,h1,h2,h3,ho⟩ := h
  exact ⟨k,hk,r,hr,ell,hell,upper,hu,h1,h2,h3,ho,hn k hk r ell upper h1 h2 h3 ho⟩

private theorem enrich_kernel {V F A S O E : Type*}
    {P Q : V → Prop} {R : V → F → A → S → O → Prop}
    {L T : V → F → A → S → O → Set E → Prop} {Z Z' : A → Prop}
    {Square Bound New : F → A → Prop}
    (h : ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U,
      L v f a s o U ∧ T v f a s o U ∧ Z a ∧ Z' a ∧ Square f a ∧ Bound f a)
    (hs : ∀ v f a s o, R v f a s o → ∀ U,
      L v f a s o U → T v f a s o U → Z a → Z' a → Square f a → Bound f a → New f a) :
    ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U,
      L v f a s o U ∧ T v f a s o U ∧ Z a ∧ Z' a ∧ Square f a ∧ New f a := by
  obtain ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz,hz',hsq,hb⟩ := h
  exact ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz,hz',hsq,hs v f a s o hr U hU ht hz hz' hsq hb⟩

/-- The SAME original-H1 kernel/H5/uncut witnesses and SAME compact ball,
constants, Gram bounds and scalar-system inequality now have exact four-real-
component coordinates, norm and ordered-derivative transport, and smooth
symmetric Gram coefficients with bounded derivatives through order three and
Lipschitz second derivatives. No UCP or additional rough regularity is assumed. -/
abbrev exists_positive_weak_kernel_real_system_neighborhood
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
    (p : M)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  map_cutoffs
    (KernelGeometricBound4.exists_positive_weak_kernel_system_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η _ hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f _ _ _ _ _ _ hT _ _ _ hB =>
        enrich_bound hB (fun k hk r _ _ _ hsub _ hineq => by
          let w : EuStd → positiveSpinors := fun y =>
            (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y
          have hC2 : ContDiffOn ℝ 2 (positiveRealCoordinates ∘ w)
              (nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j)) :=
            ContDiffOn.continuousLinearMap_comp positiveRealCoordinates.toContinuousLinearMap hT.2.2.1
          have hn : ∀ y, ‖(positiveRealCoordinates ∘ w) y‖ = ‖w y‖ :=
            fun y => positiveRealCoordinates.norm_map (w y)
          have hz : ∀ y, (positiveRealCoordinates ∘ w) y = 0 ↔ w y = 0 := by
            intro y
            exact positiveRealCoordinates.map_eq_zero_iff
          have hd : ∀ y v, fderiv ℝ (positiveRealCoordinates ∘ w) y v =
              positiveRealCoordinates (fderiv ℝ w y v) :=
            fun y v => first_derivative_transport _ _ y v
          have hdd : ∀ y v₁ v₂,
              fderiv ℝ (fun z => fderiv ℝ (positiveRealCoordinates ∘ w) z v₂) y v₁ =
                positiveRealCoordinates (fderiv ℝ (fun z => fderiv ℝ w z v₂) y v₁) :=
            fun y v₁ v₂ => second_derivative_transport _ _ y v₁ v₂
          have hg := actual_gram_control g q (geometricForms (C := C) g q hm hq)
            (geometricForms_regularity (C := C) g q hm hq) (a j) (b j)
            (toEuclidean (extChartAt I (a j) p)) r (fun _ hy => (hsub hy).1)
          have hi := fun y (hy : y ∈ Metric.closedBall (toEuclidean (extChartAt I (a j) p)) r) =>
            transport_system_bound positiveRealCoordinates w
              (coordinateGram (C := C) g q (a j) (b j) y)
              (fun j => EuclideanSpace.single j 1) y k (hineq y hy)
          have hc : ∀ y ∈ Metric.closedBall (toEuclidean (extChartAt I (a j) p)) r,
              ‖∑ i, ∑ l, coordinateGram (C := C) g q (a j) (b j) y i l •
                fderiv ℝ (fun z => fderiv ℝ (positiveRealCoordinates ∘ w) z
                  (EuclideanSpace.single l 1)) y (EuclideanSpace.single i 1)‖ ≤
                k * ((∑ l, ‖fderiv ℝ (positiveRealCoordinates ∘ w) y (EuclideanSpace.single l 1)‖) +
                  ‖(positiveRealCoordinates ∘ w) y‖) := by
            intro y hy
            exact (hi y hy).trans (mul_le_mul_of_nonneg_left
              (add_le_add (EuclideanSobolevFour.norm_le_sum_coordinate
                (fderiv ℝ (positiveRealCoordinates ∘ w) y)) (le_refl _)) hk)
          exact And.intro hC2 (And.intro hn (And.intro hz
            (And.intro hd (And.intro hdd (And.intro hg (And.intro hi hc)))))))))

/-- The SAME original-H1 kernel/H5/uncut witnesses and SAME compact ball,
constants, Gram bounds and scalar-system inequality now have exact four-real-
component coordinates, norm and ordered-derivative transport, and smooth
symmetric Gram coefficients with bounded derivatives through order three and
Lipschitz second derivatives. No UCP or additional rough regularity is assumed. -/
abbrev exists_negative_weak_kernel_real_system_neighborhood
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
    (p : M)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  map_cutoffs
    (KernelGeometricBound4.exists_negative_weak_kernel_system_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η _ hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f _ _ _ _ _ _ hT _ _ _ hB =>
        enrich_bound hB (fun k hk r _ _ _ hsub _ hineq => by
          let w : EuStd → negativeSpinors := fun y =>
            (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y
          have hC2 : ContDiffOn ℝ 2 (negativeRealCoordinates ∘ w)
              (nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j)) :=
            ContDiffOn.continuousLinearMap_comp negativeRealCoordinates.toContinuousLinearMap hT.2.2.1
          have hn : ∀ y, ‖(negativeRealCoordinates ∘ w) y‖ = ‖w y‖ :=
            fun y => negativeRealCoordinates.norm_map (w y)
          have hz : ∀ y, (negativeRealCoordinates ∘ w) y = 0 ↔ w y = 0 := by
            intro y
            exact negativeRealCoordinates.map_eq_zero_iff
          have hd : ∀ y v, fderiv ℝ (negativeRealCoordinates ∘ w) y v =
              negativeRealCoordinates (fderiv ℝ w y v) :=
            fun y v => first_derivative_transport _ _ y v
          have hdd : ∀ y v₁ v₂,
              fderiv ℝ (fun z => fderiv ℝ (negativeRealCoordinates ∘ w) z v₂) y v₁ =
                negativeRealCoordinates (fderiv ℝ (fun z => fderiv ℝ w z v₂) y v₁) :=
            fun y v₁ v₂ => second_derivative_transport _ _ y v₁ v₂
          have hg := actual_gram_control g q (geometricForms (C := C) g q hm hq)
            (geometricForms_regularity (C := C) g q hm hq) (a j) (b j)
            (toEuclidean (extChartAt I (a j) p)) r (fun _ hy => (hsub hy).1)
          have hi := fun y (hy : y ∈ Metric.closedBall (toEuclidean (extChartAt I (a j) p)) r) =>
            transport_system_bound negativeRealCoordinates w
              (coordinateGram (C := C) g q (a j) (b j) y)
              (fun j => EuclideanSpace.single j 1) y k (hineq y hy)
          have hc : ∀ y ∈ Metric.closedBall (toEuclidean (extChartAt I (a j) p)) r,
              ‖∑ i, ∑ l, coordinateGram (C := C) g q (a j) (b j) y i l •
                fderiv ℝ (fun z => fderiv ℝ (negativeRealCoordinates ∘ w) z
                  (EuclideanSpace.single l 1)) y (EuclideanSpace.single i 1)‖ ≤
                k * ((∑ l, ‖fderiv ℝ (negativeRealCoordinates ∘ w) y (EuclideanSpace.single l 1)‖) +
                  ‖(negativeRealCoordinates ∘ w) y‖) := by
            intro y hy
            exact (hi y hy).trans (mul_le_mul_of_nonneg_left
              (add_le_add (EuclideanSobolevFour.norm_le_sum_coordinate
                (fderiv ℝ (negativeRealCoordinates ∘ w) y)) (le_refl _)) hk)
          exact And.intro hC2 (And.intro hn (And.intro hz
            (And.intro hd (And.intro hdd (And.intro hg (And.intro hi hc)))))))))

end IndexTheory.Index.Spin4.KernelRealScalarSystem4
#lint- only unusedArguments simpNF synTaut
