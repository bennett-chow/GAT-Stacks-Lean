import IndexTheory.Index.CutoffCaccioppoli
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.KernelCaccioppoli4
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
    {Old Real New : ℝ → ℝ → Prop}
    (h : ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      P1 r ∧ P2 r ∧ P3 r ell upper ∧ Old k r ∧ Real k r)
    (hn : ∀ k, 0 ≤ k → ∀ r ell upper, 0 < ell → P1 r → P2 r → P3 r ell upper → Old k r → Real k r → New k r) :
    ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      P1 r ∧ P2 r ∧ P3 r ell upper ∧ Old k r ∧ Real k r ∧ New k r := by
  obtain ⟨k,hk,r,hr,ell,hell,upper,hu,h1,h2,h3,ho,hrl⟩ := h
  exact ⟨k,hk,r,hr,ell,hell,upper,hu,h1,h2,h3,ho,hrl,hn k hk r ell upper hell h1 h2 h3 ho hrl⟩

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


open ScalarPrincipalCutoff
abbrev positive_actual_kernel_caccioppoli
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
    (KernelRealScalarSystem4.exists_positive_weak_kernel_real_system_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η _ hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f _ _ _ _ _ _ hT _ _ _ hB =>
        enrich_bound hB (fun k hk r ell _ hell _ hsub hgram _ hreal => by
          let w : EuStd → E4 := positiveRealCoordinates ∘ (fun y =>
            (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y)
          let G := coordinateGram (C := C) g q (a j) (b j)
          let v : Fin (Module.finrank ℝ E4) → EuStd := fun l => EuclideanSpace.single l 1
          have hC2 : ContDiffOn ℝ 2 w
              (nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j)) := hreal.1
          have hsym : ∀ y i l, G y i l = G y l i := fun y i l => coordinateGram_symmetric g q (a j) (b j) y i l
          let x₀ := toEuclidean (extChartAt I (a j) p)
          have hG : ∀ i l, ContDiffOn ℝ 1 (fun y => G y i l) (Metric.ball x₀ r) := by
            intro i l
            exact ((hreal.2.2.2.2.2.1.1 i l).of_le (by simp)).mono
              (fun _ hy => (hsub (Metric.ball_subset_closedBall hy)).1)
          have hsys : ∀ y ∈ Metric.ball x₀ r,
              ‖principal G v w y‖ ≤ k * (‖fderiv ℝ w y‖ + ‖w y‖) :=
            fun y hy => hreal.2.2.2.2.2.2.1 y (Metric.ball_subset_closedBall hy)
          have hEll : ∀ y ∈ Metric.ball x₀ r, ∀ z : EuStd,
              ell * ‖z‖ ^ 2 ≤ ∑ i, ∑ l, G y i l * z i * z l := by
            intro y hy z
            simpa only [mul_assoc,mul_comm,mul_left_comm] using
              (hgram y (Metric.ball_subset_closedBall hy) z).1
          have hcut : ∀ ζ : EuStd → ℝ, ContDiff ℝ 2 ζ → HasCompactSupport ζ →
              tsupport ζ ⊆ Metric.ball x₀ r → ∃ Cenergy : ℝ, 0 ≤ Cenergy ∧
                ContDiff ℝ 2 (fun y => ζ y • w y) ∧
                HasCompactSupport (fun y => ζ y • w y) ∧
                Integrable (fun y => ∑ i : Fin (Module.finrank ℝ E4),
                  ‖fderiv ℝ (fun z => ζ z • w z) y (v i)‖ ^ 2) volume ∧
                IntegrableOn (fun y => ‖w y‖ ^ 2) (tsupport ζ) volume ∧
                (∫ y, ∑ i : Fin (Module.finrank ℝ E4),
                  ‖fderiv ℝ (fun z => ζ z • w z) y (v i)‖ ^ 2) ≤
                    Cenergy * ∫ y in tsupport ζ, ‖w y‖ ^ 2 := by
            intro ζ hζ hζc hζΩ
            have hh := CutoffCaccioppoli.exists_cutoff_caccioppoli (F := E4)
              Metric.isOpen_ball G hG (fun y _ i l => hsym y i l)
              ζ hζ hζc hζΩ ell hell hEll k hk
            obtain ⟨Cenergy,hC,hall⟩ := hh
            exact ⟨Cenergy,hC,hall w (hC2.mono (fun _ hy => hsub (Metric.ball_subset_closedBall hy))) hsys⟩
          exact hcut)))

abbrev negative_actual_kernel_caccioppoli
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
    (KernelRealScalarSystem4.exists_negative_weak_kernel_real_system_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η _ hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f _ _ _ _ _ _ hT _ _ _ hB =>
        enrich_bound hB (fun k hk r ell _ hell _ hsub hgram _ hreal => by
          let w : EuStd → E4 := negativeRealCoordinates ∘ (fun y =>
            (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y)
          let G := coordinateGram (C := C) g q (a j) (b j)
          let v : Fin (Module.finrank ℝ E4) → EuStd := fun l => EuclideanSpace.single l 1
          have hC2 : ContDiffOn ℝ 2 w
              (nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j)) := hreal.1
          have hsym : ∀ y i l, G y i l = G y l i := fun y i l => coordinateGram_symmetric g q (a j) (b j) y i l
          let x₀ := toEuclidean (extChartAt I (a j) p)
          have hG : ∀ i l, ContDiffOn ℝ 1 (fun y => G y i l) (Metric.ball x₀ r) := by
            intro i l
            exact ((hreal.2.2.2.2.2.1.1 i l).of_le (by simp)).mono
              (fun _ hy => (hsub (Metric.ball_subset_closedBall hy)).1)
          have hsys : ∀ y ∈ Metric.ball x₀ r,
              ‖principal G v w y‖ ≤ k * (‖fderiv ℝ w y‖ + ‖w y‖) :=
            fun y hy => hreal.2.2.2.2.2.2.1 y (Metric.ball_subset_closedBall hy)
          have hEll : ∀ y ∈ Metric.ball x₀ r, ∀ z : EuStd,
              ell * ‖z‖ ^ 2 ≤ ∑ i, ∑ l, G y i l * z i * z l := by
            intro y hy z
            simpa only [mul_assoc,mul_comm,mul_left_comm] using
              (hgram y (Metric.ball_subset_closedBall hy) z).1
          have hcut : ∀ ζ : EuStd → ℝ, ContDiff ℝ 2 ζ → HasCompactSupport ζ →
              tsupport ζ ⊆ Metric.ball x₀ r → ∃ Cenergy : ℝ, 0 ≤ Cenergy ∧
                ContDiff ℝ 2 (fun y => ζ y • w y) ∧
                HasCompactSupport (fun y => ζ y • w y) ∧
                Integrable (fun y => ∑ i : Fin (Module.finrank ℝ E4),
                  ‖fderiv ℝ (fun z => ζ z • w z) y (v i)‖ ^ 2) volume ∧
                IntegrableOn (fun y => ‖w y‖ ^ 2) (tsupport ζ) volume ∧
                (∫ y, ∑ i : Fin (Module.finrank ℝ E4),
                  ‖fderiv ℝ (fun z => ζ z • w z) y (v i)‖ ^ 2) ≤
                    Cenergy * ∫ y in tsupport ζ, ‖w y‖ ^ 2 := by
            intro ζ hζ hζc hζΩ
            have hh := CutoffCaccioppoli.exists_cutoff_caccioppoli (F := E4)
              Metric.isOpen_ball G hG (fun y _ i l => hsym y i l)
              ζ hζ hζc hζΩ ell hell hEll k hk
            obtain ⟨Cenergy,hC,hall⟩ := hh
            exact ⟨Cenergy,hC,hall w (hC2.mono (fun _ hy => hsub (Metric.ball_subset_closedBall hy))) hsys⟩
          exact hcut)))

end IndexTheory.Index.Spin4.KernelCaccioppoli4
#lint- only unusedArguments simpNF synTaut
