import IndexTheory.Index.SpinorH1ChartL4Four
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Bilinear
import IndexTheory.Index.HermitianSectionChartL2
import IndexTheory.Index.SpinorFibers4


/-! Literal Holder products of two bounded L4 maps. The output is ordinary L2;
its AE representative is the actual supplied real bilinear pairing. -/
noncomputable section
namespace IndexTheory.Index.LocalL4Products
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (r := 4) (by norm_num)).symm
  rw [h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  exact_mod_cast (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)⟩
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
  {F G W X Y : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (B : F →L[ℝ] G →L[ℝ] W)
  (S : X →L[ℝ] Lp F 4 μ) (T : Y →L[ℝ] Lp G 4 μ)

/-- The actual continuous real bilinear Holder product, composed with the
specified bounded L4 maps. -/
def product : X →L[ℝ] Y →L[ℝ] Lp W 2 μ :=
  (B.holderL μ 4 4 2).bilinearComp S T

/-- The resulting ordinary L2 class has the literal pointwise pairing as its
AE representative. -/
theorem product_apply_ae (u : X) (v : Y) :
    (product μ B S T u v : α → W) =ᵐ[μ] fun x => B (S u x) (T v x) :=
  B.coeFn_holder (S u) (T v)

/-- Both AE identifications may be transported without identifying Lp spaces. -/
theorem product_apply_ae_of_ae (u : X) (v : Y) {f : α → F} {g : α → G}
    (hf : (S u : α → F) =ᵐ[μ] f) (hg : (T v : α → G) =ᵐ[μ] g) :
    (product μ B S T u v : α → W) =ᵐ[μ] fun x => B (f x) (g x) := by
  filter_upwards [product_apply_ae μ B S T u v,hf,hg] with x hx hfx hgx
  rw [hx,hfx,hgx]

/-- The true Holder norm bound, including the actual two input-map norms. -/
theorem product_apply_norm_le (u : X) (v : Y) :
    ‖product μ B S T u v‖ ≤ (‖B‖ * ‖S‖ * ‖T‖) * ‖u‖ * ‖v‖ := by
  have h := B.norm_holder_apply_apply_le (r := 2) (S u) (T v)
  change ‖product μ B S T u v‖ ≤ ‖B‖ * ‖S u‖ * ‖T v‖ at h
  calc
    _ ≤ ‖B‖ * ‖S u‖ * ‖T v‖ := h
    _ ≤ ‖B‖ * (‖S‖ * ‖u‖) * (‖T‖ * ‖v‖) := by
      gcongr
      · exact S.le_opNorm u
      · exact T.le_opNorm v
    _ = _ := by ring

/-- An operator norm estimate for the actual bounded real bilinear map. -/
theorem norm_product_le : ‖product μ B S T‖ ≤ ‖B‖ * ‖S‖ * ‖T‖ := by
  apply (product μ B S T).opNorm_le_bound (by positivity)
  intro u
  apply (product μ B S T u).opNorm_le_bound (by positivity)
  intro v
  exact product_apply_norm_le μ B S T u v

end IndexTheory.Index.LocalL4Products


/-! Pointwise cutoff factors in the actual zero-extended coordinates. The raw
uncut coordinates below are not asserted to belong to any Lp space. -/
noncomputable section
namespace IndexTheory.Index.ChartCutoffPairing
open Bundle MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionChartL2
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The scalar cutoff factor is literal, including the zero extension outside
the actual chart target. -/
theorem coordinates_eq_cutoff_smul_uncut (c d : M) (χ : M → ℝ)
    (s : ContMDiffSection I F ∞ V) (y : EuStd) :
    chartCoordinatesLinear I c d χ s y =
      χ ((extChartAt I c).symm (toEuclidean.symm y)) •
        chartCoordinatesLinear I c d (fun _ => 1) s y := by
  classical
  change pushed I c (cutoffCoordinates I d χ s) y = _
  change pushed I c (cutoffCoordinates I d χ s) y =
    χ ((extChartAt I c).symm (toEuclidean.symm y)) •
      pushed I c (cutoffCoordinates I d (fun _ => 1) s) y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · simp only [pushed,hy,ite_true,cutoffCoordinates,one_smul]
  · simp only [pushed,hy,ite_false,smul_zero]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pairing two actual cutoff coordinate functions introduces the product of
the TWO cutoff factors. -/
theorem pairing_cutoff_coordinates (B : F →L[ℝ] F →L[ℝ] W)
    (c d : M) (χ η : M → ℝ) (s t : ContMDiffSection I F ∞ V) (y : EuStd) :
    B (chartCoordinatesLinear I c d χ s y) (chartCoordinatesLinear I c d η t y) =
      (χ ((extChartAt I c).symm (toEuclidean.symm y)) *
        η ((extChartAt I c).symm (toEuclidean.symm y))) •
      B (chartCoordinatesLinear I c d (fun _ => 1) s y)
        (chartCoordinatesLinear I c d (fun _ => 1) t y) := by
  rw [coordinates_eq_cutoff_smul_uncut I c d χ s y,
    coordinates_eq_cutoff_smul_uncut I c d η t y]
  simp only [map_smul,smul_apply,smul_smul, mul_comm]

/-- In the same-cutoff case the exact factor is χ squared. -/
theorem pairing_same_cutoff_coordinates (B : F →L[ℝ] F →L[ℝ] W)
    (c d : M) (χ : M → ℝ) (s t : ContMDiffSection I F ∞ V) (y : EuStd) :
    B (chartCoordinatesLinear I c d χ s y) (chartCoordinatesLinear I c d χ t y) =
      (χ ((extChartAt I c).symm (toEuclidean.symm y)))^2 •
      B (chartCoordinatesLinear I c d (fun _ => 1) s y)
        (chartCoordinatesLinear I c d (fun _ => 1) t y) := by
  simpa only [pow_two] using pairing_cutoff_coordinates I B c d χ χ s t y

end IndexTheory.Index.ChartCutoffPairing


/-! Nonzero real continuous bilinear pairings on the original Hermitian
chiral spinors. The real inner product is the real part of the existing
complex inner product, with the original carrier and norm unchanged. -/
noncomputable section
namespace IndexTheory.Index.Spin4.LocalSpinorPairing4

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors

/-- The real part of the actual positive-spinor Hermitian pairing. -/
def positivePairing : positiveSpinors →L[ℝ] positiveSpinors →L[ℝ] ℝ := innerSL ℝ

/-- The real part of the actual negative-spinor Hermitian pairing. -/
def negativePairing : negativeSpinors →L[ℝ] negativeSpinors →L[ℝ] ℝ := innerSL ℝ

theorem positivePairing_apply (s t : positiveSpinors) :
    positivePairing s t = Complex.re (inner ℂ s t) := rfl

theorem negativePairing_apply (s t : negativeSpinors) :
    negativePairing s t = Complex.re (inner ℂ s t) := rfl

theorem positivePairing_self (s : positiveSpinors) : positivePairing s s = ‖s‖ ^ 2 :=
  real_inner_self_eq_norm_sq s

theorem negativePairing_self (s : negativeSpinors) : negativePairing s s = ‖s‖ ^ 2 :=
  real_inner_self_eq_norm_sq s

/-- A concrete unit spinor makes the positive pairing equal to one. -/
theorem exists_positive_unit :
    ∃ s : positiveSpinors, ‖s‖ = 1 ∧ positivePairing s s = 1 := by
  refine ⟨positiveSpinorIsometry (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)), ?_, ?_⟩
  · simp
  · rw [positivePairing_self]
    simp

/-- A concrete unit spinor makes the negative pairing equal to one. -/
theorem exists_negative_unit :
    ∃ s : negativeSpinors, ‖s‖ = 1 ∧ negativePairing s s = 1 := by
  refine ⟨negativeSpinorIsometry (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)), ?_, ?_⟩
  · simp
  · rw [negativePairing_self]
    simp

theorem positivePairing_ne_zero : positivePairing ≠ 0 := by
  obtain ⟨s,_,hs⟩ := exists_positive_unit
  intro h
  have hh : (1 : ℝ) = 0 := by
    simpa only [hs, _root_.zero_apply] using congrArg (fun B => B s s) h
  exact one_ne_zero hh

theorem negativePairing_ne_zero : negativePairing ≠ 0 := by
  obtain ⟨s,_,hs⟩ := exists_negative_unit
  intro h
  have hh : (1 : ℝ) = 0 := by
    simpa only [hs, _root_.zero_apply] using congrArg (fun B => B s s) h
  exact one_ne_zero hh

end IndexTheory.Index.Spin4.LocalSpinorPairing4

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.LocalH1Products4
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1 HermitianSectionChartL4 WeakDirac4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℝ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℝ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

include A q R in
/-- A single original-H1 Sobolev constant yields the literal real bilinear L2
product for every fiber pairing. Both inputs use the SAME cutoff; its smooth
coordinate formula therefore has the exact squared cutoff factor. -/
theorem exists_unique_positive_local_product :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : positiveSpinors →L[ℝ] positiveSpinors →L[ℝ] W,
      ∃! P : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℝ]
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℝ]
        Lp W 2 (volume : Measure EuStd),
      (∀ u v, (P u v : EuStd → W) =ᵐ[volume] fun y =>
        B (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y)
          (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb v) y)) ∧
      (∀ s t : PositiveSmoothL2 C g,
        (P (smoothEmbeddingH1 I g ρ a b ha hb s)
          (smoothEmbeddingH1 I g ρ a b ha hb t) : EuStd → W) =ᵐ[volume] fun y =>
          (χ ((extChartAt I c).symm
            (toEuclidean.symm y)))^2 •
          B (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ s) y)
            (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ t) y)) ∧
      ‖P‖ ≤ ‖B‖ * K^2 := by
  have hInfo := ChartL4Four.exists_unique_positive_chartL4 A g q R ρ a b ha hb c d χ hc hd
  rcases hInfo with ⟨K,hK,T,⟨hTs,hTae,hTnorm⟩,_⟩
  refine ⟨K,hK,?_⟩
  intro B
  let S := T.restrictScalars ℝ
  let P := LocalL4Products.product volume B S S
  have hP (u v) : (P u v : EuStd → W) =ᵐ[volume] fun y =>
      B (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y)
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb v) y) :=
    LocalL4Products.product_apply_ae_of_ae volume B S S u v (hTae u) (hTae v)
  refine ⟨P,⟨hP,?_,?_⟩,?_⟩
  · intro s t
    have hs := (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ s)).coeFn_toLp
    have ht := (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ t)).coeFn_toLp
    have hsT : (S (smoothEmbeddingH1 I g ρ a b ha hb s) : EuStd → positiveSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ s) := by
      change (T (smoothEmbeddingH1 I g ρ a b ha hb s) : EuStd → positiveSpinors) =ᵐ[volume] _
      rw [hTs s]
      exact hs
    have htT : (S (smoothEmbeddingH1 I g ρ a b ha hb t) : EuStd → positiveSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ t) := by
      change (T (smoothEmbeddingH1 I g ρ a b ha hb t) : EuStd → positiveSpinors) =ᵐ[volume] _
      rw [hTs t]
      exact ht
    have hraw := LocalL4Products.product_apply_ae_of_ae volume B S S
      (smoothEmbeddingH1 I g ρ a b ha hb s) (smoothEmbeddingH1 I g ρ a b ha hb t) hsT htT
    filter_upwards [hraw] with y hy
    rw [hy]
    exact ChartCutoffPairing.pairing_same_cutoff_coordinates I B c d χ
      (toSection I _ s) (toSection I _ t) y
  · have hn := LocalL4Products.norm_product_le volume B S S
    have hS : ‖S‖ ≤ K := by simpa only [S,ContinuousLinearMap.norm_restrictScalars] using hTnorm
    calc
      ‖P‖ ≤ ‖B‖ * ‖S‖ * ‖S‖ := hn
      _ ≤ ‖B‖ * K * K := by gcongr
      _ = ‖B‖ * K^2 := by ring
  · intro Q hQ
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact Lp.ext ((hQ.1 u v).trans (hP u v).symm)

include A q R in
/-- A single original-H1 Sobolev constant yields the literal real bilinear L2
product for every fiber pairing. Both inputs use the SAME cutoff; its smooth
coordinate formula therefore has the exact squared cutoff factor. -/
theorem exists_unique_negative_local_product :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : negativeSpinors →L[ℝ] negativeSpinors →L[ℝ] W,
      ∃! P : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℝ]
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℝ]
        Lp W 2 (volume : Measure EuStd),
      (∀ u v, (P u v : EuStd → W) =ᵐ[volume] fun y =>
        B (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y)
          (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb v) y)) ∧
      (∀ s t : NegativeSmoothL2 C g,
        (P (smoothEmbeddingH1 I g ρ a b ha hb s)
          (smoothEmbeddingH1 I g ρ a b ha hb t) : EuStd → W) =ᵐ[volume] fun y =>
          (χ ((extChartAt I c).symm
            (toEuclidean.symm y)))^2 •
          B (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ s) y)
            (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ t) y)) ∧
      ‖P‖ ≤ ‖B‖ * K^2 := by
  have hInfo := ChartL4Four.exists_unique_negative_chartL4 A g q R ρ a b ha hb c d χ hc hd
  rcases hInfo with ⟨K,hK,T,⟨hTs,hTae,hTnorm⟩,_⟩
  refine ⟨K,hK,?_⟩
  intro B
  let S := T.restrictScalars ℝ
  let P := LocalL4Products.product volume B S S
  have hP (u v) : (P u v : EuStd → W) =ᵐ[volume] fun y =>
      B (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u) y)
        (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb v) y) :=
    LocalL4Products.product_apply_ae_of_ae volume B S S u v (hTae u) (hTae v)
  refine ⟨P,⟨hP,?_,?_⟩,?_⟩
  · intro s t
    have hs := (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ s)).coeFn_toLp
    have ht := (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ t)).coeFn_toLp
    have hsT : (S (smoothEmbeddingH1 I g ρ a b ha hb s) : EuStd → negativeSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ s) := by
      change (T (smoothEmbeddingH1 I g ρ a b ha hb s) : EuStd → negativeSpinors) =ᵐ[volume] _
      rw [hTs s]
      exact hs
    have htT : (S (smoothEmbeddingH1 I g ρ a b ha hb t) : EuStd → negativeSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ t) := by
      change (T (smoothEmbeddingH1 I g ρ a b ha hb t) : EuStd → negativeSpinors) =ᵐ[volume] _
      rw [hTs t]
      exact ht
    have hraw := LocalL4Products.product_apply_ae_of_ae volume B S S
      (smoothEmbeddingH1 I g ρ a b ha hb s) (smoothEmbeddingH1 I g ρ a b ha hb t) hsT htT
    filter_upwards [hraw] with y hy
    rw [hy]
    exact ChartCutoffPairing.pairing_same_cutoff_coordinates I B c d χ
      (toSection I _ s) (toSection I _ t) y
  · have hn := LocalL4Products.norm_product_le volume B S S
    have hS : ‖S‖ ≤ K := by simpa only [S,ContinuousLinearMap.norm_restrictScalars] using hTnorm
    calc
      ‖P‖ ≤ ‖B‖ * ‖S‖ * ‖S‖ := hn
      _ ≤ ‖B‖ * K * K := by gcongr
      _ = ‖B‖ * K^2 := by ring
  · intro Q hQ
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact Lp.ext ((hQ.1 u v).trans (hP u v).symm)

end IndexTheory.Index.Spin4.LocalH1Products4
