import IndexTheory.Index.SpinorZeroOrderH4Bound4
import IndexTheory.Index.SpinorChartCutoffCompatibility4
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ReferenceH4Localization4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4
open BundleDiracComposition4
open ZeroOrderH4Four WeakLocalization4 CutoffSupport4 HermitianScalarMultiplier ChartCutoffCompatibility4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
private theorem localized_pair_from_maps
    {P Q X Y : Type*} [Add Q] [Add Y]
    (ip : P → X) (iq : Q → Y) (T : P → P) (S : Q → Q) (B : P → Q)
    (t : X → X) (r : Y → Y) (c : X → Y)
    (hadd : ∀ f g, iq (f+g) = iq f + iq g)
    (hT : ∀ u, ip (T u) = t (ip u)) (hS : ∀ f, iq (S f) = r (iq f))
    (hB : ∀ u, iq (B u) = c (ip u)) (G : Set (X × Y))
    (hcut : ∀ x y, (x,y) ∈ G → (t x, r y + c x) ∈ G)
    (u : P) (f : Q) (huf : (ip u, iq f) ∈ G) :
    ∃ u' : P, ∃ f' : Q, ip u' = t (ip u) ∧ iq f' = r (iq f) + c (ip u) ∧
      (ip u',iq f') ∈ G := by
  have hf : iq (S f + B u) = r (iq f) + c (ip u) :=
    (hadd _ _).trans (congrArg₂ (· + ·) (hS f) (hB u))
  refine ⟨T u,S f+B u,hT u,hf,?_⟩
  exact (congrArg (fun p => p ∈ G) (Prod.ext (hT u) hf)).mpr (hcut _ _ huf)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual smooth scalar and Clifford multipliers construct BOTH localized
entries in the SAME minimal H4 carriers. Their original L2 diagrams give the
actual localized weak Dirac equation; no higher-domain assertion is assumed. -/
theorem exists_positive_localized_H4_pair
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (u : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u,
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (fχ : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) +
        positiveCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) ∧
      (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb uχ,
        HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb fχ) ∈
        plusTransposeGraph (geometricForms g q hm hq) g q hm
          (geometricForms_regularity g q hm hq) := by
  have hT := exists_unique_positiveScalarH4 (C := C) g q hm hq ρ a b ha hb hχ
  have hS := exists_unique_negativeScalarH4 (C := C) g q hm hq ρ a b ha hb hχ
  have hB := exists_unique_positiveCutoffSymbolH4 (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,T,⟨_,_,_,hTi,_⟩,_⟩ := hT
  obtain ⟨_,_,S,⟨_,_,_,hSi,_⟩,_⟩ := hS
  obtain ⟨_,_,B,⟨_,_,_,hBi,_⟩,_⟩ := hB
  exact localized_pair_from_maps
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    T S B
    (multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ)
    (multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ)
    (positiveCutoffSymbolL2 g q hm hq hχ)
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).map_add hTi hSi hBi
    (plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq))
    (fun x y h => plusTransposeGraph_cutoff g q hm hq hχ
      (geometricForms g q hm hq) (geometricForms_regularity g q hm hq) x y h) u f huf

/-- Actual smooth scalar and Clifford multipliers construct BOTH localized
entries in the SAME minimal H4 carriers. Their original L2 diagrams give the
actual localized weak Dirac equation; no higher-domain assertion is assumed. -/
theorem exists_negative_localized_H4_pair
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (u : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u,
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq)) :
    ∃ (uχ : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (fχ : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ =
        multiplierL2 I (riemannianVolumeMeasure I M g) hχ
          (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) +
        negativeCutoffSymbolL2 g q hm hq hχ (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) ∧
      (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb uχ,
        HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb fχ) ∈
        minusTransposeGraph (geometricForms g q hm hq) g q hm
          (geometricForms_regularity g q hm hq) := by
  have hT := exists_unique_negativeScalarH4 (C := C) g q hm hq ρ a b ha hb hχ
  have hS := exists_unique_positiveScalarH4 (C := C) g q hm hq ρ a b ha hb hχ
  have hB := exists_unique_negativeCutoffSymbolH4 (C := C) g q hm hq ρ a b ha hb hχ
  obtain ⟨_,_,T,⟨_,_,_,hTi,_⟩,_⟩ := hT
  obtain ⟨_,_,S,⟨_,_,_,hSi,_⟩,_⟩ := hS
  obtain ⟨_,_,B,⟨_,_,_,hBi,_⟩,_⟩ := hB
  exact localized_pair_from_maps
    (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    T S B
    (multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ)
    (multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ)
    (negativeCutoffSymbolL2 g q hm hq hχ)
    (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).map_add hTi hSi hBi
    (minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq))
    (fun x y h => minusTransposeGraph_cutoff g q hm hq hχ
      (geometricForms g q hm hq) (geometricForms_regularity g q hm hq) x y h) u f huf


end IndexTheory.Index.Spin4.ReferenceH4Localization4
#lint- only unusedArguments simpNF synTaut
