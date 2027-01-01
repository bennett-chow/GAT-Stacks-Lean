/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedScalarH1Transport
import RicciFlow.Analysis.Sobolev.NestedVectorH1Transport
import RicciFlow.Analysis.Sobolev.OpenFamilyForms

/-! # Native moving forms on direct and nested open carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private lemma pairing_transport {A AU AV AW : Type*}
    {eU : AU → A} {eV : AV → A} {eW : AW → AU} {J : AW → AV}
    {F : A → A → ℝ} {FU : AU → AU → ℝ} {FV : AV → AV → ℝ} {FW : AW → AW → ℝ}
    (hJ : ∀ a, eV (J a) = eU (eW a))
    (hU : ∀ a b, F (eU a) (eU b) = FU a b)
    (hV : ∀ a b, F (eV a) (eV b) = FV a b)
    (hW : ∀ a b, FU (eW a) (eW b) = FW a b) (a b : AW) : FV (J a) (J b) = FW a b := by
  calc
    FV (J a) (J b) = F (eV (J a)) (eV (J b)) := (hV _ _).symm
    _ = F (eU (eW a)) (eU (eW b)) := by rw [hJ, hJ]
    _ = FU (eW a) (eW b) := hU _ _
    _ = FW a b := hW _ _

private lemma pairings2 {A AU AV AW : Type*}
    {eU : AU → A} {eV : AV → A} {eW : AW → AU} {J : AW → AV}
    {F1 : A → A → ℝ} {FU1 : AU → AU → ℝ}
    {FV1 : AV → AV → ℝ} {FW1 : AW → AW → ℝ}
    {F2 : A → A → ℝ} {FU2 : AU → AU → ℝ}
    {FV2 : AV → AV → ℝ} {FW2 : AW → AW → ℝ}
    (hJ : ∀ a, eV (J a) = eU (eW a))
    (hU : ∀ a b, F1 (eU a) (eU b) = FU1 a b ∧
      F2 (eU a) (eU b) = FU2 a b)
    (hV : ∀ a b, F1 (eV a) (eV b) = FV1 a b ∧
      F2 (eV a) (eV b) = FV2 a b)
    (hW : ∀ a b, FU1 (eW a) (eW b) = FW1 a b ∧
      FU2 (eW a) (eW b) = FW2 a b)
    (a b : AW) : FV1 (J a) (J b) = FW1 a b ∧
      FV2 (J a) (J b) = FW2 a b := by
  refine ⟨?_, ?_⟩
  · exact pairing_transport hJ (fun x y => (hU x y).1)
      (fun x y => (hV x y).1) (fun x y => (hW x y).1) a b
  · exact pairing_transport hJ (fun x y => (hU x y).2)
      (fun x y => (hV x y).2) (fun x y => (hW x y).2) a b

private lemma pairings4 {A AU AV AW : Type*}
    {eU : AU → A} {eV : AV → A} {eW : AW → AU} {J : AW → AV}
    {F1 : A → A → ℝ} {FU1 : AU → AU → ℝ}
    {FV1 : AV → AV → ℝ} {FW1 : AW → AW → ℝ}
    {F2 : A → A → ℝ} {FU2 : AU → AU → ℝ}
    {FV2 : AV → AV → ℝ} {FW2 : AW → AW → ℝ}
    {F3 : A → A → ℝ} {FU3 : AU → AU → ℝ}
    {FV3 : AV → AV → ℝ} {FW3 : AW → AW → ℝ}
    {F4 : A → A → ℝ} {FU4 : AU → AU → ℝ}
    {FV4 : AV → AV → ℝ} {FW4 : AW → AW → ℝ}
    (hJ : ∀ a, eV (J a) = eU (eW a))
    (hU : ∀ a b, F1 (eU a) (eU b) = FU1 a b ∧
      F2 (eU a) (eU b) = FU2 a b ∧
      F3 (eU a) (eU b) = FU3 a b ∧
      F4 (eU a) (eU b) = FU4 a b)
    (hV : ∀ a b, F1 (eV a) (eV b) = FV1 a b ∧
      F2 (eV a) (eV b) = FV2 a b ∧
      F3 (eV a) (eV b) = FV3 a b ∧
      F4 (eV a) (eV b) = FV4 a b)
    (hW : ∀ a b, FU1 (eW a) (eW b) = FW1 a b ∧
      FU2 (eW a) (eW b) = FW2 a b ∧
      FU3 (eW a) (eW b) = FW3 a b ∧
      FU4 (eW a) (eW b) = FW4 a b)
    (a b : AW) : FV1 (J a) (J b) = FW1 a b ∧
      FV2 (J a) (J b) = FW2 a b ∧
      FV3 (J a) (J b) = FW3 a b ∧
      FV4 (J a) (J b) = FW4 a b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pairing_transport hJ (fun x y => (hU x y).1)
      (fun x y => (hV x y).1) (fun x y => (hW x y).1) a b
  · exact pairing_transport hJ (fun x y => (hU x y).2.1)
      (fun x y => (hV x y).2.1) (fun x y => (hW x y).2.1) a b
  · exact pairing_transport hJ (fun x y => (hU x y).2.2.1)
      (fun x y => (hV x y).2.2.1) (fun x y => (hW x y).2.2.1) a b
  · exact pairing_transport hJ (fun x y => (hU x y).2.2.2)
      (fun x y => (hV x y).2.2.2) (fun x y => (hW x y).2.2.2) a b

private lemma vector_h1_triangle (q : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let J := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    ∀ a : TensorH1Compl ((q.restrictOpen U).restrictOpen W) 1 0,
      vectorOpenH1Isometry q V (J a) =
        vectorOpenH1Isometry q U (vectorOpenH1Isometry (q.restrictOpen U) W a) := by
  exact (exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.2.2.2.2.2

private lemma scalar_h1_triangle (q : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let J := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    ∀ a : TensorH1Compl ((q.restrictOpen U).restrictOpen W) 0 0,
      scalarOpenH1Isometry q V (J a) =
        scalarOpenH1Isometry q U (scalarOpenH1Isometry (q.restrictOpen U) W a) := by
  exact (exists_unique_native_nested_scalar_H1_transport q hVU).choose_spec.1.2.2.2.2.2.2

private lemma vector_forms_transport
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ} {B KR : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qU := q.restrictOpen U
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gU := fun t => (g t).restrictOpen U
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    ∀ (hbU : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set U) qU (gU t) C)
      (hAU : ∀ t ∈ K, VectorConnectionBound qU (gU t) B)
      (hRU : ∀ t ∈ K, ∀ (x : U) (v : TangentSpace I x),
        |ricciTensor (gU t) x v v| ≤ KR * (gU t).inner x v v),
    ∀ (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) C)
      (hAV : ∀ t ∈ K, VectorConnectionBound qV (gV t) B)
      (hRV : ∀ t ∈ K, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KR * (gV t).inner x v v),
    ∀ (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) C)
      (hAW : ∀ t ∈ K, VectorConnectionBound qW (gW t) B)
      (hRW : ∀ t ∈ K, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KR * (gW t).inner x v v),
      (∀ (t : K) (a b : TensorH1Compl qU 1 0),
        vectorMetricFamilyMass q g hb hA t (vectorOpenH1Isometry q U a) (vectorOpenH1Isometry q U
          b) =
          vectorMetricFamilyMass qU gU hbU hAU t a b ∧
        vectorMetricFamilyEnergy q g hb hA t (vectorOpenH1Isometry q U a) (vectorOpenH1Isometry q
          U b) =
          vectorMetricFamilyEnergy qU gU hbU hAU t a b ∧
        vectorMetricFamilyRicci q g hb hA hR t (vectorOpenH1Isometry q U a) (vectorOpenH1Isometry
          q U b) =
          vectorMetricFamilyRicci qU gU hbU hAU hRU t a b ∧
        vectorMetricFamilyFlux q g hb hA hR t (vectorOpenH1Isometry q U a) (vectorOpenH1Isometry q
          U b) =
          vectorMetricFamilyFlux qU gU hbU hAU hRU t a b) →
      (∀ (t : K) (a b : TensorH1Compl qV 1 0),
        vectorMetricFamilyMass q g hb hA t (vectorOpenH1Isometry q V a) (vectorOpenH1Isometry q V
          b) =
          vectorMetricFamilyMass qV gV hbV hAV t a b ∧
        vectorMetricFamilyEnergy q g hb hA t (vectorOpenH1Isometry q V a) (vectorOpenH1Isometry q
          V b) =
          vectorMetricFamilyEnergy qV gV hbV hAV t a b ∧
        vectorMetricFamilyRicci q g hb hA hR t (vectorOpenH1Isometry q V a) (vectorOpenH1Isometry
          q V b) =
          vectorMetricFamilyRicci qV gV hbV hAV hRV t a b ∧
        vectorMetricFamilyFlux q g hb hA hR t (vectorOpenH1Isometry q V a) (vectorOpenH1Isometry q
          V b) =
          vectorMetricFamilyFlux qV gV hbV hAV hRV t a b) →
      (∀ (t : K) (a b : TensorH1Compl qW 1 0),
        vectorMetricFamilyMass qU gU hbU hAU t (vectorOpenH1Isometry qU W a) (vectorOpenH1Isometry
          qU W b) =
          vectorMetricFamilyMass qW gW hbW hAW t a b ∧
        vectorMetricFamilyEnergy qU gU hbU hAU t (vectorOpenH1Isometry qU W a)
          (vectorOpenH1Isometry qU W b) =
          vectorMetricFamilyEnergy qW gW hbW hAW t a b ∧
        vectorMetricFamilyRicci qU gU hbU hAU hRU t (vectorOpenH1Isometry qU W a)
          (vectorOpenH1Isometry qU W b) =
          vectorMetricFamilyRicci qW gW hbW hAW hRW t a b ∧
        vectorMetricFamilyFlux qU gU hbU hAU hRU t (vectorOpenH1Isometry qU W a)
          (vectorOpenH1Isometry qU W b) =
          vectorMetricFamilyFlux qW gW hbW hAW hRW t a b) →
      ∀ (t : K) (a b : TensorH1Compl qW 1 0),
        vectorMetricFamilyMass qV gV hbV hAV t (J a) (J b) =
          vectorMetricFamilyMass qW gW hbW hAW t a b ∧
        vectorMetricFamilyEnergy qV gV hbV hAV t (J a) (J b) =
          vectorMetricFamilyEnergy qW gW hbW hAW t a b ∧
        vectorMetricFamilyRicci qV gV hbV hAV hRV t (J a) (J b) =
          vectorMetricFamilyRicci qW gW hbW hAW hRW t a b ∧
        vectorMetricFamilyFlux qV gV hbV hAV hRV t (J a) (J b) =
          vectorMetricFamilyFlux qW gW hbW hAW hRW t a b := by
  intro _σU _σV W _σW qU qV qW gU gV gW J
    hbU hAU hRU hbV hAV hRV hbW hAW hRW hU hV hW t a b
  exact pairings4
    (F1 := fun x y => vectorMetricFamilyMass q g hb hA t x y)
    (FU1 := fun x y => vectorMetricFamilyMass qU gU hbU hAU t x y)
    (FV1 := fun x y => vectorMetricFamilyMass qV gV hbV hAV t x y)
    (FW1 := fun x y => vectorMetricFamilyMass qW gW hbW hAW t x y)
    (F2 := fun x y => vectorMetricFamilyEnergy q g hb hA t x y)
    (FU2 := fun x y => vectorMetricFamilyEnergy qU gU hbU hAU t x y)
    (FV2 := fun x y => vectorMetricFamilyEnergy qV gV hbV hAV t x y)
    (FW2 := fun x y => vectorMetricFamilyEnergy qW gW hbW hAW t x y)
    (F3 := fun x y => vectorMetricFamilyRicci q g hb hA hR t x y)
    (FU3 := fun x y => vectorMetricFamilyRicci qU gU hbU hAU hRU t x y)
    (FV3 := fun x y => vectorMetricFamilyRicci qV gV hbV hAV hRV t x y)
    (FW3 := fun x y => vectorMetricFamilyRicci qW gW hbW hAW hRW t x y)
    (F4 := fun x y => vectorMetricFamilyFlux q g hb hA hR t x y)
    (FU4 := fun x y => vectorMetricFamilyFlux qU gU hbU hAU hRU t x y)
    (FV4 := fun x y => vectorMetricFamilyFlux qV gV hbV hAV hRV t x y)
    (FW4 := fun x y => vectorMetricFamilyFlux qW gW hbW hAW hRW t x y)
    (vector_h1_triangle q hVU) (hU t) (hV t) (hW t) a b

private lemma scalar_forms_transport
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qU := q.restrictOpen U
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gU := fun t => (g t).restrictOpen U
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    ∀ (hbU : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set U) qU (gU t) C),
    ∀ (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) C),
    ∀ (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) C),
      (∀ (t : K) (a b : TensorH1Compl qU 0 0),
        scalarMetricFamilyMass q g hb t (scalarOpenH1Isometry q U a) (scalarOpenH1Isometry q U b) =
          scalarMetricFamilyMass qU gU hbU t a b ∧
        scalarMetricFamilyEnergy q g hb t (scalarOpenH1Isometry q U a) (scalarOpenH1Isometry q U
          b) =
          scalarMetricFamilyEnergy qU gU hbU t a b) →
      (∀ (t : K) (a b : TensorH1Compl qV 0 0),
        scalarMetricFamilyMass q g hb t (scalarOpenH1Isometry q V a) (scalarOpenH1Isometry q V b) =
          scalarMetricFamilyMass qV gV hbV t a b ∧
        scalarMetricFamilyEnergy q g hb t (scalarOpenH1Isometry q V a) (scalarOpenH1Isometry q V
          b) =
          scalarMetricFamilyEnergy qV gV hbV t a b) →
      (∀ (t : K) (a b : TensorH1Compl qW 0 0),
        scalarMetricFamilyMass qU gU hbU t (scalarOpenH1Isometry qU W a) (scalarOpenH1Isometry qU
          W b) =
          scalarMetricFamilyMass qW gW hbW t a b ∧
        scalarMetricFamilyEnergy qU gU hbU t (scalarOpenH1Isometry qU W a) (scalarOpenH1Isometry
          qU W b) =
          scalarMetricFamilyEnergy qW gW hbW t a b) →
      ∀ (t : K) (a b : TensorH1Compl qW 0 0),
        scalarMetricFamilyMass qV gV hbV t (J a) (J b) =
          scalarMetricFamilyMass qW gW hbW t a b ∧
        scalarMetricFamilyEnergy qV gV hbV t (J a) (J b) =
          scalarMetricFamilyEnergy qW gW hbW t a b := by
  intro _σU _σV W _σW qU qV qW gU gV gW J
    hbU hbV hbW hU hV hW t a b
  exact pairings2
    (F1 := fun x y => scalarMetricFamilyMass q g hb t x y)
    (FU1 := fun x y => scalarMetricFamilyMass qU gU hbU t x y)
    (FV1 := fun x y => scalarMetricFamilyMass qV gV hbV t x y)
    (FW1 := fun x y => scalarMetricFamilyMass qW gW hbW t x y)
    (F2 := fun x y => scalarMetricFamilyEnergy q g hb t x y)
    (FU2 := fun x y => scalarMetricFamilyEnergy qU gU hbU t x y)
    (FV2 := fun x y => scalarMetricFamilyEnergy qV gV hbV t x y)
    (FW2 := fun x y => scalarMetricFamilyEnergy qW gW hbW t x y)
    (scalar_h1_triangle q hVU) (hU t) (hV t) (hW t) a b

private structure OpenFamilyData
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) (C B KR KS : ℝ)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] : Prop where
  hbU : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) ((fun t => (g
    t).restrictOpen U) t) C
  hAU : ∀ t ∈ K, VectorConnectionBound (q.restrictOpen U) ((fun t => (g t).restrictOpen U) t) B
  hRU : ∀ t ∈ K, ∀ (x : U) (v : TangentSpace I x),
        |ricciTensor ((fun t => (g t).restrictOpen U) t) x v v| ≤ KR * ((fun t => (g
          t).restrictOpen U) t).inner x v v
  hScU : ∀ t ∈ K, ∀ x : U, |metricScalarAt ((fun t => (g t).restrictOpen U) t) x| ≤ KS
  vector : ∀ (t : K) (a b : TensorH1Compl (q.restrictOpen U) 1 0),
        vectorMetricFamilyMass q g hb hA t ((vectorOpenH1Isometry q U) a) ((vectorOpenH1Isometry q
          U) b) =
          vectorMetricFamilyMass (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU hAU t a b ∧
        vectorMetricFamilyEnergy q g hb hA t ((vectorOpenH1Isometry q U) a) ((vectorOpenH1Isometry
          q U) b) =
          vectorMetricFamilyEnergy (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU hAU t a
            b ∧
        vectorMetricFamilyRicci q g hb hA hR t ((vectorOpenH1Isometry q U) a)
          ((vectorOpenH1Isometry q U) b) =
          vectorMetricFamilyRicci (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU hAU hRU t
            a b ∧
        vectorMetricFamilyFlux q g hb hA hR t ((vectorOpenH1Isometry q U) a)
          ((vectorOpenH1Isometry q U) b) =
          vectorMetricFamilyFlux (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU hAU hRU t
            a b
  scalar : ∀ (t : K) (a b : TensorH1Compl (q.restrictOpen U) 0 0),
        scalarMetricFamilyMass q g hb t ((scalarOpenH1Isometry q U) a) ((scalarOpenH1Isometry q U)
          b) =
          scalarMetricFamilyMass (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU t a b ∧
        scalarMetricFamilyEnergy q g hb t ((scalarOpenH1Isometry q U) a) ((scalarOpenH1Isometry q
          U) b) =
          scalarMetricFamilyEnergy (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU t a b
  scalarL2 : ∀ (t : K) (u v : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U))),
        scalarL2MetricFamilyMass q g hb t ((scalarOpenL2Isometry q U) u) ((scalarOpenL2Isometry q
          U) v) =
          scalarL2MetricFamilyMass (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU t u v
  vectorL2 : ∀ L : TensorL2 1 0 (q.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 q,
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
            (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
            L (compactTangentTensorEquiv (q.restrictOpen U) X) =
              (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
        ∀ (t : K) (u v : TensorL2 1 0 (q.restrictOpen U)),
          vectorL2FamilyMass q g hb t (L u) (L v) =
            vectorL2FamilyMass (q.restrictOpen U) (fun t => (g t).restrictOpen U) hbU t u v ∧
          ‖vectorL2MetricEquiv q (g t) (hb t t.property) (L u)‖ =
            ‖vectorL2MetricEquiv (q.restrictOpen U) ((fun t => (g t).restrictOpen U) t) (hbU t
              t.property) u‖

private lemma native_open_data
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    OpenFamilyData q g K C B KR KS hb hA hR U := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  obtain ⟨hbU, hAU, hRU, hScU, hv, hs, hLs, hLv⟩ :=
    exists_native_open_family_forms q g hb hA hR hSc U
  exact ⟨hbU, hAU, hRU, hScU, hv, hs, hLs, hLv⟩

def nativeNestedFamilyFormsContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (_hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (_hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (_hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (_hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    ∃ (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) C)
      (hAV : ∀ t ∈ K, VectorConnectionBound qV (gV t) B)
      (hRV : ∀ t ∈ K, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KR * (gV t).inner x v v)
      (_ : ∀ t ∈ K, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
       (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) C)
      (hAW : ∀ t ∈ K, VectorConnectionBound qW (gW t) B)
      (hRW : ∀ t ∈ K, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KR * (gW t).inner x v v)
      (_ : ∀ t ∈ K, ∀ x : W, |metricScalarAt (gW t) x| ≤ KS),
      (∀ (t : K) (a b : TensorH1Compl qW 1 0),
        vectorMetricFamilyMass qV gV hbV hAV t (Kv a) (Kv b) =
          vectorMetricFamilyMass qW gW hbW hAW t a b ∧
        vectorMetricFamilyEnergy qV gV hbV hAV t (Kv a) (Kv b) =
          vectorMetricFamilyEnergy qW gW hbW hAW t a b ∧
        vectorMetricFamilyRicci qV gV hbV hAV hRV t (Kv a) (Kv b) =
          vectorMetricFamilyRicci qW gW hbW hAW hRW t a b ∧
        vectorMetricFamilyFlux qV gV hbV hAV hRV t (Kv a) (Kv b) =
          vectorMetricFamilyFlux qW gW hbW hAW hRW t a b) ∧
      (∀ (t : K) (a b : TensorH1Compl qW 0 0),
        scalarMetricFamilyMass qV gV hbV t (Ks a) (Ks b) =
          scalarMetricFamilyMass qW gW hbW t a b ∧
        scalarMetricFamilyEnergy qV gV hbV t (Ks a) (Ks b) =
          scalarMetricFamilyEnergy qW gW hbW t a b) ∧
      (∀ (t : K) (a b : TensorL2 1 0 qW),
        vectorL2FamilyMass qV gV hbV t (Jv a) (Jv b) =
          vectorL2FamilyMass qW gW hbW t a b) ∧
      (∀ (t : K) (a b : Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
        scalarL2MetricFamilyMass qV gV hbV t (Js a) (Js b) =
          scalarL2MetricFamilyMass qW gW hbW t a b)

/-- All actual moving family forms agree across the native nested identifications;
the required restricted bounds are derived from the original ambient bounds. -/
theorem exists_native_nested_family_forms
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedFamilyFormsContract q g hb hA hR hSc hVU := by
  unfold nativeNestedFamilyFormsContract
  intro _σU _σV W _σW qV qW gV gW Jv Js Kv Ks
  have dV := native_open_data q g hb hA hR hSc V
  have dU := native_open_data q g hb hA hR hSc U
  have dW := native_open_data (q.restrictOpen U) (fun t => (g t).restrictOpen U)
    dU.hbU dU.hAU dU.hRU dU.hScU W
  have hJs := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose_spec.1.2.2
  obtain ⟨LV, hLV, _⟩ := exists_unique_native_vector_open_extension q V
  obtain ⟨LU, hLU, _⟩ := exists_unique_native_vector_open_extension q U
  obtain ⟨LW, hLW, _⟩ := exists_unique_native_vector_open_extension (q.restrictOpen U) W
  have hJv := (exists_unique_native_nested_vector_transport q hVU).choose_spec.1.2.2.1
    LV LU LW hLV.1 hLU.1 hLW.1
  refine ⟨dV.hbU, dV.hAU, dV.hRU, dV.hScU, dW.hbU, dW.hAU, dW.hRU, dW.hScU, ?_, ?_, ?_, ?_⟩
  · exact vector_forms_transport q g hb hA hR hVU
      dU.hbU dU.hAU dU.hRU dV.hbU dV.hAU dV.hRU dW.hbU dW.hAU dW.hRU dU.vector dV.vector dW.vector
  · exact scalar_forms_transport q g hb hVU dU.hbU dV.hbU dW.hbU dU.scalar dV.scalar dW.scalar
  · intro t a b
    exact pairing_transport
      (F := fun x y => vectorL2FamilyMass q g hb t x y)
      (FU := fun x y => vectorL2FamilyMass (q.restrictOpen U)
        (fun t => (g t).restrictOpen U) dU.hbU t x y)
      (FV := fun x y => vectorL2FamilyMass qV gV dV.hbU t x y)
      (FW := fun x y => vectorL2FamilyMass qW gW dW.hbU t x y)
      hJv (fun x y => (dU.vectorL2 LU hLU.1 t x y).1)
      (fun x y => (dV.vectorL2 LV hLV.1 t x y).1) (fun x y => (dW.vectorL2 LW hLW.1 t x y).1) a b
  · intro t a b
    exact pairing_transport
      (F := fun x y => scalarL2MetricFamilyMass q g hb t x y)
      (FU := fun x y => scalarL2MetricFamilyMass (q.restrictOpen U)
        (fun t => (g t).restrictOpen U) dU.hbU t x y)
      (FV := fun x y => scalarL2MetricFamilyMass qV gV dV.hbU t x y)
      (FW := fun x y => scalarL2MetricFamilyMass qW gW dW.hbU t x y)
      hJs (dU.scalarL2 t) (dV.scalarL2 t) (dW.scalarL2 t) a b

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
