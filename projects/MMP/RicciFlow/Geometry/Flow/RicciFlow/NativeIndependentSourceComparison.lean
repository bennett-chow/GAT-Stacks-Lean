/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedSourceEvolution
import RicciFlow.Geometry.Flow.RicciFlow.NativeIndependentNestedEvolution
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeEvolutionUniqueness

/-! # Sharp comparison for independently selected native local solutions -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual five moving-metric weak and trace identities for a vector solution. -/
def HasNativeVectorWeakEvolution
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C B R : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R * (g t).inner x v v)
    (u : TensorL2 1 0 q) (a : timeL2 (TensorH1Compl q 1 0) T)
    (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q)) : Prop :=
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let j := TensorH1ComplToTensorL2 q 1 0
  ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
    p.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass q g hb hA (pt t) (a t)) ∧
    p.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux q g hb hA hR (pt t) (a t)) ∧
    p.initial = (innerSL ℝ u).comp j ∧
    (fun t => v (pt t)) =ᵐ[ν] (fun t => j (a t)) ∧
    (∀ t z, vectorL2FamilyMass q g hb t (v t) (j z) = p.toFun t z)

/-- The actual five moving-metric weak and trace identities for a scalar solution. -/
def HasNativeScalarWeakEvolution
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (a : timeL2 (TensorH1Compl q 0 0) T)
    (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))) : Prop :=
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let j := scalarH1ToL2 q
  ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
    p.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass q g hb (pt t) (a t)) ∧
    p.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy q g hb (pt t) (a t)) ∧
    p.initial = (innerSL ℝ u).comp j ∧
    (fun t => v (pt t)) =ᵐ[ν] (fun t => j (a t)) ∧
    (∀ t z, scalarL2MetricFamilyMass q g hb t (v t) (j z) = p.toFun t z)

/-- Sharp common-source comparison for any independently chosen native solutions on V and U. -/
def nativeIndependentSourceComparisonContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let q := S.family.metric c
  let qU := q.restrictOpen U
  let qV := q.restrictOpen V
  let gU := fun t => (S.family.metric (c - t)).restrictOpen U
  let gV := fun t => (S.family.metric (c - t)).restrictOpen V
  let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
  let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
  let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
  let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
  let Lv := (exists_unique_native_vector_open_extension qU W).choose
  let Ls := scalarOpenL2Isometry qU W
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  ∀ {CU BU RU CV BV RV : ℝ}, 0 ≤ RU → 0 ≤ RV →
    ∀ (hbU : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) qU ((S.family.metric t).restrictOpen U) CU)
    (hAU : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound qU ((S.family.metric t).restrictOpen U) BU)
    (hRU : ∀ t ∈ Icc (c - T) c, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor ((S.family.metric t).restrictOpen U) x v v| ≤
        RU * ((S.family.metric t).restrictOpen U).inner x v v)
    (_hScU : ∀ t ∈ Icc (c - T) c, ∀ x : U,
      |metricScalarAt ((S.family.metric t).restrictOpen U) x| ≤ RU)
    (hbV : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set V) qV ((S.family.metric t).restrictOpen V) CV)
    (hAV : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound qV ((S.family.metric t).restrictOpen V) BV)
    (hRV : ∀ t ∈ Icc (c - T) c, ∀ (x : V) (v : TangentSpace I x),
      |ricciTensor ((S.family.metric t).restrictOpen V) x v v| ≤
        RV * ((S.family.metric t).restrictOpen V).inner x v v)
    (_hScV : ∀ t ∈ Icc (c - T) c, ∀ x : V,
      |metricScalarAt ((S.family.metric t).restrictOpen V) x| ≤ RV),
  let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
  let bU := fun t ht => hbU (c - t) (rev t ht)
  let aU := fun t ht => hAU (c - t) (rev t ht)
  let rU := fun t ht => hRU (c - t) (rev t ht)
  let bV := fun t ht => hbV (c - t) (rev t ht)
  let aV := fun t ht => hAV (c - t) (rev t ht)
  let rV := fun t ht => hRV (c - t) (rev t ht)
  let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv qU (gU t) (bU t t.property)
  let N := fun t : Icc (0 : ℝ) T =>
    (VectorPhysicalNorm.exists_unique_physical_vector_norm (gU t)).choose
  ∀ (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
  let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
  let MV := (exists_unique_native_source_open_extension q V Z hZ hunit).choose_spec.1.2.choose
  let rU0 := (exists_unique_scalar_open_L2_restriction q U).choose
  let rV0 := (exists_unique_scalar_open_L2_restriction q V).choose
  ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
    ∀ (avU : timeL2 (TensorH1Compl qU 1 0) T)
      (vvU : C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
      (asU : timeL2 (TensorH1Compl qU 0 0) T)
      (vsU : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (avV : timeL2 (TensorH1Compl qV 1 0) T)
      (vvV : C(Icc (0 : ℝ) T, TensorL2 1 0 qV))
      (asV : timeL2 (TensorH1Compl qV 0 0) T)
      (vsV : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I V qV))),
    HasNativeVectorWeakEvolution qU gU hT bU aU rU (MU (rU0 k)) avU vvU →
    HasNativeScalarWeakEvolution qU gU hT bU (rU0 k) asU vsU →
    HasNativeVectorWeakEvolution qV gV hT bV aV rV (MV (rV0 k)) avV vvV →
    HasNativeScalarWeakEvolution qV gV hT bV (rV0 k) asV vsV →
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
      N t (Ft t (vvU t - Lv (Jv.symm (vvV t)))) x ≤ (vsU t - Ls (Js.symm (vsV t))) x) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU t),
      N t (Ft t (vvU t - Lv (Jv.symm (vvV t)))) x ≤ (vsU t - Ls (Js.symm (vsV t))) x) ∧
    (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU (pt r)),
      N (pt r) (TensorH1ComplToTensorL2 (gU (pt r)) 1 0
        (vectorH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
          (aU (pt r) (pt r).property)
          (avU r - vectorOpenH1Isometry qU W (Kv.symm (avV r))))) x ≤
      scalarH1ToL2 (gU (pt r))
        (scalarH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
          (asU r - scalarOpenH1Isometry qU W (Ks.symm (asV r)))) x)

private lemma vector_weak_unique
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    ∀ (u : TensorL2 1 0 q) (a₁ a₂ : timeL2 (TensorH1Compl q 1 0) T)
      (v₁ v₂ : C(Icc (0 : ℝ) T, TensorL2 1 0 q)),
      HasNativeVectorWeakEvolution q g hT hb hA hR u a₁ v₁ →
      HasNativeVectorWeakEvolution q g hT hb hA hR u a₂ v₂ →
      v₁ = v₂ ∧ a₁ = a₂ := by
  intro q g u a₁ a₂ v₁ v₂ h₁ h₂
  obtain ⟨p₁, hm₁, hd₁, hi₁, ha₁, ht₁⟩ := h₁
  obtain ⟨p₂, hm₂, hd₂, hi₂, ha₂, ht₂⟩ := h₂
  have he := native_vector_mass_trace_unique S hS hT hKR hKS hreg hb hA hR hSc
    a₁ a₂ p₁ p₂ hm₁ hm₂ hd₁ hd₂ (hi₁.trans hi₂.symm)
    v₁ v₂ v₁.continuous v₂.continuous ht₁ ht₂
  have hv : v₁ = v₂ := DFunLike.ext' he
  refine ⟨hv, ?_⟩
  apply Lp.ext
  filter_upwards [ha₁, ha₂] with t h₁t h₂t
  apply vectorH1ToTensorL2_injective q
  exact h₁t.symm.trans ((congrArg (fun f => f (projIcc 0 T hT.le t)) hv).trans h₂t)

private lemma scalar_weak_unique
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (a₁ a₂ : timeL2 (TensorH1Compl q 0 0) T)
      (v₁ v₂ : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      HasNativeScalarWeakEvolution q g hT hb u a₁ v₁ →
      HasNativeScalarWeakEvolution q g hT hb u a₂ v₂ →
      v₁ = v₂ ∧ a₁ = a₂ := by
  intro q g u a₁ a₂ v₁ v₂ h₁ h₂
  obtain ⟨p₁, hm₁, hd₁, hi₁, ha₁, ht₁⟩ := h₁
  obtain ⟨p₂, hm₂, hd₂, hi₂, ha₂, ht₂⟩ := h₂
  have he := native_reversed_scalar_mass_trace_unique S hS hT hKS hreg hb hSc
    a₁ a₂ p₁ p₂ hm₁ hm₂ hd₁ hd₂ (hi₁.trans hi₂.symm)
    v₁ v₂ v₁.continuous v₂.continuous ht₁ ht₂
  have hv : v₁ = v₂ := DFunLike.ext' he
  refine ⟨hv, ?_⟩
  apply Lp.ext
  filter_upwards [ha₁, ha₂] with t h₁t h₂t
  apply scalarH1ToL2_injective q
  exact h₁t.symm.trans ((congrArg (fun f => f (projIcc 0 T hT.le t)) hv).trans h₂t)

omit [I.Boundaryless] in
private lemma extension_eq
    (q : SmoothRiemannianMetric I M) (W : TopologicalSpace.Opens M)
    [SigmaCompactSpace W]
    (A B : TensorL2 1 0 (q.restrictOpen W) →ₗᵢ[ℝ] TensorL2 1 0 q)
    (hA : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField W X.val x) ∧
        A (compactTangentTensorEquiv (q.restrictOpen W) X) =
          (compactTangentTensorEquiv q Y : TensorL2 1 0 q))
    (hB : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField W X.val x) ∧
        B (compactTangentTensorEquiv (q.restrictOpen W) X) =
          (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) : A = B := by
  apply LinearIsometry.ext
  have he : (A : TensorL2 1 0 (q.restrictOpen W) → TensorL2 1 0 q) = B :=
    (denseRange_compactTangentTensorL2 (q.restrictOpen W)).equalizer
      A.continuous B.continuous (by
        funext X
        obtain ⟨Y, hY, hAY⟩ := hA X
        obtain ⟨Z, hZ, hBZ⟩ := hB X
        have hy : Y = Z := by
          apply Subtype.ext
          apply ContMDiffSection.ext
          intro x
          exact (hY x).trans (hZ x).symm
        exact hAY.trans (by simpa only [hy, Function.comp_apply] using hBZ.symm))
  intro u
  exact congrFun he u

omit [I.Boundaryless] in
private lemma physical_norm_eq
    (q : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ a : SmoothCcTensor q 1 0,
      N (a : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
        (fun x => Real.sqrt (q.inner x (reconstructVectorField q a x)
          (reconstructVectorField q a x)))) :
    N = (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose := by
  have hc := (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose_spec.1
  apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous hc.1.continuous
  funext a
  apply Lp.ext
  exact (hcore a).trans (hc.2.1 a).symm

private lemma native_weak_of_relative
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C B KR KS : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let qU := q.restrictOpen U
    let gU := fun t => (g t).restrictOpen U
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let Jv := vectorOpenH1Isometry q U
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Js := scalarOpenH1Isometry q U
    let Ls := scalarOpenL2Isometry q U
    ∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
    ∀ (uv : TensorL2 1 0 qU) (av : timeL2 (TensorH1Compl qU 1 0) T)
      (vv : C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
      (pv : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
      (as' : timeL2 (TensorH1Compl qU 0 0) T)
      (vs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (ps : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T),
      ((∀ᵐ t ∂ν, ∀ z, pv.toFun t z = vectorMetricFamilyMass q g hb hA (pt t) (Jv (av t)) (Jv z)) ∧
      (∀ᵐ t ∂ν, ∀ z, pv.deriv t z = vectorMetricFamilyFlux q g hb hA hR (pt t) (Jv (av t)) (Jv z)) ∧
      (∀ z, pv.initial z = ⟪L uv, jv (Jv z)⟫_ℝ) ∧
      (fun t => vv (pt t)) =ᵐ[ν] (fun t => jvU (av t)) ∧
      (∀ t z, vectorL2FamilyMass q g hb t (L (vv t)) (jv (Jv z)) = pv.toFun t z)) →
      ((∀ᵐ t ∂ν, ∀ z, ps.toFun t z = scalarMetricFamilyMass q g hb (pt t) (Js (as' t)) (Js z)) ∧
      (∀ᵐ t ∂ν, ∀ z, ps.deriv t z = -scalarMetricFamilyEnergy q g hb (pt t) (Js (as' t)) (Js z)) ∧
      (∀ z, ps.initial z = ⟪Ls us, js (Js z)⟫_ℝ) ∧
      (fun t => vs (pt t)) =ᵐ[ν] (fun t => jsU (as' t)) ∧
      (∀ t z, scalarL2MetricFamilyMass q g hb t (Ls (vs t)) (js (Js z)) = ps.toFun t z)) →
    ∃ (hbU : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set U) qU (gU t) C)
      (hAU : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qU (gU t) B)
      (hRU : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : U) (v : TangentSpace I x),
        |ricciTensor (gU t) x v v| ≤ KR * (gU t).inner x v v),
      HasNativeVectorWeakEvolution qU gU hT hbU hAU hRU uv av vv ∧
      HasNativeScalarWeakEvolution qU gU hT hbU us as' vs := by
  intro _σ qU gU ν pt jv jvU Jv js jsU Js Ls L hL uv av vv pv us as' vs ps hv hs
  obtain ⟨hbU, hAU, hRU, _hScU, hvI, hsI⟩ :=
    exists_native_open_intrinsic_equations q g hT hb hA hR hSc U
  exact ⟨hbU, hAU, hRU, ⟨pv, hvI L hL uv av vv pv hv⟩, ⟨ps, hsI us as' vs ps hs⟩⟩

private def vectorPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (_U : TopologicalSpace.Opens M) :=
    let q := S.family.metric c
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    fun
    (Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
    (Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T) =>
∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
  ‖Qv u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
  p.toFun =ᵐ[ν] (fun t => mv (pt t) (Qv u t)) ∧
  p.deriv =ᵐ[ν] (fun t => fv (pt t) (Qv u t)) ∧
  p.initial = (innerSL ℝ u).comp jv ∧
  (fun t => (Pv u) (pt t)) =ᵐ[ν] (fun t => jv (Qv u t)) ∧
  (∀ t z, vectorL2FamilyMass q g hbRev t ((Pv u) t) (jv z) = p.toFun t z) ∧
  (Pv u) ⟨0, le_rfl, hT.le⟩ = u ∧
  Integrable (fun t => ev (pt t) (Qv u t) (Qv u t)) ν ∧
  (∀ t : Icc (0 : ℝ) T,
      ‖Ft t ((Pv u) t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (Qv u r) (Qv u r)) ≤
        ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))

private def smallVectorPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let Jv := vectorOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    fun
    (Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q)
    (PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
    (QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T) =>
∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 qU,
  ‖QvU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
∃ p : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T,
  (∀ᵐ t ∂ν, ∀ z, p.toFun t z = mv (pt t) (Jv (QvU u t)) (Jv z)) ∧
  (∀ᵐ t ∂ν, ∀ z, p.deriv t z = fv (pt t) (Jv (QvU u t)) (Jv z)) ∧
  (∀ z, p.initial z = ⟪Lv u, jv (Jv z)⟫_ℝ) ∧
  (fun t => (PvU u) (pt t)) =ᵐ[ν] (fun t => jvU (QvU u t)) ∧
  (∀ t z, vectorL2FamilyMass q g hbRev t (Lv ((PvU u) t)) (jv (Jv z)) = p.toFun t z) ∧
  (PvU u) ⟨0, le_rfl, hT.le⟩ = u ∧
  Integrable (fun t => ev (pt t) (Jv (QvU u t)) (Jv (QvU u t))) ν ∧
  (∀ t : Icc (0 : ℝ) T,
    ‖Ft t (Lv ((PvU u) t))‖ ^ 2 +
        2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (Jv (QvU u r)) (Jv (QvU u r))) ≤
      ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))

private def largeScalarPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (_hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (_hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let js := scalarH1ToL2 q
    let _jsU := scalarH1ToL2 qU
    let _Ls := scalarOpenL2Isometry q U
    let smass := scalarL2MetricFamilyMass q g hbRev
    let _Js := scalarOpenH1Isometry q U
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    fun
      (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (_PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (_QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T) =>
(∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    ‖Qs u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
  ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
    p.toFun =ᵐ[ν] (fun t => ms (pt t) (Qs u t)) ∧
    p.deriv =ᵐ[ν] (fun t => -es (pt t) (Qs u t)) ∧
    p.initial = (innerSL ℝ u).comp js ∧
    (fun t => (Ps u) (pt t)) =ᵐ[ν] (fun t => js (Qs u t)) ∧
    (∀ t z, smass t ((Ps u) t) (js z) = p.toFun t z) ∧
    (Ps u) ⟨0, le_rfl, hT.le⟩ = u ∧
    Integrable (fun t => es (pt t) (Qs u t) (Qs u t)) ν ∧
    (∀ t : Icc (0 : ℝ) T,
        smass t ((Ps u) t) ((Ps u) t) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (Qs u r) (Qs u r)) ≤
          ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))))

private def smallScalarPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (_hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (_hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Ls := scalarOpenL2Isometry q U
    let smass := scalarL2MetricFamilyMass q g hbRev
    let Js := scalarOpenH1Isometry q U
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    fun
      (_Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (_Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T) =>
(∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
    ‖QsU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
  ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
    (∀ᵐ t ∂ν, ∀ z, p.toFun t z = ms (pt t) (Js (QsU u t)) (Js z)) ∧
    (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -es (pt t) (Js (QsU u t)) (Js z)) ∧
    (∀ z, p.initial z = ⟪Ls u, js (Js z)⟫_ℝ) ∧
    (fun t => (PsU u) (pt t)) =ᵐ[ν] (fun t => jsU (QsU u t)) ∧
    (∀ t z, smass t (Ls ((PsU u) t)) (js (Js z)) = p.toFun t z) ∧
    (PsU u) ⟨0, le_rfl, hT.le⟩ = u ∧
    Integrable (fun t => es (pt t) (Js (QsU u t)) (Js (QsU u t))) ν ∧
    (∀ t : Icc (0 : ℝ) T,
      smass t (Ls ((PsU u) t)) (Ls ((PsU u) t)) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (Js (QsU u r)) (Js (QsU u r))) ≤
        ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
    ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PsU u) t x) ∧
      (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jsU (QsU u t) x)))

private def scalarPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (_hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (_hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Ls := scalarOpenL2Isometry q U
    let smass := scalarL2MetricFamilyMass q g hbRev
    let Js := scalarOpenH1Isometry q U
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    fun
      (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T) =>
(∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    ‖Qs u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
  ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
    p.toFun =ᵐ[ν] (fun t => ms (pt t) (Qs u t)) ∧
    p.deriv =ᵐ[ν] (fun t => -es (pt t) (Qs u t)) ∧
    p.initial = (innerSL ℝ u).comp js ∧
    (fun t => (Ps u) (pt t)) =ᵐ[ν] (fun t => js (Qs u t)) ∧
    (∀ t z, smass t ((Ps u) t) (js z) = p.toFun t z) ∧
    (Ps u) ⟨0, le_rfl, hT.le⟩ = u ∧
    Integrable (fun t => es (pt t) (Qs u t) (Qs u t)) ν ∧
    (∀ t : Icc (0 : ℝ) T,
        smass t ((Ps u) t) ((Ps u) t) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (Qs u r) (Qs u r)) ≤
          ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))) ∧
(∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
    ‖QsU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
  ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
    (∀ᵐ t ∂ν, ∀ z, p.toFun t z = ms (pt t) (Js (QsU u t)) (Js z)) ∧
    (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -es (pt t) (Js (QsU u t)) (Js z)) ∧
    (∀ z, p.initial z = ⟪Ls u, js (Js z)⟫_ℝ) ∧
    (fun t => (PsU u) (pt t)) =ᵐ[ν] (fun t => jsU (QsU u t)) ∧
    (∀ t z, smass t (Ls ((PsU u) t)) (js (Js z)) = p.toFun t z) ∧
    (PsU u) ⟨0, le_rfl, hT.le⟩ = u ∧
    Integrable (fun t => es (pt t) (Js (QsU u t)) (Js (QsU u t))) ν ∧
    (∀ t : Icc (0 : ℝ) T,
      smass t (Ls ((PsU u) t)) (Ls ((PsU u) t)) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (Js (QsU u r)) (Js (QsU u r))) ≤
        ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
    ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PsU u) t x) ∧
      (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jsU (QsU u t) x))) ∧
(∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
  (∀ᵐ t ∂ν, ∀ z,
    w.toFun t (Js z) = ms (pt t) (Qs u t - Js (QsU v t)) (Js z)) ∧
  (∀ᵐ t ∂ν, ∀ z,
    w.deriv t (Js z) = -es (pt t) (Qs u t - Js (QsU v t)) (Js z)) ∧
  (∀ y, w.initial y =
    ⟪u - Ls v, js (Js (Js.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
  (∀ t z, smass t ((Ps u) t - Ls ((PsU v) t)) (js (Js z)) = w.toFun t (Js z)) ∧
  (Ps u) ⟨0, le_rfl, hT.le⟩ = u ∧
  (PsU v) ⟨0, le_rfl, hT.le⟩ = v ∧
  (fun t => (Ps u) (pt t)) =ᵐ[ν] (fun t => js (Qs u t)) ∧
  (fun t => (PsU v) (pt t)) =ᵐ[ν] (fun t => jsU (QsU v t)) ∧
  ((∀ z, ⟪u - Ls v, js (Js z)⟫_ℝ = 0) → w.initial = 0)) ∧
(∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
  (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
  (∀ t : Icc (0 : ℝ) T,
    ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ Ls ((PsU v) t) x ∧ Ls ((PsU v) t) x ≤ (Ps (Ls v)) t x) ∧
  (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
    0 ≤ scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ∧
    scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ≤
      scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
          (Qs (Ls v) r)) x)) ∧
∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
  (v : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
  (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
  (∀ᵐ x ∂riemannianVolumeMeasure I M q, Ls v x ≤ u x) →
  (∀ t : Icc (0 : ℝ) T,
    ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ Ls ((PsU v) t) x ∧ Ls ((PsU v) t) x ≤ (Ps u) t x) ∧
  (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
    0 ≤ scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ∧
    scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ≤
      scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
          (Qs u r)) x)

private def comparedNestedStatement {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let gf := S.family.metric
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let _js := scalarH1ToL2 q
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let _jsU := scalarH1ToL2 qU
    let Ls := scalarOpenL2Isometry q U
    let _ev := vectorMetricFamilyEnergy q g hbRev hARev
    let _smass := scalarL2MetricFamilyMass q g hbRev
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let _mv := vectorMetricFamilyMass q g hbRev hARev
    let _fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let _ms := scalarMetricFamilyMass q g hbRev
    let _es := scalarMetricFamilyEnergy q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∃ Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
          ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
            ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
              ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
                ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
                  ∃ PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                    ∃ QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                        timeL2 (TensorH1Compl qU 0 0) T,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          Lv (compactTangentTensorEquiv qU X) = (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) ∧
      (∀ z, jv (Jv z) = Lv (jvU z)) ∧
    vectorPacket S hT hb hA hR U Pv Qv ∧
    smallVectorPacket S hT hb hA hR U Lv PvU QvU ∧
    scalarPacket S hT hb hA hR U Ps Qs PsU QsU ∧
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) ∧
    ∀ (uv : TensorL2 1 0 q) (uvU : TensorL2 1 0 qU)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (usU : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, N tc uv x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ usU x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, Ls usU x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N tc (uv - Lv uvU) x ≤ (us - Ls usU) x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvU uvU) t))) x ≤
          ((Ps us) t - Ls ((PsU usU) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvU uvU) t))) x ≤
          ((Ps us) t - Ls ((PsU usU) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv uv r - Jv (QvU uvU r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs us r - Js (QsU usU r))) x)

private lemma native_compared_nested_contract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (U : TopologicalSpace.Opens M) :
    comparedNestedStatement S hT hb hA hR U := by
  unfold comparedNestedStatement
  apply exists_native_compared_nested_evolutions (E := E) (I := I) (M := M) (D := D)
    S hS hT hKR hKD hb hA hR hSc U


private lemma extract_native_weak_data
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B R : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R)
    (W : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let q := S.family.metric c
    let qW := q.restrictOpen W
    let g := fun t => S.family.metric (c - t)
    let gW := fun t => (g t).restrictOpen W
    let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let b := fun t ht => hb (c - t) (rev t ht)
    let a := fun t ht => hA (c - t) (rev t ht)
    let r := fun t ht => hR (c - t) (rev t ht)
    ∀ (L : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 q)
      (Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T)
      (PvW : TensorL2 1 0 qW →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qW))
      (QvW : TensorL2 1 0 qW →L[ℝ] timeL2 (TensorH1Compl qW 1 0) T)
      (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (PsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)))
      (QsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ] timeL2 (TensorH1Compl qW 0 0) T),
    (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField W X.val x) ∧
        L (compactTangentTensorEquiv qW X) = (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
    vectorPacket S hT hb hA hR W Pv Qv →
    smallVectorPacket S hT hb hA hR W L PvW QvW →
    largeScalarPacket S hT hb hA hR W Ps Qs PsW QsW →
    smallScalarPacket S hT hb hA hR W Ps Qs PsW QsW →
    ∀ (uv : TensorL2 1 0 q) (uvW : TensorL2 1 0 qW)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (usW : Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
    ∃ (bW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) C)
      (aW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) B)
      (rW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ R * (gW t).inner x v v),
      HasNativeVectorWeakEvolution q g hT b a r uv (Qv uv) (Pv uv) ∧
      HasNativeScalarWeakEvolution q g hT b us (Qs us) (Ps us) ∧
      HasNativeVectorWeakEvolution qW gW hT bW aW rW uvW (QvW uvW) (PvW uvW) ∧
      HasNativeScalarWeakEvolution qW gW hT bW usW (QsW usW) (PsW usW) := by
  intro _σ q qW g gW rev b a r L Pv Qv PvW QvW Ps Qs PsW QsW hL hvec hvecW hscalarU hscalarW
    uv uvW us usW
  obtain ⟨_Av, _hAv, hvpacket⟩ := hvec
  obtain ⟨_AvW, _hAvW, hvpacketW⟩ := hvecW
  obtain ⟨_As, _hAs, hspacket⟩ := hscalarU
  obtain ⟨_AsW, _hAsW, hspacketW⟩ := hscalarW
  obtain ⟨_hvbd, pv, hvm, hvd, hvi, hva, hvt, _hvrest⟩ := hvpacket uv
  obtain ⟨_hsbd, ps, hsm, hsd, hsi, hsa, hst, _hsrest⟩ := hspacket us
  obtain ⟨_hvWbd, pvW, hvmW, hvdW, hviW, hvaW, hvtW, _hvWrest⟩ := hvpacketW uvW
  obtain ⟨_hsWbd, psW, hsmW, hsdW, hsiW, hsaW, hstW, _hsWrest⟩ := hspacketW usW
  obtain ⟨bW, aW, rW, hvW, hsW⟩ :=
    native_weak_of_relative q g hT b a r (fun t ht => hSc (c - t) (rev t ht)) W L hL
      uvW (QvW uvW) (PvW uvW) pvW usW (QsW usW) (PsW usW) psW
      ⟨hvmW, hvdW, hviW, hvaW, hvtW⟩ ⟨hsmW, hsdW, hsiW, hsaW, hstW⟩
  exact ⟨bW, aW, rW, ⟨pv, hvm, hvd, hvi, hva, hvt⟩,
    ⟨ps, hsm, hsd, hsi, hsa, hst⟩, hvW, hsW⟩

private lemma nested_initial_data
    (q : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qU := q.restrictOpen U
    let qW := qU.restrictOpen W
    let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
    let MW := (exists_unique_native_nested_weighted_source q hVU Z hZ hunit).choose
    let RU := (exists_unique_scalar_open_L2_restriction q U).choose
    let RW := (exists_unique_scalar_open_L2_restriction qU W).choose
    let Ls := scalarOpenL2Isometry qU W
    ∀ (Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
          (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
          Lv (compactTangentTensorEquiv qW X) =
            (compactTangentTensorEquiv qU Y : TensorL2 1 0 qU)) →
    ∀ (N : TensorL2 1 0 qU → Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
      LipschitzWith 1 N →
      (∀ a : SmoothCcTensor qU 1 0,
        N (a : TensorL2 1 0 qU) =ᵐ[riemannianVolumeMeasure I U qU]
          (fun x => Real.sqrt (qU.inner x (reconstructVectorField qU a x)
            (reconstructVectorField qU a x)))) →
    ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (MU (RU k)) x ≤ RU k x) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I W qW, 0 ≤ RW (RU k) x) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls (RW (RU k)) x ≤ RU k x) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N (MU (RU k) - Lv (MW (RW (RU k)))) x ≤ (RU k - Ls (RW (RU k))) x) := by
  intro _σU _σV W _σW qU qW MU MW RU RW Ls Lv hLv N hN hNc k hk
  have hRU := (exists_unique_scalar_open_L2_restriction q U).choose_spec.1
  have hkU := (hRU.2.2.2.2.2 k hk).1
  have hRW := (exists_unique_scalar_open_L2_restriction qU W).choose_spec.1
  have hr := hRW.2.2.2.2.2 (RU k) hkU
  have sourceU := exists_unique_native_source_open_extension q U Z hZ hunit
  have hMU := sourceU.choose_spec.1.2.choose_spec.1.1
  have hb := hMU.2.2 N hN hNc
  have nested := exists_unique_native_nested_weighted_source q hVU Z hZ hunit
  have hMW := nested.choose_spec.1
  let LW := (exists_unique_native_vector_open_extension qU W).choose
  have hLW := (exists_unique_native_vector_open_extension qU W).choose_spec.1.1
  have heq : Lv = LW := extension_eq qU W Lv LW hLv hLW
  have hext (u : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) :
      Lv (MW u) = MU (Ls u) := by
    rw [heq]
    exact hMW.2.2.1 u
  have hle : ∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls (RW (RU k)) x ≤ RU k x :=
    hr.2.mono (fun _ hx => hx.2)
  refine ⟨?_, hr.1, hle, ?_⟩
  · have hu : ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (MU (RU k)) x ≤ |RU k x| :=
      hb.1 (RU k)
    filter_upwards [hu, hkU] with x hx hn
    exact hx.trans_eq (abs_of_nonneg hn)
  · have hd := hb.2.2 (RU k) (Ls (RW (RU k))) hle
    filter_upwards [hd, Lp.coeFn_sub (RU k) (Ls (RW (RU k)))] with x hx hs
    rw [hext, hs, Pi.sub_apply]
    exact hx

private def nativeNestedSource
    (q : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1) :=
  (exists_unique_native_nested_weighted_source q hVU Z hZ hunit).choose


private def nativeSourcePairContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let SU := solutionOnRestrictOpen S U
  let q := S.family.metric c
  let qU := SU.family.metric c
  let qW := qU.restrictOpen W
  let gU := fun t => SU.family.metric (c - t)
  let gW := fun t => (gU t).restrictOpen W
  let Lv := (exists_unique_native_vector_open_extension qU W).choose
  let Ls := scalarOpenL2Isometry qU W
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  ∀ {CU BU RU : ℝ}, 0 ≤ RU →
    ∀ (hbU : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) qU (SU.family.metric t) CU)
    (hAU : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound qU (SU.family.metric t) BU)
    (hRU : ∀ t ∈ Icc (c - T) c, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (SU.family.metric t) x v v| ≤
        RU * (SU.family.metric t).inner x v v)
    (_hScU : ∀ t ∈ Icc (c - T) c, ∀ x : U,
      |metricScalarAt (SU.family.metric t) x| ≤ RU),
  let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
  let bU := fun t ht => hbU (c - t) (rev t ht)
  let aU := fun t ht => hAU (c - t) (rev t ht)
  let rU := fun t ht => hRU (c - t) (rev t ht)
  let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv qU (gU t) (bU t t.property)
  let N := fun t : Icc (0 : ℝ) T =>
    (VectorPhysicalNorm.exists_unique_physical_vector_norm (gU t)).choose
  ∀ (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
  let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
  let MW := nativeNestedSource q hVU Z hZ hunit
  let rU0 := (exists_unique_scalar_open_L2_restriction q U).choose
  let rW0 := (exists_unique_scalar_open_L2_restriction qU W).choose
  ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
    ∃ (bW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CU)
      (aW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BU)
      (rW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ RU * (gW t).inner x v v),
    ∃ (avU : timeL2 (TensorH1Compl qU 1 0) T)
      (vvU : C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
      (asU : timeL2 (TensorH1Compl qU 0 0) T)
      (vsU : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (avW : timeL2 (TensorH1Compl qW 1 0) T)
      (vvW : C(Icc (0 : ℝ) T, TensorL2 1 0 qW))
      (asW : timeL2 (TensorH1Compl qW 0 0) T)
      (vsW : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW))),
    HasNativeVectorWeakEvolution qU gU hT bU aU rU (MU (rU0 k)) avU vvU ∧
    HasNativeScalarWeakEvolution qU gU hT bU (rU0 k) asU vsU ∧
    HasNativeVectorWeakEvolution qW gW hT bW aW rW (MW (rW0 (rU0 k))) avW vvW ∧
    HasNativeScalarWeakEvolution qW gW hT bW (rW0 (rU0 k)) asW vsW ∧
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
      N t (Ft t (vvU t - Lv (vvW t))) x ≤ (vsU t - Ls (vsW t)) x) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU t),
      N t (Ft t (vvU t - Lv (vvW t))) x ≤ (vsU t - Ls (vsW t)) x) ∧
    (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU (pt r)),
      N (pt r) (TensorH1ComplToTensorL2 (gU (pt r)) 1 0
        (vectorH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
          (aU (pt r) (pt r).property)
          (avU r - vectorOpenH1Isometry qU W (avW r)))) x ≤
      scalarH1ToL2 (gU (pt r))
        (scalarH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
          (asU r - scalarOpenH1Isometry qU W (asW r))) x)

private lemma ae_comparison_congr {X A B A' C' : Type*}
    [MeasurableSpace X] [Sub A] {μ : Measure X}
    {N₁ N₂ : A' → C'} {L₁ L₂ : B → A}
    (ev : C' → X → ℝ) (F : A → A') (u : A) (w : B) (k : X → ℝ)
    (hN : N₁ = N₂) (hL : L₁ = L₂)
    (h : ∀ᵐ x ∂μ, ev (N₁ (F (u - L₁ w))) x ≤ k x) :
    ∀ᵐ x ∂μ, ev (N₂ (F (u - L₂ w))) x ≤ k x := by
  cases hN
  cases hL
  exact h

private lemma ae_norm_congr {X A C' : Type*} [MeasurableSpace X] {μ : Measure X}
    {N₁ N₂ : A → C'} (ev : C' → X → ℝ) (u : A) (k : X → ℝ)
    (hN : N₁ = N₂) (h : ∀ᵐ x ∂μ, ev (N₁ u) x ≤ k x) :
    ∀ᵐ x ∂μ, ev (N₂ u) x ≤ k x := by
  cases hN
  exact h

private lemma native_source_pair
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeSourcePairContract (c := c) S hT hVU := by
  classical
  unfold nativeSourcePairContract
  intro _σU _σV W _σW SU q qU qW gU gW Lv Ls ν pt
    CU BU RU hRU0 hbU hAU hRU hScU rev bU aU rU Ft N
    Z hZ hunit MU MW rU0 rW0 k hk
  let uvU := MU (rU0 k)
  let uvW : TensorL2 1 0 qW := MW (rW0 (rU0 k))
  let usU := rU0 k
  let usW := rW0 (rU0 k)
  obtain ⟨L, Pv, Qv, PvW, QvW, Ps, Qs, PsW, QsW,
    hL, _hj, hvec, hvecW, hscalar, Nf, hNf, hgeneral⟩ :=
    native_compared_nested_contract SU (isSolutionOn_restrictOpen S hS U)
      hT hRU0 hKD hbU hAU hRU hScU W
  have hLeq : L = Lv := extension_eq qU W L Lv hL
    (exists_unique_native_vector_open_extension qU W).choose_spec.1.1
  have hNeq (t : Icc (0 : ℝ) T) :
      Nf ⟨c - t, rev t t.property⟩ = N t :=
    physical_norm_eq (gU t) _ (hNf ⟨c - t, rev t t.property⟩).1
      (hNf ⟨c - t, rev t t.property⟩).2
  obtain ⟨bW, aW, rW, hvU, hsU, hvW, hsW⟩ :=
    extract_native_weak_data (solutionOnRestrictOpen S U) hT hbU hAU hRU hScU W
      L Pv Qv PvW QvW Ps Qs PsW QsW hL hvec hvecW hscalar.1 hscalar.2.1 uvU uvW usU usW
  let tc : Icc (c - T) c := ⟨c, sub_le_self c hT.le, le_rfl⟩
  have hi := nested_initial_data q hVU Z hZ hunit L hL (Nf tc)
    (hNf tc).1 (hNf tc).2 k hk
  have hh := hgeneral uvU uvW usU usW hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  refine ⟨bW, aW, rW, Qv uvU, Pv uvU, Qs usU, Ps usU,
    QvW uvW, PvW uvW, QsW usW, PsW usW,
    hvU, hsU, hvW, hsW, ?_, ?_, ?_⟩
  · intro t
    exact ae_comparison_congr (fun z x => z x) (Ft t) ((Pv uvU) t) ((PvW uvW) t)
      ((Ps usU) t - Ls ((PsW usW) t)) (hNeq t)
      (congrArg (fun F => fun x => F x) hLeq) (hh.1 t)
  · intro t
    exact ae_comparison_congr (fun z x => z x) (Ft t) ((Pv uvU) t) ((PvW uvW) t)
      ((Ps usU) t - Ls ((PsW usW) t)) (hNeq t)
      (congrArg (fun F => fun x => F x) hLeq) (hh.2.1 t)
  · filter_upwards [hh.2.2] with r hr
    exact ae_norm_congr (fun z x => z x) _ _ (hNeq (pt r)) hr

private lemma comparison_congr_four {A B C D : Type*} (P : A → B → C → D → Prop)
    {a a' : A} {b b' : B} {c c' : C} {d d' : D}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (h : P a' b' c' d') : P a b c d := by
  subst a b c d
  exact h

private lemma transport_comparisons
    {A B C D A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Type*}
    [NormedAddCommGroup A₁]
    [NormedAddCommGroup B₁]
    {ι : Type*} {T : ℝ}
    (P R : ι → A → B → C → D → Prop)
    (Q : ℝ → A₁ → B₁ → C₁ → D₁ → Prop)
    {vU vF : ι → A} {sU sF : ι → B} {vV : ι → A₂} {sV : ι → B₂}
    {vW : ι → C} {sW : ι → D} (Jv : A₂ → C) (Js : B₂ → D)
    {aU aF : timeL2 A₁ T} {bU bF : timeL2 B₁ T}
    {aV : ℝ → C₂} {bV : ℝ → D₂} {aW : ℝ → C₁} {bW : ℝ → D₁}
    (Kv : C₂ → C₁) (Ks : D₂ → D₁)
    (ev : vU = vF) (es : sU = sF) (ea : aU = aF) (eb : bU = bF)
    (hv : ∀ t, Jv (vV t) = vW t) (hs : ∀ t, Js (sV t) = sW t)
    (ha : ∀ᵐ r ∂timeMeasure T, Kv (aV r) = aW r)
    (hb : ∀ᵐ r ∂timeMeasure T, Ks (bV r) = bW r)
    (h : (∀ t, P t (vF t) (sF t) (vW t) (sW t)) ∧
      (∀ t, R t (vF t) (sF t) (vW t) (sW t)) ∧
      (∀ᵐ r ∂timeMeasure T, Q r (aF r) (bF r) (aW r) (bW r))) :
    (∀ t, P t (vU t) (sU t) (Jv (vV t)) (Js (sV t))) ∧
      (∀ t, R t (vU t) (sU t) (Jv (vV t)) (Js (sV t))) ∧
      (∀ᵐ r ∂timeMeasure T, Q r (aU r) (bU r) (Kv (aV r)) (Ks (bV r))) := by
  subst vU sU aU bU
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · exact comparison_congr_four (P t) rfl rfl (hv t) (hs t) (h.1 t)
  · exact comparison_congr_four (R t) rfl rfl (hv t) (hs t) (h.2.1 t)
  · filter_upwards [h.2.2, ha, hb] with r hr har hbr
    exact comparison_congr_four (Q r) rfl rfl har hbr hr

set_option maxHeartbeats 600000 in
-- Restricted tensor-bundle conversions need a finite local elaboration budget.
private lemma identify_nested_vector
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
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
    let _Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let _Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let _pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
    ∀ (uW : TensorL2 1 0 qW) (aW : timeL2 (TensorH1Compl qW 1 0) T)
      (vW : C(Icc (0 : ℝ) T, TensorL2 1 0 qW))
      (aV : timeL2 (TensorH1Compl qV 1 0) T)
      (vV : C(Icc (0 : ℝ) T, TensorL2 1 0 qV)),
      HasNativeVectorWeakEvolution qW gW hT hbW hAW hRW uW aW vW →
      HasNativeVectorWeakEvolution qV gV hT hbV hAV hRV (Jv uW) aV vV →
      (∀ t, Jv.symm (vV t) = vW t) ∧ (∀ᵐ r ∂ν, Kv.symm (aV r) = aW r) := by
  intro q g _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt
    CV BV RV CW BW RW KS hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
    uW aW vW aV vV hW hV
  have hc := (native_independent_nested_evolution_coherence S hS hT hreg hVU).2
    hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  obtain ⟨pW, hmW, hdW, hiW, haW, htW⟩ := hW
  obtain ⟨pV, hmV, hdV, hiV, haV, htV⟩ := hV
  have he := hc.1 uW aW vW pW hmW hdW hiW haW htW
    aV vV pV hmV hdV hiV haV htV
  refine ⟨?_, ?_⟩
  · intro t
    rw [he.1 t, Jv.symm_apply_apply]
  · rw [he.2]
    filter_upwards [Kv.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL aW]
      with r hr
    exact (congrArg Kv.symm hr).trans (Kv.symm_apply_apply _)

set_option maxHeartbeats 600000 in
-- Restricted tensor-bundle conversions need a finite local elaboration budget.
private lemma identify_nested_scalar
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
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
    let _Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let _Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let _pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (_hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (_hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (_hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (_hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
    ∀ (uW : Lp ℝ 2 (riemannianVolumeMeasure I W qW))
      (aW : timeL2 (TensorH1Compl qW 0 0) T)
      (vW : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)))
      (aV : timeL2 (TensorH1Compl qV 0 0) T)
      (vV : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I V qV))),
      HasNativeScalarWeakEvolution qW gW hT hbW uW aW vW →
      HasNativeScalarWeakEvolution qV gV hT hbV (Js uW) aV vV →
      (∀ t, Js.symm (vV t) = vW t) ∧ (∀ᵐ r ∂ν, Ks.symm (aV r) = aW r) := by
  intro q g _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt
    CV BV RV CW BW RW KS hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
    uW aW vW aV vV hW hV
  have hc := (native_independent_nested_evolution_coherence S hS hT hreg hVU).2
    hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  obtain ⟨pW, hmW, hdW, hiW, haW, htW⟩ := hW
  obtain ⟨pV, hmV, hdV, hiV, haV, htV⟩ := hV
  have he := hc.2 uW aW vW pW hmW hdW hiW haW htW
    aV vV pV hmV hdV hiV haV htV
  refine ⟨?_, ?_⟩
  · intro t
    rw [he.1 t, Js.symm_apply_apply]
  · rw [he.2]
    filter_upwards [Ks.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL aW]
      with r hr
    exact (congrArg Ks.symm hr).trans (Ks.symm_apply_apply _)

set_option maxHeartbeats 600000 in
-- Converts the independently restricted tensor bundles in the complete native contract.
/-- The sharp common-source estimate is independent of the choice of local weak evolutions. -/
theorem native_independent_source_comparison
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeIndependentSourceComparisonContract (c := c) S hT hVU := by
  classical
  unfold nativeIndependentSourceComparisonContract
  intro _σU _σV W _σW q qU qV gU gV Jv Js Kv Ks Lv Ls ν pt
    CU BU RU CV BV RV hRU0 hRV0 hbU hAU hRU hScU hbV hAV hRV hScV
    rev bU aU rU bV aV rV Ft N Z hZ hunit MU MV rU0 rV0 k hk
    avU vvU asU vsU avV vvV asV vsV hvU hsU hvV hsV
  let _qW := qU.restrictOpen W
  let _gW := fun t => (gU t).restrictOpen W
  let MW := nativeNestedSource q hVU Z hZ hunit
  let rW0 := (exists_unique_scalar_open_L2_restriction qU W).choose
  let uvU := MU (rU0 k)
  let uvW := MW (rW0 (rU0 k))
  let usU := rU0 k
  let usW := rW0 (rU0 k)
  have hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular :=
    fun t ht => hKD (rev t ht)
  let scU := fun t ht => hScU (c - t) (rev t ht)
  let scV := fun t ht => hScV (c - t) (rev t ht)
  obtain ⟨bW, aW, rW, avF, vvF, asF, vsF, avW, vvW, asW, vsW,
    hvF, hsF, hvW, hsW, hh⟩ :=
    (native_source_pair S hS hT hKD hVU) hRU0 hbU hAU hRU hScU Z hZ hunit k hk
  have evU := vector_weak_unique (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT hRU0 hRU0 hreg bU aU rU scU
    uvU avU avF vvU vvF hvU hvF
  have esU := scalar_weak_unique (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT hRU0 hreg bU scU
    usU asU asF vsU vsF hsU hsF
  have initv : Jv uvW = MV (rV0 k) :=
    (exists_unique_native_nested_weighted_source q hVU Z hZ hunit).choose_spec.1.2.2.2 k
  have inits : Js usW = rV0 k := (native_nested_source_order q hVU).1 k
  have hvV' : HasNativeVectorWeakEvolution qV gV hT bV aV rV (Jv uvW) avV vvV := by
    rw [initv]
    exact hvV
  have hsV' : HasNativeScalarWeakEvolution qV gV hT bV (Js usW) asV vsV := by
    rw [inits]
    exact hsV
  have hv := identify_nested_vector S hS hT hreg hVU
    hRV0 hRV0 bV aV rV scV bW aW rW uvW avW vvW avV vvV hvW hvV'
  have hs := identify_nested_scalar S hS hT hreg hVU
    hRV0 hRV0 bV aV rV scV bW aW rW usW asW vsW asV vsV hsW hsV'
  exact transport_comparisons
    (fun t a b v s => ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
      N t (Ft t (a - Lv v)) x ≤ (b - Ls s) x)
    (fun t a b v s => ∀ᵐ x ∂riemannianVolumeMeasure I U (gU t),
      N t (Ft t (a - Lv v)) x ≤ (b - Ls s) x)
    (fun r a b v s => ∀ᵐ x ∂riemannianVolumeMeasure I U (gU (pt r)),
      N (pt r) (TensorH1ComplToTensorL2 (gU (pt r)) 1 0
        (vectorH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
          (aU (pt r) (pt r).property) (a - vectorOpenH1Isometry qU W v))) x ≤
        scalarH1ToL2 (gU (pt r))
          (scalarH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
            (b - scalarOpenH1Isometry qU W s)) x)
    Jv.symm Js.symm Kv.symm Ks.symm (congrArg DFunLike.coe evU.1)
    (congrArg DFunLike.coe esU.1) evU.2 esU.2 hv.1 hs.1 hv.2 hs.2 hh

end DifferentialGeometry.PDE.RicciFlow
end
