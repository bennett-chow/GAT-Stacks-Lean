/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalHermitianMetric
import RicciFlow.Analysis.Complex.CanonicalRealTangentJMap
import RicciFlow.Analysis.Complex.GlobalHermitianSectionCapacity
import RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy
import DifferentialGeometry.Tensor.Exterior.Basic
import DifferentialGeometry.Geometry.Submanifold.Gauss
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Metric.Conformal.ConnectionOfContDiff

/-! Canonical Kähler parallelism and its actual Levi-Civita first-jet identity.
The approved predicates and genuine models are proved from one shared dependency forest.
The original complex atlas supplies integrability; no arbitrary almost-Kähler claim.
The canonical J, realification, CR and fundamental form are existing suppliers. -/
noncomputable section
open Bundle Set
open DifferentialGeometry
open Geometry.Connection
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.ComplexDifferential.CanonicalKahler
universe uE uF uM uN

section One
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

private local instance realNormedSpace : NormedSpace ℝ E :=
  NormedSpace.restrictScalars ℝ ℂ E
private local instance realSmooth : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold

/-- Hermitian compatibility with the already constructed canonical real tangent J. -/
def Hermitian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
    (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w

/-- Pointwise parallelism for every genuinely smooth local vector-field germ. -/
def LocalParallel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M),
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) x →
    ∀ v : TangentSpace 𝓘(ℝ, E) x,
      LeviCivita g (fun y => ComplexManifold.canonicalRealTangentJ y (Y y)) x v =
        ComplexManifold.canonicalRealTangentJ x (LeviCivita g Y x v)

/-- Actual covariant derivative of the canonical J on a local section. -/
def covariantJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x :=
  LeviCivita g (fun y => ComplexManifold.canonicalRealTangentJ y (Y y)) x v -
    ComplexManifold.canonicalRealTangentJ x (LeviCivita g Y x v)

/-- The integrable Hermitian identity, before closedness is assumed. Its coefficient
uses the native unnormalized exterior derivative and omega(v,w)=g(Jv,w). -/
def JetIdentityContract : Prop :=
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, Hermitian g →
    ∀ (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M),
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) x →
    ∀ v z : TangentSpace 𝓘(ℝ, E) x,
      2 * g.inner x (covariantJ g Y x v) z =
        DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) x
          ![ComplexManifold.canonicalRealTangentJ x z,
            ComplexManifold.canonicalRealTangentJ x v, Y x] -
        DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) x
          ![ComplexManifold.canonicalRealTangentJ x (Y x),
            ComplexManifold.canonicalRealTangentJ x v, z]

/-- The native unnormalized exterior derivative and the actual Levi-Civita connection.
Closedness is a natural input to the forward implication, never a parallelism premise. -/
def ClosedParallelContract : Prop :=
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, Hermitian g →
    (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ↔
      LocalParallel g)

/-- Produce the exact current curved-energy primitive record, uniquely, for the same J.
The equality of fundamental forms is an entire native section equality. -/
def StructureContract : Prop :=
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M, Hermitian g →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    ∃! J : ComplexDifferential.CurvedMapEnergy.ParallelComplexStructure g,
      J.field = (fun x => ComplexManifold.canonicalRealTangentJ x) ∧
      (fun x => ComplexDifferential.CurvedMapEnergy.fundamentalForm g J x) =
        (fun x => ComplexManifold.canonicalFundamentalForm g x)

/-- Every clause for an original complex manifold and every compatible actual metric. -/
def NativeContract : Prop :=
  JetIdentityContract (E := E) (M := M) ∧
  ClosedParallelContract (E := E) (M := M) ∧ StructureContract (E := E) (M := M)
end One

/-- Full context-quantified family: original topology/complex charts and real restriction.
No compactness, connectedness, nonemptiness, positive dimension or global frame is assumed. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type uM) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M],
    NativeContract (E := E) (M := M)

/-- Construct both actual curved-energy records from closed canonical forms, then
consume the existing canonical-CR producer for the same holomorphic map. -/
def HolomorphicMapFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (F : Type uF) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N],
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  letI : IsManifold 𝓘(ℝ, F) ∞ N := ComplexManifold.realIsManifold
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N),
    Hermitian g → Hermitian h →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm h) = 0 →
    ∀ f : M → N, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
    ∃ (JM : ComplexDifferential.CurvedMapEnergy.ParallelComplexStructure g)
      (JN : ComplexDifferential.CurvedMapEnergy.ParallelComplexStructure h),
      JM.field = (fun x => ComplexManifold.canonicalRealTangentJ x) ∧
      JN.field = (fun x => ComplexManifold.canonicalRealTangentJ x) ∧
      ComplexDifferential.CurvedMapEnergy.IsHolomorphicFor g h JM JN f ∧
      ∀ x, ComplexDifferential.CurvedMapEnergy.tension g h f x = 0

/-- The complete theorem family before its separately stated concrete consumers. -/
def FullContract : Prop := GeometricFamily.{uE,uM} ∧
  HolomorphicMapFamily.{uE,uF,uM,uN}

section Algebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The native alternating first derivative of a Hermitian metric in a complex chart. -/
def alternatingMetricJet (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] V) (a b c : V) : ℝ :=
  T a (J b) c + T b (J c) a + T c (J a) b

/-- Differentiated Hermitian invariance gives skew-adjointness in the metric slots. -/
theorem metricJet_skew (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v)
    (hT : ∀ a b c, T a (J b) (J c) = T a b c) (a b c : V) :
    T a (J b) c = -T a b (J c) := by
  have h := hT a b (J c)
  rw [hJ c, map_neg] at h
  linarith

/-- The remaining Koszul terms equal the exact two unnormalized exterior-derivative
terms. This algebraic identity requires integrable chart-constant J in its application. -/
theorem koszul_metricJet_identity (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v)
    (hT : ∀ a b c, T a (J b) (J c) = T a b c)
    (hS : ∀ a b c, T a b c = T a c b) (a b c : V) :
    T (J b) a c - T c a (J b) + T b a (J c) - T (J c) a b =
      alternatingMetricJet T J (J c) (J a) b -
        alternatingMetricJet T J (J b) (J a) c := by
  unfold alternatingMetricJet
  rw [hJ a, hJ c, hJ b]
  simp only [map_neg, neg_apply]
  rw [hT (J a) b c, hT (J a) c b, hS (J a) c b]
  have hb := metricJet_skew T J hJ hT b a c
  have hc := metricJet_skew T J hJ hT c a b
  rw [hS b (J a) c] at hb
  rw [hS c (J a) b] at hc
  linarith

/-- The unnormalized exterior derivative of a native model two-form has the
three literal alternating first derivatives, with no factorial normalization. -/
theorem extDeriv_two (alpha : V → V [⋀^Fin 2]→L[ℝ] ℝ) (x : V)
    (halpha : DifferentiableAt ℝ alpha x) (a b c : V) :
    extDeriv alpha x ![a, b, c] =
      fderiv ℝ (fun y => alpha y ![b, c]) x a -
      fderiv ℝ (fun y => alpha y ![a, c]) x b +
      fderiv ℝ (fun y => alpha y ![a, b]) x c := by
  have h1 : Fin.removeNth (1 : Fin 3) ![a,b,c] = ![a,c] := by
    ext i
    fin_cases i <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![a,b,c] = ![a,b] := by
    ext i
    fin_cases i <;> rfl
  rw [extDeriv_apply halpha]
  simp [Fin.sum_univ_succ, h1, h2, sub_eq_add_neg, add_assoc]


/-- Evaluation in fixed slots commutes with the actual derivative of a bilinear field. -/
theorem fderiv_bilin_apply (G : V → V →L[ℝ] V →L[ℝ] ℝ) (x : V)
    (hG : DifferentiableAt ℝ G x) (a b c : V) :
    fderiv ℝ (fun y => G y b c) x a = fderiv ℝ G x a b c := by
  have hd := ((hG.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) b x)).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) c x)).fderiv
  have h := congrArg (fun L => L a) hd
  simpa using h

private theorem form3_swap_first (C : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    C ![b,a,c] = -C ![a,b,c] := by
  have h := C.toAlternatingMap.map_swap ![a,b,c] (i := (0 : Fin 3)) (j := 1) (by decide)
  have heq : (![a,b,c] ∘ Equiv.swap (0 : Fin 3) 1) = ![b,a,c] := by
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [heq] at h
  exact h

private theorem form3_swap_last (C : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    C ![a,c,b] = -C ![a,b,c] := by
  have h := C.toAlternatingMap.map_swap ![a,b,c] (i := (1 : Fin 3)) (j := 2) (by decide)
  have heq : (![a,b,c] ∘ Equiv.swap (1 : Fin 3) 2) = ![a,c,b] := by
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [heq] at h
  exact h

private theorem form3_neg_first (C : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    C ![-a,b,c] = -C ![a,b,c] := by
  change C.toAlternatingMap ![-a,b,c] = -C.toAlternatingMap ![a,b,c]
  simpa only [neg_one_smul] using C.toAlternatingMap.map_vecCons_smul ![b,c] (-1 : ℝ) a

private theorem form3_neg_second (C : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) :
    C ![a,-b,c] = -C ![a,b,c] := by
  rw [form3_swap_first, form3_neg_first, neg_neg, form3_swap_first]

/-- The two alternating terms in the Hermitian jet identity detect the entire three-form.
Only alternation and J squared equals minus identity enter this algebraic conclusion. -/
theorem alternating_identity_injective (C : V [⋀^Fin 3]→L[ℝ] ℝ)
    (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v)
    (h : ∀ a b c, C ![J c, J a, b] = C ![J b, J a, c]) : C = 0 := by
  have hz (a b c : V) : C ![a,b,c] = 0 := by
    have h1 := h a b c
    have h2 := h (J b) c (J a)
    have h3 := h (J c) (J a) b
    simp only [hJ, form3_neg_first, form3_neg_second, neg_neg] at h2 h3
    have h4 := form3_swap_last C (J c) b (J a)
    have h5 := form3_swap_last C (J b) (J a) c
    have h6 := form3_swap_last C a b c
    linarith
  ext v
  have hv : v = ![v 0,v 1,v 2] := by
    ext i
    fin_cases i <;> rfl
  change C v = 0
  rw [hv]
  exact hz _ _ _

end Algebra


section NativeCharts
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

private local instance chartRealNormedSpace : NormedSpace ℝ E :=
  NormedSpace.restrictScalars ℝ ℂ E
private local instance chartRealSmooth : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Canonical J is multiplication by i in each original native tangent chart. -/
theorem canonicalJ_coordinates (p x : M) (hx : x ∈ (chartAt E p).source)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ x
        (ComplexManifold.canonicalRealTangentJ x v) =
      Complex.I • (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ x v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact ComplexManifold.chartDerivative_canonicalRealTangentJ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) p) hx v

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The inverse tangent trivialization intertwines the same J with complex multiplication. -/
theorem canonicalJ_inverse_coordinates (p x : M) (hx : x ∈ (chartAt E p).source)
    (v : E) :
    ComplexManifold.canonicalRealTangentJ x
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x v) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x (Complex.I • v) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hbase : x ∈ e.baseSet := hx
  have h := canonicalJ_coordinates p x hx (e.symmL ℝ x v)
  rw [e.continuousLinearMapAt_symmL hbase] at h
  have hh := congrArg (e.symmL ℝ x) h
  rw [e.symmL_continuousLinearMapAt hbase] at hh
  exact hh

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- In the centered native tangent model the actual canonical field is i multiplication. -/
theorem canonicalJ_center (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ComplexManifold.canonicalRealTangentJ x v = (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E
        →L[ℝ] E) v := by
  have h := canonicalJ_coordinates x x (mem_chart_source E x) v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source E x),
    mfderiv_extChartAt_self] at h
  exact h

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Skew-adjointness follows from the actual Hermitian metric and canonical square law. -/
theorem inner_canonicalJ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (ComplexManifold.canonicalRealTangentJ x v) w =
      - g.inner x v (ComplexManifold.canonicalRealTangentJ x w) := by
  have h := hg x v (ComplexManifold.canonicalRealTangentJ x w)
  rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg] at h
  linarith

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Applying the canonical smooth hom-bundle section preserves local smoothness. -/
theorem canonicalJ_apply_contMDiffAt
    (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M)
    (hY : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, ComplexManifold.canonicalRealTangentJ y (Y y)⟩ :
        TangentBundle 𝓘(ℝ, E) M)) x :=
  (ComplexManifold.canonicalRealTangentJ.contMDiff_toFun x).clm_bundle_apply hY

omit [T2Space M] in
/-- The derivatives of a local vector field cancel in the actual covariant J defect.
The remaining terms are precisely the native connection matrix commutator. -/
theorem covariantJ_coordinates (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M)
    (hY : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
    e.continuousLinearMapAt ℝ x (covariantJ g Y x v) =
      (LeviCivita g).connectionForm e x v
        (Complex.I • e.continuousLinearMapAt ℝ x (Y x)) -
      Complex.I • (LeviCivita g).connectionForm e x v
        (e.continuousLinearMapAt ℝ x (Y x)) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  let q := fun y => e.continuousLinearMapAt ℝ y (Y y)
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hq : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q x :=
    CurvedMapEnergy.alongMap_coords_differentiable id Y x (hY.mdifferentiableAt (by simp))
  have hnear : (fun y => e.continuousLinearMapAt ℝ y
      (ComplexManifold.canonicalRealTangentJ y (Y y))) =ᶠ[𝓝 x] (fun y => J (q y)) := by
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    exact canonicalJ_coordinates x y hy (Y y)
  have hd := (J.contMDiffAt (n := 1) (x := q x)).mdifferentiableAt (by simp)
    |>.mvfderiv_comp_apply hq v
  have hd' : mvfderiv 𝓘(ℝ, E) (fun y => J (q y)) x v =
      J (mvfderiv 𝓘(ℝ, E) q x v) := by
    simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] using hd
  change e.continuousLinearMapAt ℝ x (covariantJ g Y x v) = _
  rw [covariantJ, map_sub, canonicalJ_coordinates x x (mem_chart_source E x),
    (LeviCivita g).covariant_derivative_coord e hx
      ((canonicalJ_apply_contMDiffAt Y x hY).mdifferentiableAt (by simp)),
    (LeviCivita g).covariant_derivative_coord e hx (hY.mdifferentiableAt (by simp)),
    CurvedMapEnergy.mvfderiv_congr_germ hnear, hd']
  rw [canonicalJ_coordinates x x (mem_chart_source E x)]
  change J (mvfderiv 𝓘(ℝ, E) q x v) + _ - J (mvfderiv 𝓘(ℝ, E) q x v + _) = _
  rw [map_add]
  abel


open private chartMetricBilin_differentiableAt chartMetricBilin_fderiv
  from DifferentialGeometry.Geometry.Submanifold.Gauss
open private chartConnectionBilin chartConnectionBilin_apply
  from DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Koszul

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Hermitian invariance of the original metric in an actual holomorphic chart. -/
theorem chartMetric_hermitian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : Hermitian g) (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (u v : E) :
    _root_.DifferentialGeometry.Geometry.chartMetricBilin g p z (Complex.I • u) (Complex.I • v) =
      _root_.DifferentialGeometry.Geometry.chartMetricBilin g p z u v := by
  let x := (extChartAt 𝓘(ℝ, E) p).symm z
  have hx : x ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hz
  change g.inner x
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x (Complex.I • u))
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x (Complex.I • v)) = _
  rw [← canonicalJ_inverse_coordinates p x hx u, ← canonicalJ_inverse_coordinates p x hx v]
  exact hg x _ _

omit [T2Space M] in
/-- The first metric jet retains Hermitian invariance by differentiation on the open chart. -/
theorem chartMetricJet_hermitian (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : Hermitian g) (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (a b c : E) :
    fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z a (Complex.I • b)
        (Complex.I • c) =
      fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z a b c := by
  have hG := chartMetricBilin_differentiableAt g p
    (by rwa [(isOpen_extChartAt_target p).interior_eq])
  rw [← fderiv_bilin_apply _ z hG a (Complex.I • b) (Complex.I • c),
    ← fderiv_bilin_apply _ z hG a b c]
  have heq : (fun y => _root_.DifferentialGeometry.Geometry.chartMetricBilin g p y (Complex.I •
      b) (Complex.I • c)) =ᶠ[𝓝 z]
      (fun y => _root_.DifferentialGeometry.Geometry.chartMetricBilin g p y b c) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    exact chartMetric_hermitian g hg p hy b c
  rw [heq.fderiv_eq]

omit [T2Space M] in
/-- Symmetry of the first metric jet in its actual two metric slots. -/
theorem chartMetricJet_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (a b c : E) :
    fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z a b c =
      fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z a c b := by
  have hG := chartMetricBilin_differentiableAt g p
    (by rwa [(isOpen_extChartAt_target p).interior_eq])
  rw [← fderiv_bilin_apply _ z hG a b c, ← fderiv_bilin_apply _ z hG a c b]
  have heq : (fun y => _root_.DifferentialGeometry.Geometry.chartMetricBilin g p y b c) =
      (fun y => _root_.DifferentialGeometry.Geometry.chartMetricBilin g p y c b) := funext (fun y
          => g.symm _ _ _)
  rw [heq]


/-- The existing native two-form expressed in a fixed original realified chart. -/
def formInChart (alpha : DifferentialForm 𝓘(ℝ, E) M 2) (p : M) (z : E) :
    E [⋀^Fin 2]→L[ℝ] ℝ :=
  (alpha ((extChartAt 𝓘(ℝ, E) p).symm z)).compContinuousLinearMap
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ
      ((extChartAt 𝓘(ℝ, E) p).symm z))

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The intrinsic alternating-bundle coordinates are the actual inverse-chart pullback. -/
theorem formInChart_eq_rep (alpha : DifferentialForm 𝓘(ℝ, E) M 2) (p : M) (z : E) :
    formInChart alpha p z =
      (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
          (Bundle.Trivial M ℝ)) p
            ⟨(extChartAt 𝓘(ℝ, E) p).symm z,
              alpha ((extChartAt 𝓘(ℝ, E) p).symm z)⟩).2 := by
  exact (DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply
    (x₀ := p) (x := (extChartAt 𝓘(ℝ, E) p).symm z) (L := alpha _)).symm

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Actual smooth form coordinates are differentiable at every interior chart point. -/
theorem formInChart_differentiableAt (alpha : DifferentialForm 𝓘(ℝ, E) M 2)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    DifferentiableAt ℝ (formInChart alpha p) z := by
  have heq : formInChart alpha p = fun z =>
      (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
          (Bundle.Trivial M ℝ)) p
            ⟨(extChartAt 𝓘(ℝ, E) p).symm z,
              alpha ((extChartAt 𝓘(ℝ, E) p).symm z)⟩).2 := funext (formInChart_eq_rep alpha p)
  rw [heq]
  exact ((DifferentialForm.localRep_contDiffOn alpha p).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The canonical fundamental form in a genuine holomorphic chart is G(iu,v). -/
theorem fundamentalForm_chart (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : Hermitian g) (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (a b : E) :
    formInChart (ComplexManifold.canonicalFundamentalForm g) p z ![a,b] =
      _root_.DifferentialGeometry.Geometry.chartMetricBilin g p z (Complex.I • a) b := by
  let x := (extChartAt 𝓘(ℝ, E) p).symm z
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hx : x ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hz
  have heq : (e.symmL ℝ x ∘ ![a,b]) = ![e.symmL ℝ x a, e.symmL ℝ x b] := by
    ext i
    fin_cases i <;> rfl
  change ComplexManifold.canonicalFundamentalForm g x (e.symmL ℝ x ∘ ![a,b]) = _
  rw [heq, ComplexManifold.canonicalFundamentalForm_apply g hg,
    canonicalJ_inverse_coordinates p x hx a]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Centered actual tangent coordinates are the identity on the native model. -/
theorem tangent_coordinates_center (x : M) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source E x),
    mfderiv_extChartAt_self]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The actual inverse tangent coordinates at the center are also the identity. -/
theorem tangent_inverse_coordinates_center (x : M) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x =
      ContinuousLinearMap.id ℝ E := by
  ext v
  have h := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_continuousLinearMapAt (R := ℝ)
    (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) v
  rw [tangent_coordinates_center] at h
  exact h

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The actual unnormalized exterior derivative equals the model derivative in
centered native coordinates, not an independently chosen form derivative. -/
theorem exteriorDerivative_center (alpha : DifferentialForm 𝓘(ℝ, E) M 2)
    (x : M) (a b c : TangentSpace 𝓘(ℝ, E) x) :
    DifferentialForm.exteriorDerivative alpha x ![a,b,c] =
      extDeriv (formInChart alpha x) (extChartAt 𝓘(ℝ, E) x x) ![a,b,c] := by
  have h := DifferentialForm.exteriorDerivative_localRepresentation alpha
    (x₀ := x) (x := x) (mem_extChartAt_source x)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)) (M := M) (x := x))
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply] at h
  have heq : (fun z =>
      (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace 𝓘(ℝ, E)) ℝ
          (Bundle.Trivial M ℝ)) x
            ⟨(extChartAt 𝓘(ℝ, E) x).symm z,
              alpha ((extChartAt 𝓘(ℝ, E) x).symm z)⟩).2) = formInChart alpha x :=
    (funext (formInChart_eq_rep alpha x)).symm
  rw [heq, tangent_inverse_coordinates_center] at h
  have hv := congrArg (fun A => A ![a,b,c]) h
  exact hv


omit [T2Space M] in
/-- Actual chart derivatives of the canonical fundamental form are derivatives of G(iu,v). -/
theorem fderiv_fundamentalForm_chart (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : Hermitian g) (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (a b c : E) :
    fderiv ℝ (fun y => formInChart (ComplexManifold.canonicalFundamentalForm g) p y ![b,c]) z a =
      fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z a (Complex.I • b) c
          := by
  have heq : (fun y => formInChart (ComplexManifold.canonicalFundamentalForm g) p y ![b,c])
      =ᶠ[𝓝 z] (fun y => _root_.DifferentialGeometry.Geometry.chartMetricBilin g p y (Complex.I •
          b) c) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    exact fundamentalForm_chart g hg p hy b c
  rw [heq.fderiv_eq, fderiv_bilin_apply _ z
    (chartMetricBilin_differentiableAt g p (by rwa [(isOpen_extChartAt_target p).interior_eq]))]

omit [T2Space M] in
/-- The actual native exterior derivative is the cyclic differentiated Hermitian metric.
This uses the integrable canonical chart intertwining, not almost-complex closedness. -/
theorem exteriorDerivative_fundamentalForm_center
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (x : M) (a b c : TangentSpace 𝓘(ℝ, E) x) :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) x ![a,b,c] =
      alternatingMetricJet
        (fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g x)
          (extChartAt 𝓘(ℝ, E) x x)) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) a b c := by
  have hx := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  rw [exteriorDerivative_center]
  erw [extDeriv_two (V := E) _ _
    (formInChart_differentiableAt _ x hx),
    fderiv_fundamentalForm_chart g hg x hx a b c,
    fderiv_fundamentalForm_chart g hg x hx b a c,
    fderiv_fundamentalForm_chart g hg x hx c a b]
  let T := fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g x)
    (extChartAt 𝓘(ℝ, E) x x)
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hJ (u : E) : J (J u) = -u := by
    simp only [J, ContinuousLinearMap.lsmul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hT (u v w : E) : T u (J v) (J w) = T u v w :=
    chartMetricJet_hermitian g hg x hx u v w
  have hskew := metricJet_skew T J hJ hT b c a
  have hsym := chartMetricJet_symm g x hx b c (J a)
  change T b c (J a) = T b (J a) c at hsym
  rw [hsym] at hskew
  change T a (J b) c - T b (J a) c + T c (J a) b =
    T a (J b) c + T b (J c) a + T c (J a) b
  linarith

omit [T2Space M] in
/-- The existing coordinate bilinear metric and Gram-bilinear metric coincide literally. -/
theorem chartMetric_eq_chartGram (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) (z : E) :
    _root_.DifferentialGeometry.Geometry.chartMetricBilin g p z =
      Tensor.Coordinates.chartGramBilin g p ((extChartAt 𝓘(ℝ, E) p).symm z) := by
  ext u v
  rw [Tensor.Coordinates.chartGramBilin_eq_innerJinv]
  simp only [TensorMetric.modelInnerAt_apply, Tensor.Tensor0SRiemannian.chartJinv_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [T2Space M] in
/-- The pinned native chart Koszul producer yields the exact lowered connection coefficient. -/
theorem chartMetric_koszul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (a b c : E) :
    2 * _root_.DifferentialGeometry.Geometry.chartMetricBilin g p z
      (Geometry.Riemannian.Geodesic.chartChristoffelContraction g p a b z) c =
      fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z a b c +
      fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z b a c -
      fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) z c a b := by
  have h := PDE.RicciFlow.Perelman.KappaSolutions.chartChristoffelContraction_flat_eq_koszul
    g p (by rwa [(isOpen_extChartAt_target p).interior_eq]) a b
  have heq : (fun u => Tensor.Coordinates.chartGramBilin g p ((extChartAt 𝓘(ℝ, E) p).symm u)) =
      _root_.DifferentialGeometry.Geometry.chartMetricBilin g p :=
    (funext (chartMetric_eq_chartGram g p)).symm
  rw [heq, ← chartMetric_eq_chartGram g p z] at h
  have hc := congrArg (fun L => L c) h
  rw [MetricKoszul.koszul_cov_apply] at hc
  linarith

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- At the centered native tangent coordinates the original chart metric is g itself. -/
theorem chartMetric_center (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (a b : TangentSpace 𝓘(ℝ, E) x) :
    _root_.DifferentialGeometry.Geometry.chartMetricBilin g x (extChartAt 𝓘(ℝ, E) x x) a b =
      g.inner x a b := by
  change g.inner ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x)) _ _ = _
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)]
  change g.inner x
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x a)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ x b) = _
  rw [tangent_inverse_coordinates_center]
  rfl


/-- The actual covariant J defect is the centered chart Christoffel commutator. -/
theorem covariantJ_christoffel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M)
    (hY : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    covariantJ g Y x v =
      Geometry.Riemannian.Geodesic.chartChristoffelContraction g x v
        ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E →L[ℝ] E) (Y x))
        (extChartAt 𝓘(ℝ, E) x x) -
      (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E →L[ℝ] E)
        (Geometry.Riemannian.Geodesic.chartChristoffelContraction g x v (Y x)
          (extChartAt 𝓘(ℝ, E) x x)) := by
  have h := covariantJ_coordinates g Y x hY v
  dsimp only at h
  rw [tangent_coordinates_center] at h
  erw [connectionForm_leviCivita_apply g x (self_mem_chartLeviCivitaGoodSet x),
    connectionForm_leviCivita_apply g x (self_mem_chartLeviCivitaGoodSet x)] at h
  have he : Geometry.Connection.trivToE (I := 𝓘(ℝ, E)) x x v = (v : E) := by
    exact congrArg (fun L => L v) (tangent_coordinates_center x)
  rw [he] at h
  exact h


omit [T2Space M] in
/-- The actual chart metric and Christoffel coefficients satisfy the Hermitian
first-jet identity entirely in the original complex model. -/
theorem chart_jet_identity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (p : M) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).target) (a b c : E) :
    let B := _root_.DifferentialGeometry.Geometry.chartMetricBilin g p x
    let T := fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) x
    let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
    let A := fun u v : E => Geometry.Riemannian.Geodesic.chartChristoffelContraction g p u v x
    2 * B (A a (J b) - J (A a b)) c =
      alternatingMetricJet T J (J c) (J a) b -
        alternatingMetricJet T J (J b) (J a) c := by
  let B := _root_.DifferentialGeometry.Geometry.chartMetricBilin g p x
  let T := fderiv ℝ (_root_.DifferentialGeometry.Geometry.chartMetricBilin g p) x
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let A := fun u v : E => Geometry.Riemannian.Geodesic.chartChristoffelContraction g p u v x
  change 2 * B (A a (J b) - J (A a b)) c = _
  have hJ (u : E) : J (J u) = -u := by
    simp only [J, ContinuousLinearMap.lsmul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hB (u v : E) : B (J u) (J v) = B u v := chartMetric_hermitian g hg p hx u v
  have hBskew (u v : E) : B (J u) v = -B u (J v) := by
    have h := hB u (J v)
    rw [hJ v, map_neg] at h
    linarith
  have hT (u v w : E) : T u (J v) (J w) = T u v w :=
    chartMetricJet_hermitian g hg p hx u v w
  have hS (u v w : E) : T u v w = T u w v := chartMetricJet_symm g p hx u v w
  have hK1 := chartMetric_koszul g p hx a (J b) c
  have hK2 := chartMetric_koszul g p hx a b (J c)
  change 2 * B (A a (J b)) c = T a (J b) c + T (J b) a c - T c a (J b) at hK1
  change 2 * B (A a b) (J c) = T a b (J c) + T b a (J c) - T (J c) a b at hK2
  have hskew := metricJet_skew T J hJ hT a b c
  have halgebra := koszul_metricJet_identity T J hJ hT hS a b c
  rw [map_sub, sub_apply, hBskew, sub_neg_eq_add]
  linarith

/-- The integrable Hermitian first-jet identity for the actual canonical J, native
Levi-Civita connection and unnormalized exterior derivative. -/
theorem canonical_jet_identity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M)
    (hY : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) x)
    (v z : TangentSpace 𝓘(ℝ, E) x) :
    2 * g.inner x (covariantJ g Y x v) z =
      DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) x
        ![ComplexManifold.canonicalRealTangentJ x z,
          ComplexManifold.canonicalRealTangentJ x v, Y x] -
      DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) x
        ![ComplexManifold.canonicalRealTangentJ x (Y x),
          ComplexManifold.canonicalRealTangentJ x v, z] := by
  have h := chart_jet_identity g hg x (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)
    (v : E) (Y x : E) (z : E)
  dsimp only at h
  erw [chartMetric_center] at h
  rw [covariantJ_christoffel g Y x hY v]
  erw [exteriorDerivative_fundamentalForm_center g hg,
    exteriorDerivative_fundamentalForm_center g hg,
    canonicalJ_center, canonicalJ_center, canonicalJ_center]
  exact h


/-- Closedness of the actual canonical fundamental form forces parallelism for every
smooth local vector-field germ, without a supplied global parallel structure. -/
theorem localParallel_of_closed (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (hclosed : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) =
        0) :
    LocalParallel g := by
  intro Y x hY v
  apply sub_eq_zero.mp
  change covariantJ g Y x v = 0
  apply Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq g
  intro z
  have h := canonical_jet_identity g hg Y x hY v z
  rw [hclosed] at h
  change 2 * g.inner x (covariantJ g Y x v) z = (0 : ℝ) - 0 at h
  have hz : g.inner x (covariantJ g Y x v) z = 0 := by linarith
  simpa only [map_zero, zero_apply] using hz

/-- Parallelism on genuine smooth global sections suffices to prove native closedness;
the test sections are produced by the existing smooth tangent extension. -/
theorem closed_of_global_parallel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (hparallel : ∀ (Y : ∀ x : M, TangentSpace 𝓘(ℝ, E) x),
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y => (⟨y,Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) → ∀ x v,
      LeviCivita g (fun y => ComplexManifold.canonicalRealTangentJ y (Y y)) x v =
        ComplexManifold.canonicalRealTangentJ x (LeviCivita g Y x v)) :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 := by
  apply ContMDiffSection.ext
  intro x
  apply alternating_identity_injective _ (ComplexManifold.canonicalRealTangentJ x)
    (ComplexManifold.canonicalRealTangentJ_sq x)
  intro a b c
  let Y := Geometry.Curvature.smoothExtensionTangent (I := 𝓘(ℝ, E)) x b
  have hY  := Geometry.Curvature.smoothExtensionTangent_contMDiff (I := 𝓘(ℝ, E)) x b
  have hYx : Y x = b  := Geometry.Curvature.smoothExtensionTangent_eq _ _
  have hzero : covariantJ g Y x a = 0 := by
    exact sub_eq_zero.mpr (hparallel Y hY x a)
  have h := canonical_jet_identity g hg Y x hY.contMDiffAt a c
  rw [hzero, hYx] at h
  simp only [map_zero, zero_apply, mul_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Equivalence of the native unnormalized closedness and actual local Levi-Civita
parallelism, including zero-dimensional and empty original manifolds. -/
theorem closed_iff_localParallel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g) :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ↔
      LocalParallel g := by
  refine ⟨localParallel_of_closed g hg, fun hp => closed_of_global_parallel g hg ?_⟩
  intro Y hY x v
  exact hp Y x hY.contMDiffAt v

/-- The canonical complex atlas and closed Hermitian form produce the actual smooth
parallel-complex record consumed by the curved energy theorems. -/
def parallelComplexStructure (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0) :
    CurvedMapEnergy.ParallelComplexStructure g where
  field := fun x => ComplexManifold.canonicalRealTangentJ x
  square := ComplexManifold.canonicalRealTangentJ_sq
  isometry := hg
  smooth := by
    have hJ := (ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun
    have hp := contMDiff_proj (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (TangentSpace 𝓘(ℝ, E) : M → Type _)
    exact (hJ.comp hp).clm_bundle_apply contMDiff_id
  parallel := fun Y hY x v => localParallel_of_closed g hg hc Y x hY.contMDiffAt v

/-- The constructed record has the identical canonical fundamental form, as a whole
native section, not only after evaluating a selected pair of vectors. -/
theorem parallelComplexStructure_fundamentalForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Hermitian g)
    (hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0) :
    (fun x => CurvedMapEnergy.fundamentalForm g (parallelComplexStructure g hg hc) x) =
      (fun x => ComplexManifold.canonicalFundamentalForm g x) := by
  funext x
  ext v
  have hv : v = ![v 0,v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, CurvedMapEnergy.fundamentalForm_apply,
    ComplexManifold.canonicalFundamentalForm_apply g hg]
  rfl

omit [T2Space M] in
/-- A parallel-complex record is determined by its actual tangent endomorphism. -/
theorem parallelComplexStructure_ext (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (J K : CurvedMapEnergy.ParallelComplexStructure g) (h : J.field = K.field) : J = K := by
  cases J
  cases K
  cases h
  rfl

/-- The entire approved one-manifold family. -/
theorem native_contract : NativeContract (E := E) (M := M) := by
  refine ⟨canonical_jet_identity, closed_iff_localParallel, ?_⟩
  intro g hg hc
  refine ⟨parallelComplexStructure g hg hc,
    ⟨rfl, parallelComplexStructure_fundamentalForm g hg hc⟩, ?_⟩
  intro K hK
  exact parallelComplexStructure_ext g K _ hK.1

end NativeCharts

/-- The geometric family on every original finite-dimensional complex manifold. -/
theorem geometric_family : GeometricFamily.{uE,uM} := by
  intro E _ _ _ M _ _ _ _
  exact native_contract

/-- Holomorphic maps of the original complex atlases are harmonic for the produced
canonical parallel structures and the same original physical metrics. -/
theorem holomorphic_map_family : HolomorphicMapFamily.{uE,uF,uM,uN} := by
  intro E _ _ _ F _ _ _ M _ _ _ _ N _ _ _ _
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  let : IsManifold 𝓘(ℝ, F) ∞ N := ComplexManifold.realIsManifold
  intro g h hg hh hc hd f hf
  let JM := parallelComplexStructure g hg hc
  let JN := parallelComplexStructure h hh hd
  have hhol : CurvedMapEnergy.IsHolomorphicFor g h JM JN f := by
    refine ⟨contMDiffOn_univ.mp
      (GlobalHermitianSectionCapacity.contMDiffOn_restrict_scalars hf.contMDiffOn), ?_⟩
    intro x v
    exact ComplexManifold.canonicalRealTangentJ_mfderiv (hf.mdifferentiable (by simp) x) v
  exact ⟨JM, JN, rfl, rfl, hhol, CurvedMapEnergy.tension_eq_zero g h JM JN f hhol⟩

/-- The complete geometric and same-map family, with all original contexts retained. -/
theorem full_contract : FullContract.{uE,uF,uM,uN} :=
  ⟨geometric_family, holomorphic_map_family⟩

open Geometry.Curvature

/-- Actual model tangent vector, not an untyped coordinate replacement. -/
def modelVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (v : E) : TangentSpace 𝓘(ℝ, E) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v

/-- Same nonconstant curvature-one metric as the frozen curved-energy consumer. -/
def RoundConsumer : Prop :=
  let g := CurvedMapEnergy.roundMetric
  Hermitian g ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
  LocalParallel g ∧
  (∀ z, ComplexManifold.canonicalRealTangentJ z =
    (CurvedMapEnergy.planeParallelComplex CurvedMapEnergy.roundPotential
      CurvedMapEnergy.roundPotential_smooth).field z) ∧
  g.inner 0 (modelVector 0 (1 : ℂ)) (modelVector 0 (1 : ℂ)) = 4 ∧
  g.inner 1 (modelVector 1 (1 : ℂ)) (modelVector 1 (1 : ℂ)) = 1 ∧
  ∃ J : CurvedMapEnergy.ParallelComplexStructure g,
    J.field = (fun z => ComplexManifold.canonicalRealTangentJ z) ∧
    CurvedMapEnergy.IsHolomorphicFor g g J J (fun z : ℂ => z^2)

/-- A true complex-dimensional-two Kähler product with nonzero actual curvature. -/
def ProductConsumer : Prop :=
  ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
    (∀ z v w : ℂ × ℂ,
      g.inner z (modelVector z v) (modelVector z w) =
        4 / (1 + Complex.normSq z.1)^2 * inner ℝ v.1 w.1 + inner ℝ v.2 w.2) ∧
    Hermitian g ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
    LocalParallel g ∧
    riemannOp (LeviCivita g) (0 : ℂ × ℂ)
      (modelVector 0 (1, 0)) (modelVector 0 (Complex.I, 0))
      (modelVector 0 (Complex.I, 0)) = modelVector 0 (4, 0) ∧
    ∃ J : CurvedMapEnergy.ParallelComplexStructure g,
      J.field = (fun z => ComplexManifold.canonicalRealTangentJ z)

/-- Constant first real coordinate vector field on the actual complex plane product. -/
def firstRealField (z : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) z :=
  modelVector z (1, 0)

/-- An integrable Hermitian metric that is genuinely not Kähler in complex dimension two.
The exact d-omega value fixes the normalization, and the actual covariant defect is nonzero. -/
def NonclosedConsumer : Prop :=
  ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
    (∀ z v w : ℂ × ℂ,
      g.inner z (modelVector z v) (modelVector z w) =
        Real.exp (2 * z.1.re) * (inner ℝ v.1 w.1 + inner ℝ v.2 w.2)) ∧
    Hermitian g ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g)
      (0 : ℂ × ℂ) ![modelVector 0 (1, 0), modelVector 0 (0, 1),
        modelVector 0 (0, Complex.I)] = 2 ∧
    covariantJ g firstRealField (0 : ℂ × ℂ) (modelVector 0 (0, 1)) =
      modelVector 0 (0, -Complex.I) ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) ≠ 0 ∧
    ¬ LocalParallel g

/-- Inhabited complex dimension zero is retained with its actual metric and native forms. -/
def ZeroDimensionConsumer : Prop :=
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  Nonempty E ∧ Hermitian g ∧
  ComplexManifold.canonicalFundamentalForm g = 0 ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
  LocalParallel g ∧
  (∀ x : E, ∀ (v : TangentSpace 𝓘(ℝ, E) x), ComplexManifold.canonicalRealTangentJ x v = 0) ∧
  ∃ J : CurvedMapEnergy.ParallelComplexStructure g,
    J.field = (fun x => ComplexManifold.canonicalRealTangentJ x)

/-- Separate empty original manifold: the metric and the record are produced. -/
def EmptyConsumer : Prop :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty,
    Hermitian g ∧
    ComplexManifold.canonicalFundamentalForm g = 0 ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 ∧
    LocalParallel g ∧
    ∃ J : CurvedMapEnergy.ParallelComplexStructure g,
      J.field = (fun x => ComplexManifold.canonicalRealTangentJ x)

/-- All positive, negative and degenerate consumers belong to the promised family. -/
def ConsumerContract : Prop :=
  RoundConsumer ∧ ProductConsumer ∧ NonclosedConsumer ∧ ZeroDimensionConsumer ∧ EmptyConsumer

/-- Entire geometry, actual holomorphic-map join and every concrete consumer. -/
def FullWithConsumers : Prop :=
  FullContract.{uE,uF,uM,uN} ∧ ConsumerContract

open private chartMetricBilin_differentiableAt
  from DifferentialGeometry.Geometry.Submanifold.Gauss

section Models
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
private local instance modelRealSpace : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

omit [FiniteDimensional ℂ E] in
/-- Canonical J on an original complex vector space is literal multiplication by i. -/
theorem canonicalJ_model (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    ComplexManifold.canonicalRealTangentJ x v = (show E from Complex.I • (show E from v)) := by
  exact canonicalJ_center x v

omit [FiniteDimensional ℂ E] in
/-- The original global vector-space chart gives the actual metric itself. -/
theorem chartMetric_model (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (x y : E) :
    _root_.DifferentialGeometry.Geometry.chartMetricBilin g x y = g.inner y := by
  ext a b
  simp [Geometry.chartMetricBilin_apply, Geometry.Connection.trivFromE,
    TangentBundle.symmL_model_space, mfld_simps]
  rfl

/-- Actual exterior differentiation on the model is the cyclic derivative of the
physical metric evaluated on multiplication by i. -/
theorem exteriorDerivative_model (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hg : Hermitian g) (x a b c : E) :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) x ![a,b,c] =
      fderiv ℝ (fun y => g.inner y (Complex.I • b) c) x a +
      fderiv ℝ (fun y => g.inner y (Complex.I • c) a) x b +
      fderiv ℝ (fun y => g.inner y (Complex.I • a) b) x c := by
  erw [exteriorDerivative_fundamentalForm_center g hg]
  dsimp only [alternatingMetricJet]
  have he : _root_.DifferentialGeometry.Geometry.chartMetricBilin g x = fun y => g.inner y := by
    funext y
    exact chartMetric_model g x y
  have hd := chartMetricBilin_differentiableAt g x (z := x) (by simp [mfld_simps])
  simp only [mfld_simps] at hd ⊢
  rw [he] at hd ⊢
  exact (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (fderiv_bilin_apply _ x hd a (Complex.I • b) c).symm
      (fderiv_bilin_apply _ x hd b (Complex.I • c) a).symm)
    (fderiv_bilin_apply _ x hd c (Complex.I • a) b).symm)

end Models

/-- The round stereographic model uses precisely the canonical J, with its existing
nonconstant physical metric and holomorphic square map. -/
theorem round_consumer : RoundConsumer := by
  let J : CurvedMapEnergy.ParallelComplexStructure CurvedMapEnergy.roundMetric :=
    CurvedMapEnergy.planeParallelComplex CurvedMapEnergy.roundPotential
    CurvedMapEnergy.roundPotential_smooth
  have hJ : J.field = fun z => ComplexManifold.canonicalRealTangentJ z := by
    funext z
    ext v
    exact (canonicalJ_model z v).symm
  have hg : Hermitian CurvedMapEnergy.roundMetric := by
    intro x v w
    rw [← congrFun hJ x]
    exact J.isometry x v w
  have hc := closed_of_global_parallel CurvedMapEnergy.roundMetric hg (by
    have h := J.parallel
    rw [hJ] at h
    exact h)
  refine ⟨hg, hc, localParallel_of_closed _ hg hc, fun z => congrFun hJ.symm z, ?_, ?_,
    J, hJ, ?_⟩
  · change CurvedMapEnergy.roundMetric.inner 0 (1 : ℂ) (1 : ℂ) = 4
    rw [CurvedMapEnergy.roundMetric_inner]
    norm_num
  · change CurvedMapEnergy.roundMetric.inner 1 (1 : ℂ) (1 : ℂ) = 1
    rw [CurvedMapEnergy.roundMetric_inner]
    norm_num
  · exact CurvedMapEnergy.plane_holomorphic _ _ _ _ _ (contDiff_id.pow 2)


/-- The inhabited zero-dimensional original model retains genuine native metric data. -/
theorem zero_dimension_consumer : ZeroDimensionConsumer := by
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  have hz (x : E) (v : TangentSpace 𝓘(ℝ, E) x) : v = 0 := by
    change (show E from v) = 0
    ext i
    exact Fin.elim0 i
  let : ∀ x : E, Subsingleton (TangentSpace 𝓘(ℝ, E) x) :=
    fun x => ⟨fun v w => (hz x v).trans (hz x w).symm⟩
  have hg : Hermitian g := by
    intro x v w
    have hv : v = 0 := Subsingleton.elim _ _
    have hw : w = 0 := Subsingleton.elim _ _
    simp [hv, hw]
  have hf : ComplexManifold.canonicalFundamentalForm g = 0 := by
    ext x v
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  have hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0
      := by
    ext x v
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  exact ⟨inferInstance, hg, hf, hc, localParallel_of_closed g hg hc,
    fun _ _ => Subsingleton.elim _ _, parallelComplexStructure g hg hc, rfl⟩

/-- The separate empty original manifold has a produced metric and canonical record. -/
theorem empty_consumer : EmptyConsumer := by
  let : TopologicalSpace Empty := ⊥
  let : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  let : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  let g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty := {
    inner := fun x => nomatch x
    symm := fun x => nomatch x
    pos := fun x => nomatch x
    isVonNBounded := fun x => nomatch x
    contMDiff := fun x => nomatch x }
  have hg : Hermitian g := fun x => nomatch x
  have hf : ComplexManifold.canonicalFundamentalForm g = 0 := by
    ext x
    exact x.elim
  have hc : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0
      := by
    ext x
    exact x.elim
  exact ⟨g, hg, hf, hc, localParallel_of_closed g hg hc,
    parallelComplexStructure g hg hc, rfl⟩


private theorem model_metric_eval_differentiable (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (x b c : ℂ) : DifferentiableAt ℝ (fun y => g.inner y b c) x := by
  have hd := chartMetricBilin_differentiableAt g x (z := x) (by simp [mfld_simps])
  have hh := (hd.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  simp only [chartMetric_model] at hh
  exact hh

private theorem modelPullInner_fst (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (x v w : ℂ × ℂ) : localPullInner (I := 𝓘(ℝ, ℂ × ℂ)) g Prod.fst x v w =
      g.inner x.1 v.1 w.1 := by
  erw [localPullInner_apply, mfderiv_eq_fderiv, fderiv_fst]
  rfl

private theorem modelPullInner_snd (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (x v w : ℂ × ℂ) : localPullInner (I := 𝓘(ℝ, ℂ × ℂ)) g Prod.snd x v w =
      g.inner x.2 v.2 w.2 := by
  erw [localPullInner_apply, mfderiv_eq_fderiv, fderiv_snd]
  rfl

/-- The physical product metric on the original self-charted complex product.
The native product construction supplies all positivity and smoothness data. -/
def modelProductMetric (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) :
    SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) where
  inner := (g.prod h).inner
  symm := (g.prod h).symm
  pos := (g.prod h).pos
  isVonNBounded := (g.prod h).isVonNBounded
  contMDiff := by
    have H :=
      (contMDiff_localPullInner (I := 𝓘(ℝ, ℂ × ℂ)) (J := 𝓘(ℝ, ℂ))
        g Prod.fst contDiff_fst.contMDiff).add_section
      (contMDiff_localPullInner (I := 𝓘(ℝ, ℂ × ℂ)) (J := 𝓘(ℝ, ℂ))
        h Prod.snd contDiff_snd.contMDiff)
    convert! H using 1
    funext x
    congr 1
    ext v w
    erw [SmoothRiemannianMetric.prod_inner]
    change g.inner x.1 v.1 w.1 + h.inner x.2 v.2 w.2 =
      localPullInner (I := 𝓘(ℝ, ℂ × ℂ)) g Prod.fst x v w +
      localPullInner (I := 𝓘(ℝ, ℂ × ℂ)) h Prod.snd x v w
    exact congrArg₂ (· + ·) (modelPullInner_fst g x v w).symm
      (modelPullInner_snd h x v w).symm

/-- Exact product inner product, in the original model tangent fibers. -/
theorem modelProductMetric_inner (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (x a b : ℂ × ℂ) : (modelProductMetric g h).inner x a b =
      g.inner x.1 a.1 b.1 + h.inner x.2 a.2 b.2 := by
  exact SmoothRiemannianMetric.prod_inner g h x a b

private theorem product_metric_derivative
    (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (x a b c : ℂ × ℂ) :
    fderiv ℝ (fun y : ℂ × ℂ => (modelProductMetric g h).inner y b c) x a =
      fderiv ℝ (fun y => g.inner y b.1 c.1) x.1 a.1 +
      fderiv ℝ (fun y => h.inner y b.2 c.2) x.2 a.2 := by
  have hg := model_metric_eval_differentiable g x.1 b.1 c.1
  have hh := model_metric_eval_differentiable h x.2 b.2 c.2
  have he : (fun y : ℂ × ℂ => (modelProductMetric g h).inner y b c) =
      fun y => g.inner y.1 b.1 c.1 + h.inner y.2 b.2 c.2 := by
    funext y
    exact modelProductMetric_inner g h y b c
  rw [he]
  erw [fderiv_add (hg.comp x differentiableAt_fst) (hh.comp x differentiableAt_snd),
    fderiv_comp x hg differentiableAt_fst, fderiv_comp x hh differentiableAt_snd]
  erw [fderiv_fst, fderiv_snd]
  rfl

private theorem product_closed
    (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (hg : Hermitian g) (hh : Hermitian h)
    (hp : Hermitian (modelProductMetric g h))
    (cg : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0)
    (ch : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm h) = 0) :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm
        (modelProductMetric g h)) = 0 := by
  apply ContMDiffSection.ext
  intro x
  ext v
  have hv : v = ![v 0,v 1,v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change DifferentialForm.exteriorDerivative
    (ComplexManifold.canonicalFundamentalForm (modelProductMetric g h)) x ![v 0,v 1,v 2] = 0
  erw [exteriorDerivative_model (modelProductMetric g h) hp]
  erw [product_metric_derivative, product_metric_derivative, product_metric_derivative]
  have eg := exteriorDerivative_model g hg x.1 (v 0).1 (v 1).1 (v 2).1
  have eh := exteriorDerivative_model h hh x.2 (v 0).2 (v 1).2 (v 2).2
  rw [cg] at eg
  rw [ch] at eh
  change 0 = _ at eg eh
  change
    fderiv ℝ (fun y => g.inner y (Complex.I • (v 1).1) (v 2).1) x.1 (v 0).1 +
    fderiv ℝ (fun y => h.inner y (Complex.I • (v 1).2) (v 2).2) x.2 (v 0).2 +
    (fderiv ℝ (fun y => g.inner y (Complex.I • (v 2).1) (v 0).1) x.1 (v 1).1 +
    fderiv ℝ (fun y => h.inner y (Complex.I • (v 2).2) (v 0).2) x.2 (v 1).2) +
    (fderiv ℝ (fun y => g.inner y (Complex.I • (v 0).1) (v 1).1) x.1 (v 2).1 +
    fderiv ℝ (fun y => h.inner y (Complex.I • (v 0).2) (v 1).2) x.2 (v 2).2) = (0 : ℝ)
  linarith

open private plane_real_inner from RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy

private theorem plane_I_isometry (v w : ℂ) :
    inner ℝ (Complex.I * v) (Complex.I * w) = inner ℝ v w := by
  simp only [plane_real_inner, Complex.I_mul]
  ring

private theorem riemann_metric_transport
    (I J : ModelWithCorners ℝ (ℂ × ℂ) (ℂ × ℂ))
    (C D : ChartedSpace (ℂ × ℂ) (ℂ × ℂ)) (hI : I = J) (hC : C = D)
    (sI : letI := C; IsManifold I ∞ (ℂ × ℂ))
    (sJ : letI := D; IsManifold J ∞ (ℂ × ℂ))
    (bI : letI := C; BoundarylessManifold I (ℂ × ℂ))
    (bJ : letI := D; BoundarylessManifold J (ℂ × ℂ))
    (g : letI := C; letI := sI; SmoothRiemannianMetric I (ℂ × ℂ))
    (h : letI := D; letI := sJ; SmoothRiemannianMetric J (ℂ × ℂ))
    (hi : ∀ (x v w : ℂ × ℂ),
      (letI := C; letI := sI; g.inner x v w) =
      (letI := D; letI := sJ; h.inner x v w))
    (x a b c : ℂ × ℂ) :
    (letI := C; letI := sI; letI := bI;
      (show ℂ × ℂ from riemannOp (LeviCivita g) x a b c)) =
    (letI := D; letI := sJ; letI := bJ;
      (show ℂ × ℂ from riemannOp (LeviCivita h) x a b c)) := by
  subst J
  subst D
  let := C
  let := sI
  have he : g = h := SmoothRiemannianMetric.ext_inner hi
  subst h
  rfl

private theorem modelProductMetric_riemann
    (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (x a b c : ℂ × ℂ) :
    riemannOp (LeviCivita (modelProductMetric g h)) x a b c =
      (riemannOp (LeviCivita g) x.1 a.1 b.1 c.1,
       riemannOp (LeviCivita h) x.2 a.2 b.2 c.2) := by
  have he := riemann_metric_transport 𝓘(ℝ, ℂ × ℂ)
    (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (chartedSpaceSelf (ℂ × ℂ)) (prodChartedSpace ℂ ℂ ℂ ℂ)
    modelWithCornersSelf_prod chartedSpaceSelf_prod.symm
    (by infer_instance)
    (IsManifold.prod (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) ℂ ℂ)
    (by infer_instance)
    (ModelWithCorners.BoundarylessManifold.prod (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)))
    (modelProductMetric g h) (g.prod h) (fun _ _ _ => rfl) x a b c
  exact he.trans (riemannOp_productMetric g h x a b c)

/-- The curved round-times-flat metric in complex dimension two is genuinely Kähler. -/
theorem product_consumer : ProductConsumer := by
  let g := CurvedMapEnergy.roundMetric
  let h := euclideanMetric (E := ℂ)
  let p : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) := modelProductMetric g h
  have hg : Hermitian g := round_consumer.1
  have hh : Hermitian h := by
    intro x v w
    erw [canonicalJ_model, canonicalJ_model]
    change inner ℝ ((show ℂ from Complex.I * (show ℂ from v))) ((show ℂ from Complex.I * (show ℂ
        from w))) = inner ℝ (v : ℂ) (w : ℂ)
    exact plane_I_isometry v w
  have hp : Hermitian p := by
    intro x v w
    erw [canonicalJ_model, canonicalJ_model, modelProductMetric_inner,
      modelProductMetric_inner]
    have h1 := hg x.1 v.1 w.1
    have h2 := hh x.2 v.2 w.2
    erw [canonicalJ_model, canonicalJ_model] at h1 h2
    exact congrArg₂ (· + ·) h1 h2
  have ch : DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm h) = 0
      := by
    apply ContMDiffSection.ext
    intro x
    ext v
    have hv : v = ![v 0,v 1,v 2] := by ext i; fin_cases i <;> rfl
    rw [hv]
    erw [exteriorDerivative_model h hh]
    change fderiv ℝ (fun _ : ℂ => _) x _ + fderiv ℝ (fun _ : ℂ => _) x _ +
      fderiv ℝ (fun _ : ℂ => _) x _ = (0 : ℝ)
    change fderiv ℝ (fun _ : ℂ => inner ℝ (Complex.I • (show ℂ from v 1)) (show ℂ from v 2)) x (v
        0) +
      fderiv ℝ (fun _ : ℂ => inner ℝ (Complex.I • (show ℂ from v 2)) (show ℂ from v 0)) x (v 1) +
      fderiv ℝ (fun _ : ℂ => inner ℝ (Complex.I • (show ℂ from v 0)) (show ℂ from v 1)) x (v 2) = 0
    simp only [Fin.isValue, fderiv_fun_const, Pi.zero_apply, FunLike.coe_zero]
    change (0 : ℝ) + 0 + 0 = 0
    norm_num
  have cp := product_closed g h hg hh hp round_consumer.2.1 ch
  refine ⟨p, ?_, hp, cp, localParallel_of_closed p hp cp, ?_,
    parallelComplexStructure p hp cp, rfl⟩
  · intro z v w
    change (modelProductMetric g h).inner z v w = _
    erw [modelProductMetric_inner, CurvedMapEnergy.roundMetric_inner]
    rfl
  · change riemannOp (LeviCivita (modelProductMetric g h)) (0 : ℂ × ℂ)
      (show ℂ × ℂ from (1,0)) (show ℂ × ℂ from (Complex.I,0))
      (show ℂ × ℂ from (Complex.I,0)) = (show ℂ × ℂ from (4,0))
    erw [modelProductMetric_riemann]
    apply Prod.ext
    · change riemannOp (LeviCivita CurvedMapEnergy.roundMetric) (0 : ℂ)
        (1 : ℂ) Complex.I Complex.I = (4 : ℂ)
      erw [CurvedMapEnergy.roundMetric_riemann, CurvedMapEnergy.roundMetric_inner,
        CurvedMapEnergy.roundMetric_inner]
      norm_num [plane_real_inner]
      rfl
    · change riemannOp (LeviCivita h) (0 : ℂ) (0 : ℂ) (0 : ℂ) (0 : ℂ) = (0 : ℂ)
      exact map_zero _

private def nonclosedMetric : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  Geometry.Metric.conformalMetricOfContDiff (modelProductMetric (euclideanMetric (E := ℂ))
    (euclideanMetric (E := ℂ))) (fun z => z.1.re)
    ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).contDiff).contMDiff

private theorem nonclosedMetric_inner (x a b : ℂ × ℂ) :
    nonclosedMetric.inner x a b =
      Real.exp (2 * x.1.re) * (inner ℝ a.1 b.1 + inner ℝ a.2 b.2) := by
  erw [Geometry.Metric.conformalMetricOfContDiff_inner, modelProductMetric_inner]
  rfl

private theorem nonclosedMetric_hermitian : Hermitian nonclosedMetric := by
  intro x v w
  erw [canonicalJ_model, canonicalJ_model, nonclosedMetric_inner, nonclosedMetric_inner]
  change Real.exp (2*x.1.re) *
    (inner ℝ (Complex.I * (show ℂ from v.1)) (Complex.I * (show ℂ from w.1)) +
     inner ℝ (Complex.I * (show ℂ from v.2)) (Complex.I * (show ℂ from w.2))) = _
  rw [plane_I_isometry, plane_I_isometry]

private theorem nonclosedMetric_derivative (x a b c : ℂ × ℂ) :
    fderiv ℝ (fun y : ℂ × ℂ => nonclosedMetric.inner y b c) x a =
      Real.exp (2*x.1.re) * 2 * a.1.re * (inner ℝ b.1 c.1 + inner ℝ b.2 c.2) := by
  have he : (fun y : ℂ × ℂ => nonclosedMetric.inner y b c) =
      fun y => Real.exp (2*y.1.re) * (inner ℝ b.1 c.1 + inner ℝ b.2 c.2) :=
    funext fun y => nonclosedMetric_inner y b c
  let L : (ℂ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hd := (((L.hasFDerivAt (x := x)).const_mul 2).exp).mul_const
    (inner ℝ b.1 c.1 + inner ℝ b.2 c.2)
  rw [he]
  have hv := congrArg (fun T => T a) hd.fderiv
  change fderiv ℝ (fun y => Real.exp (2*y.1.re) * (inner ℝ b.1 c.1 + inner ℝ b.2 c.2)) x a = _ at hv
  rw [hv]
  change (inner ℝ b.1 c.1 + inner ℝ b.2 c.2) * (Real.exp (2*x.1.re) * (2*a.1.re)) = _
  ring

private theorem nonclosedMetric_domega (x a b c : ℂ × ℂ) :
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm nonclosedMetric)
      x ![a,b,c] = Real.exp (2*x.1.re) * 2 *
      (a.1.re * (inner ℝ (Complex.I*b.1) c.1 + inner ℝ (Complex.I*b.2) c.2) +
       b.1.re * (inner ℝ (Complex.I*c.1) a.1 + inner ℝ (Complex.I*c.2) a.2) +
       c.1.re * (inner ℝ (Complex.I*a.1) b.1 + inner ℝ (Complex.I*a.2) b.2)) := by
  erw [exteriorDerivative_model nonclosedMetric nonclosedMetric_hermitian,
    nonclosedMetric_derivative, nonclosedMetric_derivative, nonclosedMetric_derivative]
  change Real.exp (2*x.1.re) * 2 * a.1.re *
      (inner ℝ (Complex.I*b.1) c.1 + inner ℝ (Complex.I*b.2) c.2) +
    Real.exp (2*x.1.re) * 2 * b.1.re *
      (inner ℝ (Complex.I*c.1) a.1 + inner ℝ (Complex.I*c.2) a.2) +
    Real.exp (2*x.1.re) * 2 * c.1.re *
      (inner ℝ (Complex.I*a.1) b.1 + inner ℝ (Complex.I*a.2) b.2) = _
  ring

private theorem nonclosedMetric_defect :
    covariantJ nonclosedMetric firstRealField (0 : ℂ × ℂ) (modelVector 0 (0,1)) =
      modelVector 0 (0,-Complex.I) := by
  apply Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq nonclosedMetric
  intro z
  have hY : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞
      (fun y => (⟨y, firstRealField y⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have ht := canonical_jet_identity nonclosedMetric nonclosedMetric_hermitian firstRealField
    (0 : ℂ × ℂ) hY.contMDiffAt (modelVector 0 (0,1)) z
  erw [canonicalJ_model, canonicalJ_model, canonicalJ_model] at ht
  change 2 * nonclosedMetric.inner 0
      (covariantJ nonclosedMetric firstRealField 0 (modelVector 0 (0,1))) z =
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm nonclosedMetric)
      (0 : ℂ × ℂ) ![(show ℂ × ℂ from Complex.I • (show ℂ × ℂ from z)),
        (show ℂ × ℂ from Complex.I • (0,1)),(show ℂ × ℂ from (1,0))] -
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm nonclosedMetric)
      (0 : ℂ × ℂ) ![(show ℂ × ℂ from Complex.I • (1,0)),
        (show ℂ × ℂ from Complex.I • (0,1)),(show ℂ × ℂ from z)] at ht
  erw [nonclosedMetric_domega, nonclosedMetric_domega] at ht
  have hn := nonclosedMetric_inner (0 : ℂ × ℂ) (0,-Complex.I) (show ℂ × ℂ from z)
  erw [hn]
  norm_num [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    plane_real_inner, Complex.mul_re, Complex.mul_im] at ht ⊢
  change _ = (Complex.I * (show ℂ from z.2)).re at ht
  simpa [Complex.mul_re] using ht

/-- The genuinely nonclosed integrable Hermitian model detects both the unnormalized
three-form coefficient and the actual nonzero Levi-Civita J defect. -/
theorem nonclosed_consumer : NonclosedConsumer := by
  have hd : DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm nonclosedMetric) (0 : ℂ × ℂ)
      ![modelVector 0 (1,0),modelVector 0 (0,1),modelVector 0 (0,Complex.I)] = 2 := by
    change DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm nonclosedMetric) (0 : ℂ × ℂ)
      ![(show ℂ × ℂ from (1,0)), (show ℂ × ℂ from (0,1)),
        (show ℂ × ℂ from (0,Complex.I))] = 2
    erw [nonclosedMetric_domega]
    norm_num [plane_real_inner]
  have hn : DifferentialForm.exteriorDerivative
      (ComplexManifold.canonicalFundamentalForm nonclosedMetric) ≠ 0 := by
    intro hz
    rw [hz] at hd
    change (0 : ℝ) = 2 at hd
    norm_num at hd
  exact ⟨nonclosedMetric, nonclosedMetric_inner, nonclosedMetric_hermitian, hd,
    nonclosedMetric_defect, hn, fun hp => hn ((closed_iff_localParallel _
        nonclosedMetric_hermitian).mpr hp)⟩

/-- All five original positive, negative and degenerate native geometric consumers. -/
theorem consumer_contract : ConsumerContract :=
  ⟨round_consumer, product_consumer, nonclosed_consumer, zero_dimension_consumer, empty_consumer⟩

/-- Complete original geometry, canonical holomorphic-map join, and every genuine consumer. -/
theorem full_with_consumers : FullWithConsumers.{uE,uF,uM,uN} :=
  ⟨full_contract, consumer_contract⟩

end DifferentialGeometry.ComplexDifferential.CanonicalKahler
