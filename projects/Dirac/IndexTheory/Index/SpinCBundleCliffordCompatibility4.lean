import IndexTheory.Index.SpinCBundleSquareTransport4
import IndexTheory.Index.SpinCBundleSymbol4

/-!
# Clifford compatibility for the actual geometric spin-c connection

The local product rule follows from the genuine spin-c representation commutator.
The geometric specialization uses the actual Levi-Civita Cartan coefficients and
the constructed determinant connection on the original cocycle. It proves both
chiral covariant product rules on the original dependent fibers, without an
assumed connection-Clifford intertwining law.

The at-point statements accept local smooth tangent and spinor sections. Thus
local frame sections can be used without a global extension. The selected chart
index is fixed before differentiating; neighborhood equality supplies the change
of coordinates. Global smooth-section corollaries use the same carriers.
These results do not assert Green's identity, elliptic regularity, or an index.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4.BundleCliffordCompatibility4
open BundleSquareTransport4.Helpers

local notation "E4" => EuclideanSpace ℝ (Fin 4)

def positiveCliffordAction : E4 →L[ℝ] (positiveSpinors →L[ℝ] negativeSpinors) :=
  ({ toFun := fun v => (chiralSymbolPlus v).toContinuousLinearMap.restrictScalars ℝ
     map_add' := by
       intro v w
       apply ContinuousLinearMap.ext
       intro s
       exact (positiveSpinorEvaluation s).map_add v w
     map_smul' := by
       intro r v
       apply ContinuousLinearMap.ext
       intro s
       exact (positiveSpinorEvaluation s).map_smul r v } :
    E4 →ₗ[ℝ] (positiveSpinors →L[ℝ] negativeSpinors)).toContinuousLinearMap

def negativeCliffordAction : E4 →L[ℝ] (negativeSpinors →L[ℝ] positiveSpinors) :=
  ({ toFun := fun v => (chiralSymbolMinus v).toContinuousLinearMap.restrictScalars ℝ
     map_add' := by
       intro v w
       apply ContinuousLinearMap.ext
       intro s
       exact (negativeSpinorEvaluation s).map_add v w
     map_smul' := by
       intro r v
       apply ContinuousLinearMap.ext
       intro s
       exact (negativeSpinorEvaluation s).map_smul r v } :
    E4 →ₗ[ℝ] (negativeSpinors →L[ℝ] positiveSpinors)).toContinuousLinearMap

section Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Product rule for the actual Clifford action along manifold directions. -/
theorem mvfderiv_cliffordProduct
    {v : M → E4} {s : M → SpinorFiber} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, E4) v x)
    (hs : MDifferentiableAt I 𝓘(ℝ, SpinorFiber) s x) (X : TangentSpace I x) :
    mvfderiv I (fun y => cliffordAction (v y) (s y)) x X =
      cliffordAction (mvfderiv I v x X) (s x) +
        cliffordAction (v x) (mvfderiv I s x X) := by
  have hA : MDifferentiableAt I 𝓘(ℝ, SpinorFiber →L[ℝ] SpinorFiber)
      (fun y => cliffordAction (v y)) x :=
    ((cliffordAction.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hv
  have hd := congrArg (fun D => D X) (hA.mvfderiv_clm_apply hs)
  simp only [add_apply, ContinuousLinearMap.comp_apply] at hd
  rw [DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply cliffordAction hv X] at hd
  exact hd.trans (add_comm _ _)

/-- The genuine local connection product rule, before chiral restriction. -/
theorem manifold_spinConnection_clifford_compatible
    {v : M → E4} {s : M → SpinorFiber} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, E4) v x)
    (hs : MDifferentiableAt I 𝓘(ℝ, SpinorFiber) s x) (X : TangentSpace I x)
    (T : E4 →L[ℝ] E4) (hT : T ∈ skewAdjoint.submodule ℝ _) (z : ℂ) :
    mvfderiv I (fun y => cliffordAction (v y) (s y)) x X +
      spinCAction (rotationCoefficients T, z) (cliffordAction (v x) (s x)) =
      cliffordAction (mvfderiv I v x X + T (v x)) (s x) +
        cliffordAction (v x)
          (mvfderiv I s x X + spinCAction (rotationCoefficients T, z) (s x)) := by
  rw [mvfderiv_cliffordProduct hv hs X]
  have h := congrArg (fun L : SpinorFiber →L[ℝ] SpinorFiber => L (s x))
    (spinCAction_cliffordAction hT z (v x))
  change spinCAction (rotationCoefficients T, z) (cliffordAction (v x) (s x)) -
    cliffordAction (v x) (spinCAction (rotationCoefficients T, z) (s x)) =
      cliffordAction (T (v x)) (s x) at h
  rw [sub_eq_iff_eq_add.mp h]
  simp only [map_add, add_apply]
  abel

theorem mdifferentiableAt_chiralProductPlus
    {v : M → E4} {s : M → positiveSpinors} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, E4) v x)
    (hs : MDifferentiableAt I 𝓘(ℝ, positiveSpinors) s x) :
    MDifferentiableAt I 𝓘(ℝ, negativeSpinors)
      (fun y => chiralSymbolPlus (v y) (s y)) x :=
  (((positiveCliffordAction.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
    (by simp)).comp x hv).clm_apply hs

theorem mdifferentiableAt_chiralProductMinus
    {v : M → E4} {s : M → negativeSpinors} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, E4) v x)
    (hs : MDifferentiableAt I 𝓘(ℝ, negativeSpinors) s x) :
    MDifferentiableAt I 𝓘(ℝ, positiveSpinors)
      (fun y => chiralSymbolMinus (v y) (s y)) x :=
  (((negativeCliffordAction.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
    (by simp)).comp x hv).clm_apply hs

variable {ι : Type*} {C : SpinCCocycle4 I M ι}

theorem local_positive_connection_clifford (A : SpinCConnectionForms4 C)
    (i : ι) {v : M → E4} {s : M → positiveSpinors} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, E4) v x)
    (hs : MDifferentiableAt I 𝓘(ℝ, positiveSpinors) s x)
    (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    mvfderiv I (fun y => chiralSymbolPlus (v y) (s y)) x X +
      A.negativeForm i x X (chiralSymbolPlus (v x) (s x)) =
      chiralSymbolPlus (mvfderiv I v x X + A.tangentForm i x X (v x)) (s x) +
        chiralSymbolPlus (v x) (mvfderiv I s x X + A.positiveForm i x X (s x)) := by
  apply Subtype.ext
  simp only [Submodule.coe_add, chiralSymbolPlus_coe,
    mvfderiv_negative_coe (mdifferentiableAt_chiralProductPlus hv hs),
    positiveForm_coe, negativeForm_coe, mvfderiv_positive_coe hs]
  have hsfull : MDifferentiableAt I 𝓘(ℝ, SpinorFiber) (fun y => (s y : SpinorFiber)) x :=
    (((positiveSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
      (by simp)).comp x hs
  have h := manifold_spinConnection_clifford_compatible hv hsfull X
    (A.tangentForm i x X) (A.tangent_skew i x hx X) (A.determinantForm i x X)
  have he (ψ : SpinorFiber) : (A.matrixForm i x X).toEuclideanLin ψ =
      spinCAction (rotationCoefficients (A.tangentForm i x X), A.determinantForm i x X) ψ := rfl
  rw [he, he]
  simpa only [cliffordAction_apply] using h

theorem local_negative_connection_clifford (A : SpinCConnectionForms4 C)
    (i : ι) {v : M → E4} {s : M → negativeSpinors} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, E4) v x)
    (hs : MDifferentiableAt I 𝓘(ℝ, negativeSpinors) s x)
    (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    mvfderiv I (fun y => chiralSymbolMinus (v y) (s y)) x X +
      A.positiveForm i x X (chiralSymbolMinus (v x) (s x)) =
      chiralSymbolMinus (mvfderiv I v x X + A.tangentForm i x X (v x)) (s x) +
        chiralSymbolMinus (v x) (mvfderiv I s x X + A.negativeForm i x X (s x)) := by
  apply Subtype.ext
  simp only [Submodule.coe_add, chiralSymbolMinus_coe,
    mvfderiv_positive_coe (mdifferentiableAt_chiralProductMinus hv hs),
    negativeForm_coe, positiveForm_coe, mvfderiv_negative_coe hs]
  have hsfull : MDifferentiableAt I 𝓘(ℝ, SpinorFiber) (fun y => (s y : SpinorFiber)) x :=
    (((negativeSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
      (by simp)).comp x hs
  have h := manifold_spinConnection_clifford_compatible hv hsfull X
    (A.tangentForm i x X) (A.tangent_skew i x hx X) (A.determinantForm i x X)
  have he (ψ : SpinorFiber) : (A.matrixForm i x X).toEuclideanLin ψ =
      spinCAction (rotationCoefficients (A.tangentForm i x X), A.determinantForm i x X) ψ := rfl
  rw [he, he]
  simpa only [cliffordAction_apply] using h

end Manifold
section Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)

/-- Actual tangent-section coordinates in a smooth metric coframe are smooth. -/
theorem contMDiffAt_metricCoframe_section
    (q : ∀ y : M, MetricTangentCoframe g y) {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {Y : ∀ y : M, TangentSpace I y} {x : M} (hx : x ∈ U)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, E4) ∞ (fun y => (q y).toContinuousLinearEquiv g (Y y)) x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  have hq' : ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, (q y).symm u⟩ : TangentBundle I M)) U := hq
  have hco := LinearIsometryEquiv.contMDiffOn_coframe hq'
  have hh := ((hco (⟨x, Y x⟩ : TangentBundle I M) hx).comp x hY.contMDiffWithinAt
    (fun y (hy : y ∈ U) => hy)).contMDiffAt (hU.mem_nhds hx)
  exact hh.snd

variable {ι : Type*} {C : SpinCCocycle4 I M ι}

/-- The original bundle Clifford action with the actual metric tangent norm. -/
def metricCliffordPlus (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (x : M) (Y : TangentSpace I x) (s : C.positiveCore.Fiber x) : C.negativeCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  C.bundleCliffordPlus q x Y s

/-- The original opposite action, on the same actual chiral fibers. -/
def metricCliffordMinus (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (x : M) (Y : TangentSpace I x) (s : C.negativeCore.Fiber x) : C.positiveCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  C.bundleCliffordMinus q x Y s

theorem metricCliffordPlus_localTriv
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q) (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (Y : TangentSpace I x) (s : C.positiveCore.Fiber x) :
    (C.negativeCore.localTriv i ⟨x, metricCliffordPlus g q x Y s⟩).2 =
      chiralSymbolPlus ((q i x).toContinuousLinearEquiv g Y)
        (C.positiveCore.localTriv i ⟨x, s⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact C.bundleCliffordPlus_localTriv q hmatch i x hx Y s

theorem metricCliffordMinus_localTriv
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q) (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (Y : TangentSpace I x) (s : C.negativeCore.Fiber x) :
    (C.positiveCore.localTriv i ⟨x, metricCliffordMinus g q x Y s⟩).2 =
      chiralSymbolMinus ((q i x).toContinuousLinearEquiv g Y)
        (C.negativeCore.localTriv i ⟨x, s⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact C.bundleCliffordMinus_localTriv q hmatch i x hx Y s

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffAt_metricCliffordPlus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ∀ y : M, TangentSpace I y)
    (s : ∀ y : M, C.positiveCore.Fiber y) (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, metricCliffordPlus g q y (Y y) (s y)⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) x := by
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  apply ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hs : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
      (coreChartCoordinates C.positiveRealCore i s) x :=
    ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mp hs
  have hv := contMDiffAt_metricCoframe_section g (q i) (C.isOpen_baseSet i)
    (hq i) hx hY
  have hp := (((positiveCliffordAction.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hv).clm_apply hs)
  apply hp.congr_of_eventuallyEq
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact metricCliffordPlus_localTriv g q hmatch i hy (Y y) (s y)

set_option backward.isDefEq.respectTransparency false in
theorem contMDiff_metricCliffordPlus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, metricCliffordPlus g q y (Y y) (s y)⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  intro x
  exact contMDiffAt_metricCliffordPlus g q hmatch hq Y s x (Y.contMDiff x) (s.contMDiff x)

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffAt_metricCliffordMinus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ∀ y : M, TangentSpace I y)
    (s : ∀ y : M, C.negativeCore.Fiber y) (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, metricCliffordMinus g q y (Y y) (s y)⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) x := by
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  apply ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hs : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞
      (coreChartCoordinates C.negativeRealCore i s) x :=
    ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mp hs
  have hv := contMDiffAt_metricCoframe_section g (q i) (C.isOpen_baseSet i)
    (hq i) hx hY
  have hp := (((negativeCliffordAction.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hv).clm_apply hs)
  apply hp.congr_of_eventuallyEq
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact metricCliffordMinus_localTriv g q hmatch i hy (Y y) (s y)

set_option backward.isDefEq.respectTransparency false in
theorem contMDiff_metricCliffordMinus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, metricCliffordMinus g q y (Y y) (s y)⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  intro x
  exact contMDiffAt_metricCliffordMinus g q hmatch hq Y s x (Y.contMDiff x) (s.contMDiff x)


variable [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless]

set_option backward.isDefEq.respectTransparency false in
theorem geometricCovariantDerivative_cliffordPlus_at
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ∀ y : M, TangentSpace I y)
    (s : ∀ y : M, C.positiveCore.Fiber y)
    (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (X : TangentSpace I x) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    A.negativeCovariantDerivative (fun y => metricCliffordPlus g q y (Y y) (s y)) x X =
      metricCliffordPlus g q x (LeviCivita g Y x X) (s x) +
        metricCliffordPlus g q x (Y x) (A.positiveCovariantDerivative s x X) := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let e := (C.negativeCore.localTriv i).continuousLinearEquivAt ℂ x hx
  apply e.injective
  rw [map_add]
  change (C.negativeCore.localTriv i ⟨x, A.negativeCovariantDerivative _ x X⟩).2 =
    (C.negativeCore.localTriv i ⟨x, metricCliffordPlus g q x (LeviCivita g Y x X) (s x)⟩).2 +
      (C.negativeCore.localTriv i ⟨x, metricCliffordPlus g q x (Y x)
        (A.positiveCovariantDerivative s x X)⟩).2
  rw [A.negativeCovariantDerivative_localFormula
    ((contMDiffAt_metricCliffordPlus g q hmatch hq Y s x hY hs).mdifferentiableAt (by simp)) i hx X,
    metricCliffordPlus_localTriv g q hmatch i hx,
    metricCliffordPlus_localTriv g q hmatch i hx,
    A.positiveCovariantDerivative_localFormula (hs |>.mdifferentiableAt (by simp)) i hx X]
  have he : coreChartCoordinates C.negativeRealCore i
      (fun y => metricCliffordPlus g q y (Y y) (s y)) =ᶠ[𝓝 x]
      (fun y => chiralSymbolPlus ((q i y).toContinuousLinearEquiv g (Y y))
        (coreChartCoordinates C.positiveRealCore i s y)) := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
    exact metricCliffordPlus_localTriv g q hmatch i hy (Y y) (s y)
  rw [show mvfderiv I (coreChartCoordinates C.negativeRealCore i
      (fun y => metricCliffordPlus g q y (Y y) (s y))) x X =
      mvfderiv I (fun y => chiralSymbolPlus ((q i y).toContinuousLinearEquiv g (Y y))
        (coreChartCoordinates C.positiveRealCore i s y)) x X from
      by
        unfold mvfderiv
        rw [he.mfderiv_eq]
        rfl,
    he.eq_of_nhds]
  have hv := (contMDiffAt_metricCoframe_section g (q i) (C.isOpen_baseSet i)
    (hq i) hx (hY)).mdifferentiableAt (by simp)
  have hs := mdifferentiableAt_coreChartCoordinates C.positiveRealCore
    (hs |>.mdifferentiableAt (by simp)) i hx
  have hc := local_positive_connection_clifford A i hv hs hx X
  have hLC := leviCivitaCartanForm_covariantDerivative g (q i)
    (fun u => ((hq i u x hx).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).of_le (by simp))
    (hY |>.mdifferentiableAt (by simp)) X
  rw [hLC]
  exact hc

set_option backward.isDefEq.respectTransparency false in
theorem geometricCovariantDerivative_cliffordPlus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (x : M) (X : TangentSpace I x) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    A.negativeCovariantDerivative (fun y => metricCliffordPlus g q y (Y y) (s y)) x X =
      metricCliffordPlus g q x (LeviCivita g Y x X) (s x) +
        metricCliffordPlus g q x (Y x) (A.positiveCovariantDerivative s x X) := by
  exact geometricCovariantDerivative_cliffordPlus_at g q hmatch hq Y s x
    (Y.contMDiff x) (s.contMDiff x) X

set_option backward.isDefEq.respectTransparency false in
theorem geometricCovariantDerivative_cliffordMinus_at
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ∀ y : M, TangentSpace I y)
    (s : ∀ y : M, C.negativeCore.Fiber y)
    (x : M)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (X : TangentSpace I x) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    A.positiveCovariantDerivative (fun y => metricCliffordMinus g q y (Y y) (s y)) x X =
      metricCliffordMinus g q x (LeviCivita g Y x X) (s x) +
        metricCliffordMinus g q x (Y x) (A.negativeCovariantDerivative s x X) := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let e := (C.positiveCore.localTriv i).continuousLinearEquivAt ℂ x hx
  apply e.injective
  rw [map_add]
  change (C.positiveCore.localTriv i ⟨x, A.positiveCovariantDerivative _ x X⟩).2 =
    (C.positiveCore.localTriv i ⟨x, metricCliffordMinus g q x (LeviCivita g Y x X) (s x)⟩).2 +
      (C.positiveCore.localTriv i ⟨x, metricCliffordMinus g q x (Y x)
        (A.negativeCovariantDerivative s x X)⟩).2
  rw [A.positiveCovariantDerivative_localFormula
    ((contMDiffAt_metricCliffordMinus g q hmatch hq Y s x hY hs).mdifferentiableAt (by simp)) i hx X,
    metricCliffordMinus_localTriv g q hmatch i hx,
    metricCliffordMinus_localTriv g q hmatch i hx,
    A.negativeCovariantDerivative_localFormula (hs |>.mdifferentiableAt (by simp)) i hx X]
  have he : coreChartCoordinates C.positiveRealCore i
      (fun y => metricCliffordMinus g q y (Y y) (s y)) =ᶠ[𝓝 x]
      (fun y => chiralSymbolMinus ((q i y).toContinuousLinearEquiv g (Y y))
        (coreChartCoordinates C.negativeRealCore i s y)) := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
    exact metricCliffordMinus_localTriv g q hmatch i hy (Y y) (s y)
  rw [show mvfderiv I (coreChartCoordinates C.positiveRealCore i
      (fun y => metricCliffordMinus g q y (Y y) (s y))) x X =
      mvfderiv I (fun y => chiralSymbolMinus ((q i y).toContinuousLinearEquiv g (Y y))
        (coreChartCoordinates C.negativeRealCore i s y)) x X from
      by
        unfold mvfderiv
        rw [he.mfderiv_eq]
        rfl,
    he.eq_of_nhds]
  have hv := (contMDiffAt_metricCoframe_section g (q i) (C.isOpen_baseSet i)
    (hq i) hx (hY)).mdifferentiableAt (by simp)
  have hs := mdifferentiableAt_coreChartCoordinates C.negativeRealCore
    (hs |>.mdifferentiableAt (by simp)) i hx
  have hc := local_negative_connection_clifford A i hv hs hx X
  have hLC := leviCivitaCartanForm_covariantDerivative g (q i)
    (fun u => ((hq i u x hx).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).of_le (by simp))
    (hY |>.mdifferentiableAt (by simp)) X
  rw [hLC]
  exact hc

set_option backward.isDefEq.respectTransparency false in
theorem geometricCovariantDerivative_cliffordMinus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (Y : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (x : M) (X : TangentSpace I x) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    A.positiveCovariantDerivative (fun y => metricCliffordMinus g q y (Y y) (s y)) x X =
      metricCliffordMinus g q x (LeviCivita g Y x X) (s x) +
        metricCliffordMinus g q x (Y x) (A.negativeCovariantDerivative s x X) := by
  exact geometricCovariantDerivative_cliffordMinus_at g q hmatch hq Y s x
    (Y.contMDiff x) (s.contMDiff x) X


end Metric

end IndexTheory.Index.Spin4.BundleCliffordCompatibility4
