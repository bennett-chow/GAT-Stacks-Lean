module

public import DGExt.Geometry.Flow.RicciFlow.Stability.Spacetime
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel.Defs
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
attribute [local instance] Classical.propDecidable
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Stability

/-! ## Maps between Ricci flow spacetimes, harmonic map heat flow, and
comparisons (Bamler--Kleiner, Definitions 6.13, 6.20, 7.1, 7.2) -/

theorem finrank_BKModel3 : Module.finrank ℝ BKModel3 = 3 := by
  simp [BKModel3]

theorem finrank_BKModel4 : Module.finrank ℝ BKModel4 = 4 := by
  simp [BKModel4]

/-- Identification of `Fin (finrank ℝ (Fin 3 → ℝ))` with `Fin 3`. -/
def fin3Index (i : Fin (Module.finrank ℝ BKModel3)) : Fin 3 :=
  Fin.cast finrank_BKModel3 i

def fin4OfFin3 (i : Fin (Module.finrank ℝ BKModel3)) :
    Fin (Module.finrank ℝ BKModel4) :=
  Fin.cast finrank_BKModel4.symm (Fin.castSucc (fin3Index i))

/-- The `k`-th coordinate of a tangent vector in the chart at its base point. -/
def chartVectorComp3 {N : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] {x : N}
    (v : TangentSpace BKI3 x) (k : Fin (Module.finrank ℝ BKModel3)) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis BKModel3).repr
    ((trivializationAt BKModel3 (TangentSpace BKI3) x) ⟨x, v⟩).2 k

/-- The `k`-th coordinate of an ambient tangent vector in the chart at its base. -/
def chartVectorComp4 {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X]
    [IsManifold BKI4 ∞ X] {x : X}
    (v : TangentSpace BKI4 x) (k : Fin (Module.finrank ℝ BKModel4)) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis BKModel4).repr
    ((trivializationAt BKModel4 (TangentSpace BKI4) x) ⟨x, v⟩).2 k

/-- The `i`-th coordinate of a model vector in the chart model basis.  This is
the same `modelCoord` used by `GenericTypeI.Defs.SlowBranch.chartTensionGen`,
so the tension below is in DG's chart frame rather than in the standard
coordinates of the model. -/
def modelCoord3 (v : BKModel3) (i : Fin (Module.finrank ℝ BKModel3)) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis BKModel3).repr v i

/-- The chart expression of the tension field of a map `χ : N → M` between
3-manifolds, equation (1330) of Bamler--Kleiner:
`Δχ^k = g^{ij} (∂_i∂_j χ^k - Γ^l_{ij} ∂_l χ^k
  + Γ^k_{ab} ∂_i χ^a ∂_j χ^b)`.

This is the specialization to `BKModel3` of
`GenericTypeI.Defs.SlowBranch.chartTensionGen`: the components `χ^k` are
`modelCoord3` in DG's `chartModelBasis`, and `partialDeriv`,
`chartInvGramMatrix` and `chartChristoffel` are all DG's
`chartBasisVecFiber` frame.  Thus all five ingredients use one frame. -/
def chartTension {N M : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] [TopologicalSpace M] [ChartedSpace BKModel3 M]
    [IsManifold BKI3 ∞ M]
    (gN : SmoothRiemannianMetric BKI3 N) (gM : SmoothRiemannianMetric BKI3 M)
    (χ : N → M) (y : N) (k : Fin (Module.finrank ℝ BKModel3)) : ℝ :=
  let z := extChartAt BKI3 y y
  let F : BKModel3 → BKModel3 := fun w =>
    extChartAt BKI3 (χ y) (χ ((extChartAt BKI3 y).symm w))
  ∑ i : Fin (Module.finrank ℝ BKModel3), ∑ j : Fin (Module.finrank ℝ BKModel3),
    DifferentialGeometry.Geometry.Operator.chartInvGramMatrix gN y y i j *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
          (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
            (fun u => modelCoord3 (F u) k) w) z
        - ∑ l : Fin (Module.finrank ℝ BKModel3),
            DifferentialGeometry.Geometry.Operator.chartChristoffel gN y i j l z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) l
                (fun u => modelCoord3 (F u) k) z
        + ∑ a : Fin (Module.finrank ℝ BKModel3),
            ∑ b : Fin (Module.finrank ℝ BKModel3),
              DifferentialGeometry.Geometry.Operator.chartChristoffel gM (χ y) a b k (F z) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
                  (fun u => modelCoord3 (F u) a) z *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
                  (fun u => modelCoord3 (F u) b) z)

/-- `chartTension` only depends on the values of the map. -/
theorem chartTension_congr {N M : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] [TopologicalSpace M] [ChartedSpace BKModel3 M]
    [IsManifold BKI3 ∞ M]
    {gN : SmoothRiemannianMetric BKI3 N} {gM : SmoothRiemannianMetric BKI3 M}
    {χ χ' : N → M} (h : ∀ z, χ z = χ' z) (y : N)
    (k : Fin (Module.finrank ℝ BKModel3)) :
    chartTension gN gM χ y k = chartTension gN gM χ' y k := by
  unfold chartTension
  simp only [h]

/-- Componentwise form of `chartTension_id_eq_zero`.  For `χ = id` the chart
representative is the identity, so in the `chartModelBasis` frame its first
derivatives are the Kronecker delta and its second derivatives vanish; the two
Christoffel sums are then the same symbol and cancel. -/
theorem chartTension_id_apply
    {N : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric BKI3 N) (x : N)
    (k : Fin (Module.finrank ℝ BKModel3)) :
    chartTension g g id x k = 0 := by
  unfold chartTension
  simp only [id_eq]
  set z : BKModel3 := extChartAt BKI3 x x
  set F : BKModel3 → BKModel3 :=
    fun w => extChartAt BKI3 x ((extChartAt BKI3 x).symm w)
  have hz : z ∈ (extChartAt BKI3 x).target :=
    (extChartAt BKI3 x).map_source (mem_extChartAt_source x)
  have htarget_open : IsOpen (extChartAt BKI3 x).target := isOpen_extChartAt_target x
  have hFz : F z = z := (extChartAt BKI3 x).right_inv hz
  have hderiv (i a : Fin (Module.finrank ℝ BKModel3)) (w : BKModel3)
      (hw : w ∈ (extChartAt BKI3 x).target) :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
        (fun u => modelCoord3 (F u) a) w = if i = a then 1 else 0 := by
    rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
    have hcongr : fderiv ℝ (fun u => modelCoord3 (F u) a) w =
        fderiv ℝ (fun u => modelCoord3 u a) w := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [htarget_open.mem_nhds hw] with v hv
      change modelCoord3 (extChartAt BKI3 x ((extChartAt BKI3 x).symm v)) a =
        modelCoord3 v a
      rw [(extChartAt BKI3 x).right_inv hv]
    rw [hcongr]
    let b : Module.Basis (Fin (Module.finrank ℝ BKModel3)) ℝ BKModel3 :=
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis BKModel3
    have hlin : (fun u : BKModel3 => modelCoord3 u a) = fun u => b.coord a u := rfl
    rw [hlin]
    have hf : fderiv ℝ (fun u : BKModel3 => b.coord a u) w =
        (b.coord a).toContinuousLinearMap := by
      change fderiv ℝ (fun u : BKModel3 => (b.coord a).toContinuousLinearMap u) w = _
      rw [(ContinuousLinearMap.hasFDerivAt (b.coord a).toContinuousLinearMap).fderiv]
    rw [hf]
    change (b.coord a) (b i) = _
    rw [Module.Basis.coord_apply]
    exact Module.Basis.repr_self_apply _ _ _
  have hsecond (i j k : Fin (Module.finrank ℝ BKModel3)) :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
        (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
          (fun u => modelCoord3 (F u) k) w) z = 0 := by
    have hconst : (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv
        (E := BKModel3) j (fun u => modelCoord3 (F u) k) w) =ᶠ[𝓝 z]
          (fun _ => if j = k then 1 else 0) := by
      filter_upwards [htarget_open.mem_nhds hz] with w hw
      rw [hderiv j k w hw]
    rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
    have hzero : fderiv ℝ (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv
        (E := BKModel3) j (fun u => modelCoord3 (F u) k) w) z = 0 := by
      rw [hconst.fderiv_eq]
      simp
    rw [hzero]
    simp
  have hsum1 (i j k : Fin (Module.finrank ℝ BKModel3)) :
      (∑ l : Fin (Module.finrank ℝ BKModel3),
          DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j l z *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) l
              (fun u => modelCoord3 (F u) k) z)
        = DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j k z := by
    have hkk : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) k
        (fun u => modelCoord3 (F u) k) z = 1 := by
      simpa using hderiv k k z hz
    rw [Finset.sum_eq_single k]
    · rw [hkk]
      ring
    · intro b _ hb
      have hbk : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) b
          (fun u => modelCoord3 (F u) k) z = 0 := by
        simpa [hb] using hderiv b k z hz
      rw [hbk]
      ring
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hsum2 (i j k : Fin (Module.finrank ℝ BKModel3)) :
      (∑ a : Fin (Module.finrank ℝ BKModel3),
          ∑ b : Fin (Module.finrank ℝ BKModel3),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g x a b k z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
                (fun u => modelCoord3 (F u) a) z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
                (fun u => modelCoord3 (F u) b) z)
        = DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j k z := by
    have hii : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
        (fun u => modelCoord3 (F u) i) z = 1 := by
      simpa using hderiv i i z hz
    rw [Finset.sum_eq_single i]
    · rw [hii]
      simp only [mul_one]
      have hjj : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
          (fun u => modelCoord3 (F u) j) z = 1 := by
        simpa using hderiv j j z hz
      rw [Finset.sum_eq_single j]
      · rw [hjj]
        ring
      · intro b _ hb
        have hjb : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
            (fun u => modelCoord3 (F u) b) z = 0 := by
          simpa [Ne.symm hb] using hderiv j b z hz
        rw [hjb]
        ring
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro a _ ha
      rw [Finset.sum_eq_zero]
      intro b _
      have hia : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
          (fun u => modelCoord3 (F u) a) z = 0 := by
        simpa [Ne.symm ha] using hderiv i a z hz
      rw [hia]
      ring
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hterm (i j k : Fin (Module.finrank ℝ BKModel3)) :
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
          (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
            (fun u => modelCoord3 (F u) k) w) z
        - ∑ l : Fin (Module.finrank ℝ BKModel3),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j l z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) l
                (fun u => modelCoord3 (F u) k) z
        + ∑ a : Fin (Module.finrank ℝ BKModel3),
            ∑ b : Fin (Module.finrank ℝ BKModel3),
              DifferentialGeometry.Geometry.Operator.chartChristoffel g x a b k (F z) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) i
                  (fun u => modelCoord3 (F u) a) z *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel3) j
                  (fun u => modelCoord3 (F u) b) z) = 0 := by
    rw [hsecond i j k, hsum1 i j k, hFz, hsum2 i j k]
    ring
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [hterm i j k, mul_zero]

/-- Non-identity sanity check: a constant map has zero tension for any pair of
metrics.  Its chart representative `F` is constant, so all its derivatives
vanish. -/
theorem chartTension_const {N M : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] [TopologicalSpace M] [ChartedSpace BKModel3 M]
    [IsManifold BKI3 ∞ M]
    (gN : SmoothRiemannianMetric BKI3 N) (gM : SmoothRiemannianMetric BKI3 M)
    (c : M) (y : N) (k : Fin (Module.finrank ℝ BKModel3)) :
    chartTension gN gM (fun _ => c) y k = 0 := by
  unfold chartTension
  simp [DifferentialGeometry.Tensor.Coordinates.partialDeriv]

/-- The tension of the identity map vanishes, in every component. -/
theorem chartTension_id_eq_zero
    {N : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric BKI3 N) (x : N) :
    chartTension g g id x = 0 :=
  funext (chartTension_id_apply g x)

/-- On a subtype, the canonical self-map `z ↦ ⟨z.1, h z⟩` is the identity, so
its tension vanishes componentwise. -/
@[simp] theorem chartTension_subtype_id_apply
    {N : Type} [TopologicalSpace N] (p : N → Prop)
    [ChartedSpace BKModel3 {x // p x}] [IsManifold BKI3 ∞ {x // p x}]
    [T2Space {x // p x}]
    (g : SmoothRiemannianMetric BKI3 {x // p x})
    (h : ∀ z : {x // p x}, p z.1) (y : {x // p x})
    (k : Fin (Module.finrank ℝ BKModel3)) :
    chartTension g g (fun z : {x // p x} => ⟨z.1, h z⟩) y k = 0 := by
  rw [show (fun z : {x // p x} => ⟨z.1, h z⟩) = id from
    funext (fun z => Subtype.ext rfl)]
  exact chartTension_id_apply g y k

/-- A map is time-preserving, Definition 6.10 (arXiv v2 lines 1388--1407). -/
def IsTimePreserving (S S' : RicciFlowSpacetime) (φ : S.Space → S'.Space) : Prop :=
  ∀ x : S.Space, S'.timeOn (φ x) = S.timeOn x

/-- A map is `a`-time-equivariant, Definition 6.10. -/
def IsATimeEquivariant (a : ℝ) (S S' : RicciFlowSpacetime)
    (φ : S.Space → S'.Space) : Prop :=
  ∃ t0 : ℝ, ∀ x : S.Space, S'.timeOn (φ x) = a * S.timeOn x + t0

@[simp] theorem isTimePreserving_id (S : RicciFlowSpacetime) :
    IsTimePreserving S S id := fun _ => rfl

theorem isATimeEquivariant_one_id (S : RicciFlowSpacetime) :
    IsATimeEquivariant 1 S S id := ⟨0, fun _ => by simp⟩


/-- The time-`t` slice of a time-equivariant map, Definition 6.11
(arXiv v2 lines 1398--1404).  For `a = 1` this is the usual time-slice. -/
def timeSliceMap (S S' : RicciFlowSpacetime) (a t t0 : ℝ) (ht : 0 ≤ t)
    (φ : S.Space → S'.Space)
    (hφ : ∀ x : S.Space, S'.timeOn (φ x) = a * S.timeOn x + t0) :
    S.Slice t → S'.Slice (a * t + t0) :=
  fun x =>
    let x' : S.Space := ⟨x.1, by
      change -S.time x.1 ≤ 0
      rw [x.2]
      linarith⟩
    ⟨φ x', by
      have h := hφ x'
      change S'.time (φ x').1 = a * S.time x'.1 + t0 at h
      rw [show S.time x'.1 = t from x.2] at h
      exact h⟩

/-- A map is `∂_t`-preserving, Definition 6.12 (arXiv v2 lines 1406--1409).
For maps between spacetimes we state it for an ambient extension `Φ` of the
map; the derivative of `Φ` sends the time vector field of the source to the
time vector field of the target. -/
def IsTimeVectorPreserving (S S' : RicciFlowSpacetime) (Φ : S.X → S'.X) : Prop :=
  ∀ x : S.X, mfderiv BKI4 BKI4 Φ x (S.timeVec x) = S'.timeVec (Φ x)

@[simp] theorem isTimeVectorPreserving_id (S : RicciFlowSpacetime) :
    IsTimeVectorPreserving S S id := by
  intro x
  simp

/-- Bamler--Kleiner's harmonic map heat flow, Definition 6.13
(arXiv v2 lines 1411--1419), for a map `χ : Y → 𝓜` with `Y ⊂ 𝓜'`.
`time_preserving` is required only on `Y`; `smooth` is smoothness on the
interior of `Y`, where the equation is asserted.  The equation is the full
ambient four-vector identity
`dχ(∂_{t'}) = ∂_t + Δ_{g'_t,g_t} χ_t`;
the tension term is the chart expression (1330), lifted from the target
time-slice to the ambient manifold.  Outside `Y` the map `χ` may be extended
arbitrarily; the equation only uses its germ on `interior Y`. -/
structure EvolvesByHarmonicMapHeatFlow (S S' : RicciFlowSpacetime)
    (χ : S'.Space → S.Space) (Y : Set S'.Space) : Prop where
  time_equivariant : ∃ t0 : ℝ, ∀ y ∈ Y, S'.timeOn y = S.timeOn (χ y) + t0
  smooth : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4)
    (modelWithCornersEuclideanHalfSpace 4) ∞ χ (interior Y)
  equation : ∀ (y : S'.Space) (hy : y ∈ interior Y),
    let t' := S'.timeOn y
    let t := S.timeOn (χ y)
    let ht' : 0 ≤ t' := S'.timeOn_nonneg y
    let ht : 0 ≤ t := S.timeOn_nonneg (χ y)
    let t0 := Classical.choose time_equivariant
    let ht0 : ∀ y ∈ Y, S'.timeOn y = S.timeOn (χ y) + t0 :=
      Classical.choose_spec time_equivariant
    letI := S'.sliceChartedSpace t' ht'
    letI := S'.sliceIsManifold t' ht'
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    let χs : S'.Slice t' → S.Slice t := fun z =>
      let zsp : S'.Space := ⟨z.1, by
        change -S'.time z.1 ≤ 0
        rw [z.2]
        linarith⟩
      if hz : zsp ∈ Y then
        ⟨χ zsp, by
          have hz' := ht0 zsp hz
          have hz'' : S'.time zsp.1 = t' := z.2
          have hyY : y ∈ Y := interior_subset hy
          have hy' := ht0 y hyY
          have hz3 : S'.timeOn zsp = t' := hz''
          change S.timeOn (χ zsp) = t
          linarith⟩
      else
        ⟨χ y, by rfl⟩
    let yT : S.Slice t := ⟨χ y, by rfl⟩
    let yS : S'.Slice t' := ⟨y.1, by rfl⟩
    let w : Fin (Module.finrank ℝ BKModel3) → ℝ := fun k =>
      chartTension (S'.sliceMetric t' ht') (S.sliceMetric t ht) χs yS k
    let tensionAmbient : TangentSpace BKI4 yT.1 :=
      mfderiv BKI3 BKI4 (fun z : S.Slice t => z.1) yT
        (∑ k : Fin (Module.finrank ℝ BKModel3),
          w k • DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := BKI3) yT k)
    RicciFlowSpacetime.spaceToAmbient S (χ y)
        (mfderiv (modelWithCornersEuclideanHalfSpace 4)
          (modelWithCornersEuclideanHalfSpace 4) χ y
          (RicciFlowSpacetime.ambientToSpace S' y (S'.timeVec y.1)))
      = S.timeVec (χ y).1 + tensionAmbient

/-- The inverse of `ambientToSpace` on a spacetime: the inclusion derivative
followed by its linear inverse is the identity. -/
theorem spaceToAmbient_ambientToSpace (S : RicciFlowSpacetime) (x : S.Space)
    (v : TangentSpace BKI4 x.1) :
    S.spaceToAmbient x (S.ambientToSpace x v) = v := by
  rw [RicciFlowSpacetime.spaceToAmbient, RicciFlowSpacetime.ambientToSpace]
  exact (LinearEquiv.ofBijective _ _).apply_symm_apply v

/-- The identity self-map of a spacetime evolves by the harmonic map heat flow:
its tension vanishes and its time derivative is the time vector field. -/
theorem evolvesByHarmonicMapHeatFlow_self (S : RicciFlowSpacetime) :
    EvolvesByHarmonicMapHeatFlow S S (fun x => x) Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨0, by intro y hy; simp⟩
  · exact contMDiff_id.contMDiffOn
  · intro y hy
    simp_all only [Set.mem_univ, dite_eq_left, chartTension_subtype_id_apply]
    have hself : mfderiv (modelWithCornersEuclideanHalfSpace 4)
        (modelWithCornersEuclideanHalfSpace 4) (fun x : S.Space => x) y =
        ContinuousLinearMap.id ℝ
          (TangentSpace (modelWithCornersEuclideanHalfSpace 4) y) := by
      rw [show (fun x : S.Space => x) = id from rfl]
      exact mfderiv_id
    rw [hself, ContinuousLinearMap.id_apply, spaceToAmbient_ambientToSpace]
    simp only [zero_smul, map_zero, Finset.sum_const_zero, add_zero]

/-- The identity map evolves by the harmonic map heat flow: the sanity
theorem for Definition 6.13 (arXiv v2 lines 1411--1419). -/
theorem evolvesByHarmonicMapHeatFlow_id (S : RicciFlowSpacetime) :
    EvolvesByHarmonicMapHeatFlow S S id Set.univ :=
  evolvesByHarmonicMapHeatFlow_self S

/-! ### Ricci--DeTurck perturbations (Definition 6.20) -/

/-- The DeTurck vector field `X_g(gH)`, in the coordinate form of equation
(1431): the trace of the difference of the Levi-Civita connection of `g` and
`gH`, with the inverse metric of `gH`. -/
def IsDeTurckVectorField (S : RicciFlowSpacetime)
    (g gH : SmoothRiemannianMetric BKI4 S.X)
    (X : (x : S.X) → TangentSpace BKI4 x) : Prop :=
  ∀ x : S.X,
    X x = ∑ k : Fin (Module.finrank ℝ BKModel4),
      (∑ i : Fin (Module.finrank ℝ BKModel4),
        ∑ j : Fin (Module.finrank ℝ BKModel4),
          DifferentialGeometry.Geometry.Operator.chartInvGramMatrix gH x x i j *
            (DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j k
                (extChartAt BKI4 x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel gH x i j k
                (extChartAt BKI4 x x)))
        • DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
            (I := BKI4) x k

/-- A Ricci--DeTurck perturbation, Definition 6.20 (arXiv v2 lines
1427--1434), for an ambient metric `gH` extending `g+h` and a DeTurck vector
field `X`.  On every time slice and all spatial vectors it states
`L_{∂_t}(g+h) = -2 Ric(g+h) - L_{X_g(g+h)}(g+h)`. -/
def IsRicciDeTurckPerturbation (S : RicciFlowSpacetime)
    (gH : SmoothRiemannianMetric BKI4 S.X)
    (X : (x : S.X) → TangentSpace BKI4 x) : Prop :=
  IsDeTurckVectorField S S.metric gH X ∧
  ∀ (t : ℝ) (ht : 0 ≤ t),
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    ∀ (y : S.Slice t) (u w : TangentSpace BKI3 y),
    ambientLieDeriv gH S.timeVec y.1
        (mfderiv BKI3 BKI4 (fun z : S.Slice t => z.1) y u)
        (mfderiv BKI3 BKI4 (fun z : S.Slice t => z.1) y w)
      = -2 * ricciTensor (I := BKI3) (M := S.Slice t)
          (S.sliceMetricOf gH t ht) y u w
        - ambientLieDeriv gH X y.1
            (mfderiv BKI3 BKI4 (fun z : S.Slice t => z.1) y u)
            (mfderiv BKI3 BKI4 (fun z : S.Slice t => z.1) y w)

/-! ### Comparison domains and comparisons (Definitions 7.1 and 7.2) -/

/-- The time-`t` slice of a subset of a spacetime. -/
def sliceSet (S : RicciFlowSpacetime) (X : Set S.Space) (t : ℝ) : Set (S.Slice t) :=
  {z | ∃ h : 0 ≤ S.time z.1, (⟨z.1, by
    change -S.time z.1 ≤ 0
    linarith⟩ : S.Space) ∈ X}

/-- The ambient spacetime points whose slice coordinate lies in `X`. -/
def sliceSetToSpace (S : RicciFlowSpacetime) (t : ℝ) (X : Set (S.Slice t)) :
    Set S.Space :=
  {x | ∃ z : S.Slice t, z ∈ X ∧ x.1 = z.1}

def IsConnectedComponent {α : Type} [TopologicalSpace α] (C X : Set α) : Prop :=
  C.Nonempty ∧ C ⊆ X ∧ IsPreconnected C ∧
    ∀ D : Set α, C ⊆ D → D ⊆ X → IsPreconnected D → D ⊆ C

/-- A subset of a time-`t` slice homeomorphic to the closed 3-disk. -/
def IsThreeDiskInSlice (S : RicciFlowSpacetime) (t : ℝ)
    (C : Set (S.Slice t)) : Prop :=
  Nonempty ({z : S.Slice t // z ∈ C} ≃ₜ Metric.closedBall (0 : BKModel3) 1)

/-- A subset homeomorphic to the closed 3-disk; used for extension caps and cuts
(Definition 7.1(4) and Definition 7.2(2)). -/
def IsThreeDisk (S : RicciFlowSpacetime) (X : Set S.Space) : Prop :=
  Nonempty ({x : S.Space // x ∈ X} ≃ₜ Metric.closedBall (0 : BKModel3) 1)

/-- A product domain in a Ricci flow spacetime: a subset parametrized as
`P × I` with `time = second coordinate`.  This is the product-domain
condition of Definition 7.1(2) (arXiv v2 lines 1501--1520). -/
structure ProductDomainModel (S : RicciFlowSpacetime) (N : Set S.Space) where
  P : Type
  [top : TopologicalSpace P]
  [chart : ChartedSpace (EuclideanHalfSpace 3) P]
  [smooth : IsManifold (modelWithCornersEuclideanHalfSpace 3)
    ((⊤ : ℕ∞) : WithTop ℕ∞) P]
  [t2 : T2Space P]
  [nonempty : Nonempty P]
  I : Set ℝ
  I_interval : ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b
  [chartedI : ChartedSpace (EuclideanHalfSpace 1) I]
  [smoothI : IsManifold (modelWithCornersEuclideanHalfSpace 1)
    ((⊤ : ℕ∞) : WithTop ℕ∞) I]
  Φ : P × I → S.Space
  Φ_cont : Continuous Φ
  Φ_smooth : ContMDiff
    ((modelWithCornersEuclideanHalfSpace 3).prod
      (modelWithCornersEuclideanHalfSpace 1))
    (modelWithCornersEuclideanHalfSpace 4) ∞ Φ
  time_eq : ∀ (p : P) (i : I), S.timeOn (Φ (p, i)) = i
  maps_to : ∀ (p : P) (i : I), Φ (p, i) ∈ N
  surj : ∀ x ∈ N, ∃ (p : P) (i : I), Φ (p, i) = x
  inj : Function.Injective Φ

/-- A comparison domain, Definition 7.1 (arXiv v2 lines 1501--1520). -/
structure ComparisonDomain (S : RicciFlowSpacetime) where
  J : ℕ
  t : ℕ → ℝ
  t_zero : t 0 = 0
  t_mono : ∀ j, 1 ≤ j → j ≤ J → t (j - 1) < t j
  t_nonneg : ∀ j, j ≤ J → 0 ≤ t j
  N : ℕ → Set S.Space
  N_closed : ∀ j, 1 ≤ j → j ≤ J → IsClosed (N j)
  N_slab : ∀ j, 1 ≤ j → j ≤ J →
    N j ⊆ {x : S.Space | S.timeOn x ∈ Set.Icc (t (j - 1)) (t j)}
  product : ∀ j, 1 ≤ j → j ≤ J → ProductDomainModel S (N j)
  boundary_nesting : ∀ j, 1 ≤ j → j < J → ∀ z : S.Slice (t j),
    z ∈ frontier (sliceSet S (N (j + 1)) (t j)) →
      z ∈ interior (sliceSet S (N j) (t j))
  extension_caps : ∀ j, 1 ≤ j → j < J → ∀ C : Set (S.Slice (t j)),
    IsConnectedComponent C
      (sliceSet S (N (j + 1)) (t j) \ interior (sliceSet S (N j) (t j))) →
      IsThreeDiskInSlice S (t j) C

/-- A comparison between Ricci flow spacetimes, Definition 7.2
(arXiv v2 lines 1535--1560).  Item (7) is stated for the inverse of each
`φ^j` (the Q3 reading), and the inverse is related to `φ^j` by
`ψ (φ^j x) = x` on the domain. -/
structure Comparison (S S' : RicciFlowSpacetime) (D : ComparisonDomain S) where
  Jstar : ℕ
  Jstar_le : Jstar ≤ D.J
  Cut : ℕ → Set (Set S.Space)
  cut_slice : ∀ j, 1 ≤ j → j < Jstar → ∀ C ∈ Cut j, ∀ x ∈ C, S.timeOn x = D.t j
  cut_in_forward : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j < Jstar)
    (C : Set S.Space) (hC : C ∈ Cut j) (x : S.Space) (hx : x ∈ C),
    let z : S.Slice (D.t j) := ⟨x.1, by
      have h := cut_slice j hj1 hj C hC x hx
      change S.time x.1 = D.t j at h
      exact h⟩
    z ∈ interior (sliceSet S (D.N (j + 1)) (D.t j))
  cut_disks : ∀ j, 1 ≤ j → j < Jstar → ∀ C ∈ Cut j,
    IsThreeDiskInSlice S (D.t j) (sliceSet S C (D.t j))
  cut_disjoint : ∀ j, 1 ≤ j → j < Jstar → ∀ C1 ∈ Cut j, ∀ C2 ∈ Cut j,
    C1 ≠ C2 → Disjoint C1 C2
  cut_outside : ∀ j, (j = 0 ∨ Jstar ≤ j) → Cut j = ∅
  cut_contains_one_cap : ∀ j, 1 ≤ j → j < Jstar → ∀ C ∈ Cut j,
    ∃! E : Set (S.Slice (D.t j)),
      IsConnectedComponent E
        (sliceSet S (D.N (j + 1)) (D.t j) \
          interior (sliceSet S (D.N j) (D.t j))) ∧
      (∀ z : S.Slice (D.t j), z ∈ E →
        ∃ h : 0 ≤ S.time z.1, (⟨z.1, by change -S.time z.1 ≤ 0; linarith⟩ : S.Space) ∈ C)
  cut_covers_caps : ∀ j, 1 ≤ j → j < Jstar → ∀ E : Set (S.Slice (D.t j)),
    IsConnectedComponent E
      (sliceSet S (D.N (j + 1)) (D.t j) \
        interior (sliceSet S (D.N j) (D.t j))) →
    ∃! C, C ∈ Cut j ∧ ∀ z : S.Slice (D.t j), z ∈ E →
      ∃ h : 0 ≤ S.time z.1, (⟨z.1, by change -S.time z.1 ≤ 0; linarith⟩ : S.Space) ∈ C
  phiDomain : Set S.Space
  phiDomain_eq : phiDomain =
    (⋃ j ∈ Set.Icc 1 Jstar, D.N j) \
      ⋃ j ∈ Set.Icc 1 (Jstar - 1), ⋃ C ∈ Cut j, C
  phi : S.Space → S'.Space
  phi_cont : ContinuousOn phi phiDomain
  phi_smooth : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4)
    (modelWithCornersEuclideanHalfSpace 4) ∞ phi (interior phiDomain)
  phi_inj : Set.InjOn phi phiDomain
  phi_time : ∀ x ∈ phiDomain, S'.timeOn (phi x) = S.timeOn x
  phi_j : (j : ℕ) → 1 ≤ j → j ≤ Jstar →
    PartialDiffeomorph (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) S.Space S'.Space ∞
  phi_j_source : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ Jstar),
    D.N j ⊆ (phi_j j hj1 hj).source
  phi_j_time : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ Jstar) (x : S.Space),
    x ∈ D.N j → S'.timeOn ((phi_j j hj1 hj) x) = S.timeOn x
  phi_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ Jstar) (x : S.Space),
    x ∈ D.N j → S.timeOn x ∈ Set.Ioo (D.t (j - 1)) (D.t j) →
      phi x = (phi_j j hj1 hj) x
  inverse_hmhf : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ Jstar),
    EvolvesByHarmonicMapHeatFlow S S' (fun y => (phi_j j hj1 hj).symm y)
        ((phi_j j hj1 hj) '' D.N j) ∧
      ∀ x : S.Space, x ∈ D.N j → (phi_j j hj1 hj).symm ((phi_j j hj1 hj) x) = x

/-- The metric-closeness bound on a spacetime domain, used in the conclusion of
Theorem 1.5: on `U`, the pullback of `g'` under `Φ` is `C^0`-close to `g`
with the bound `δ r^{2E}(|Rm|+1)^E`. -/
noncomputable def MetricCloseOn (S S' : RicciFlowSpacetime) (U : Set S.Space)
    (Φ : PartialDiffeomorph (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) S.Space S'.Space ∞)
    (δ r E : ℝ) : Prop :=
  ∃ hU : U ⊆ Φ.source,
    let Uop : TopologicalSpace.Opens S.Space := ⟨Φ.source, Φ.open_source⟩
    let scaled : SmoothRiemannianMetric
        (modelWithCornersEuclideanHalfSpace 4) Uop :=
      PartialDiffeomorph.pullbackMetricOn Φ Uop (fun _ hx => hx) S'.spaceMetric
    let src : SmoothRiemannianMetric
        (modelWithCornersEuclideanHalfSpace 4) Uop :=
      S.spaceMetric.restrictOpen Uop
    ∀ (x : S.Space) (hx : x ∈ U),
      DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 scaled src src
        ⟨x, hU hx⟩ ≤ δ * r ^ (2 * E) * (S.sliceRmNormAt x + 1) ^ E

/-- The initial metric-closeness bound on the time-zero slice: the pointwise
`C^0` norm of the metric difference with the paper's
`δ r^{2E}(|Rm|+1)^E` factor. -/
noncomputable def InitialMetricClose (S S' : RicciFlowSpacetime)
    (U : Set (S.Slice 0))
    (Φ : PartialDiffeomorph BKI3 BKI3 (S.Slice 0) (S'.Slice 0) ∞)
    (δ r E : ℝ) : Prop :=
  ∃ hU : U ⊆ Φ.source,
    let Uop : TopologicalSpace.Opens (S.Slice 0) := ⟨Φ.source, Φ.open_source⟩
    let scaled : SmoothRiemannianMetric BKI3 Uop :=
      PartialDiffeomorph.pullbackMetricOn Φ Uop (fun _ hx => hx)
        (S'.sliceMetric 0 le_rfl)
    let src : SmoothRiemannianMetric BKI3 Uop :=
      (S.sliceMetric 0 le_rfl).restrictOpen Uop
    ∀ (x : S.Slice 0) (hx : x ∈ U),
      DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm 0 scaled src src
        ⟨x, hU hx⟩
      ≤ δ * r ^ (2 * E) * (rmNorm (S.sliceMetric 0 le_rfl) x + 1) ^ E

/-- The strong stability statement of Bamler--Kleiner, Theorem 1.5
(published p. 13; arXiv v2 Theorem 1.7, lines 575--592), with the Q3 reading:
the inverse `φ̂⁻¹ : Û' → 𝓜` evolves by harmonic map heat flow in the sense of
Definition 6.13.  This is a `def ... : Prop`, not an axiom; it is the preview
to be promoted to `GenericTypeI/Blackbox/` after review.  All curvature scales
in the statement use the single certified `BKCurvatureConstant.oneTenth`; the
spacetimes have no per-spacetime `c₀` field. -/
def BKStrongStabilityStatement : Prop :=
  ∃ E_min : ℝ, 0 ≤ E_min ∧
  ∀ (E : ℝ), E_min ≤ E →
  ∃ εcan : ℝ, ∃ hεcan : 0 < εcan,
  (∀ (δ : ℝ), 0 < δ → ∀ (T : ℝ), 0 < T →
    ∃ ε : ℝ, ∃ _hε : 0 < ε,
    ∀ (r : ℝ), 0 < r → r ≤ 1 →
    ∀ (S S' : RicciFlowSpacetime),
      RicciFlowSpacetime.IsOrientableSpacetime S → RicciFlowSpacetime.IsOrientableSpacetime S' →
      IsComplete S (ε * r) T → IsComplete S' (ε * r) T →
      SatisfiesCanonicalNeighborhood S εcan hεcan (ε * r) 1 Set.univ →
      SatisfiesCanonicalNeighborhood S' εcan hεcan (ε * r) 1 Set.univ →
      ∀ (U0 : Set (S.Slice 0)) (U0' : Set (S'.Slice 0))
        (phi0 : PartialDiffeomorph BKI3 BKI3 (S.Slice 0) (S'.Slice 0) ∞),
        IsOpen U0 →
        IsOpen U0' →
        U0 = phi0.source →
        U0' = phi0.target →
        phi0 '' U0 = U0' →
        (∀ x : S.Slice 0, x ∉ U0 →
          ((ε * r) ^ 2)⁻¹ ≤ rmNorm (S.sliceMetric 0 le_rfl) x) →
        InitialMetricClose S S' U0 phi0 ε r E →
        (∀ y : S'.Slice 0, y ∈ U0' →
          0 < curvatureScaleAt (N := S'.Slice 0) (S'.sliceMetric 0 le_rfl) y →
          curvatureScaleAt (N := S'.Slice 0) (S'.sliceMetric 0 le_rfl) y < 1 →
          SatisfiesCanonicalNeighborhoodAt εcan hεcan
            (S'.sliceMetric 0 le_rfl) y) →
        ∃ phiHat : PartialDiffeomorph (modelWithCornersEuclideanHalfSpace 4)
            (modelWithCornersEuclideanHalfSpace 4) S.Space S'.Space ∞,
          (∀ x ∈ phiHat.source, S'.timeOn (phiHat x) = S.timeOn x) ∧
          (∀ x ∈ phiHat.source, S.timeOn x ≤ T) ∧
          (∀ y ∈ phiHat.target, S'.timeOn y ≤ T) ∧
          (∀ x : S.Slice 0, x ∈ U0 → ∀ hx : 0 ≤ S.time x.1,
            (⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩ : S.Space) ∈ phiHat.source →
              (phiHat ⟨x.1, by change -S.time x.1 ≤ 0; linarith⟩).1 = (phi0 x).1) ∧
          MetricCloseOn S S' phiHat.source phiHat δ r E ∧
          EvolvesByHarmonicMapHeatFlow S S'
            (fun y => phiHat.symm y) phiHat.target ∧
          (∀ x : S.Space, S.timeOn x ≤ T → x ∉ phiHat.source →
            (r ^ 2)⁻¹ ≤ S.sliceRmNormAt x) ∧
          ((∀ y : S'.Space, S'.timeOn y = 0 →
              y ∉ sliceSetToSpace S' 0 U0' →
              ((ε * r) ^ 2)⁻¹ ≤ S'.sliceRmNormAt y) →
            ∀ y : S'.Space, S'.timeOn y ≤ T → y ∉ phiHat.target →
              (r ^ 2)⁻¹ ≤ S'.sliceRmNormAt y))

end DifferentialGeometry.RicciFlow.Stability
