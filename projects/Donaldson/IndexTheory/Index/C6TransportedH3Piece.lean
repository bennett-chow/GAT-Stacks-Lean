import IndexTheory.Index.MetricTransitionTransport
import IndexTheory.Index.MetricComplexTwoFormCore4
import IndexTheory.Index.HermitianSectionWordNormH3
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBoundStrict
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.C6TransportedH3Piece
open Bundle Set Filter Function MeasureTheory Manifold
open Spin4 MetricComplexTwoForm4 CoefficientRelocalization
open HermitianSectionChartL2 HermitianSectionL2 HermitianSectionWordNormH3
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff ENNReal Topology

local notation "R4" => EuclideanSpace ℝ (Fin 4)

/-! ### Real coordinates of the complex coefficient model `C6` -/

/-- The twelve real coordinates of `C6`: `(false, q)` is the real part and
`(true, q)` the imaginary part of the `q`-th complex coordinate. -/
def realComp6 (k : Bool × Fin 6) : C6 →L[ℝ] ℝ :=
  (bif k.1 then Complex.imCLM else Complex.reCLM).comp
    ((EuclideanSpace.proj k.2).restrictScalars ℝ)

/-- The real basis of `C6` dual to `realComp6`. -/
def realBasis6 (k : Bool × Fin 6) : C6 :=
  EuclideanSpace.single k.2 (bif k.1 then Complex.I else 1)

theorem realComp6_false (q : Fin 6) (w : C6) :
    realComp6 (false, q) w = (w q).re := rfl

theorem realComp6_true (q : Fin 6) (w : C6) :
    realComp6 (true, q) w = (w q).im := rfl

/-- Every vector of `C6` is the real combination of its twelve real coordinates. -/
theorem sum_realComp6_smul (w : C6) : ∑ l, realComp6 l w • realBasis6 l = w := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  ext p
  apply Complex.ext
  · simp only [realComp6_true, realBasis6, cond_eq_ite, ↓reduceIte, realComp6_false,
      Bool.false_eq_true, PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, Complex.real_smul, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, mul_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self,
      zero_add]
  · simp only [realComp6_true, realBasis6, cond_eq_ite, ↓reduceIte, realComp6_false,
      Bool.false_eq_true, PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, Complex.real_smul, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, mul_one, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]

/-- The real matrix of an actual complex-linear map in the real coordinates. -/
theorem realComp6_apply_clm (T : C6 →L[ℂ] C6) (w : C6) (k : Bool × Fin 6) :
    realComp6 k (T w) = ∑ l, realComp6 k (T (realBasis6 l)) * realComp6 l w := by
  conv_lhs => rw [← sum_realComp6_smul w]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [ContinuousLinearMap.map_smul_of_tower, map_smul, smul_eq_mul, mul_comm]

/-! ### Real matrix coefficients of the genuine exterior-square transitions -/

section Transition
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  {d : ℕ} (e : R4 ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- The actual common base-chart/two-cocycle-chart overlap, in Euclidean coordinates. -/
def c6Domain (a : M) (i j : ι) : Set Ed :=
  e '' ((extChartAt I a).target ∩
    (extChartAt I a).symm ⁻¹' (C.baseSet i ∩ C.baseSet j))

omit [I.Boundaryless] in
theorem mem_c6Domain (a : M) (i j : ι) (y : Ed) :
    y ∈ c6Domain C e a i j ↔ e.symm y ∈ (extChartAt I a).target ∧
      (extChartAt I a).symm (e.symm y) ∈ C.baseSet i ∩ C.baseSet j := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply, Set.mem_inter_iff, Set.mem_preimage] using hz
  · rintro ⟨hz, hi⟩
    exact ⟨e.symm y, ⟨hz, hi⟩, e.apply_symm_apply y⟩

theorem isOpen_c6Domain (a : M) (i j : ι) : IsOpen (c6Domain C e a i j) := by
  apply e.isOpenMap
  exact (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) ((C.isOpen_baseSet i).inter (C.isOpen_baseSet j))

/-- Real entries of the genuine exterior-square spin-c transition action. -/
def c6Entry (a : M) (i j : ι) (kl : (Bool × Fin 6) × (Bool × Fin 6)) (y : Ed) : ℝ :=
  realComp6 kl.1 (action (C.transition i j ((extChartAt I a).symm (e.symm y))) (realBasis6 kl.2))

theorem contDiffOn_c6Entry [IsManifold I ∞ M] (a : M) (i j : ι) (kl : (Bool × Fin 6) × (Bool × Fin 6)) :
    ContDiffOn ℝ ∞ (c6Entry C e a i j kl) (c6Domain C e a i j) := by
  intro y hy
  obtain ⟨hz, hb⟩ := (mem_c6Domain C e a i j y).mp hy
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hf := (contMDiffOn_action C i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hb)
  have ht : ContDiffAt ℝ ∞
      (fun z => action (C.transition i j ((extChartAt I a).symm (e.symm z)))) y :=
    (hf.comp (e.symm y) hi).contDiffAt.comp y e.symm.contDiff.contDiffAt
  let L : (C6 →L[ℂ] C6) →L[ℝ] ℝ := (realComp6 kl.1).comp
    ((ContinuousLinearMap.apply ℂ C6 (realBasis6 kl.2)).restrictScalars ℝ)
  exact (L.contDiff.contDiffAt.comp y ht).contDiffWithinAt

/-- One fixed buffer produces all 144 actual real transition entries. -/
def c6ExtendedEntry (a : M) (i j : ι) {Ω K : Set Ed}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω ∩ c6Domain C e a i j)
    (kl : (Bool × Fin 6) × (Bool × Fin 6)) : Ed → ℝ :=
  CoefficientExtension.compactExtension hK (hΩ.inter (isOpen_c6Domain C e a i j))
    hKΩ (c6Entry C e a i j kl)

theorem c6ExtendedEntry_eventuallyEq (a : M) (i j : ι) {Ω K : Set Ed}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω ∩ c6Domain C e a i j)
    (kl : (Bool × Fin 6) × (Bool × Fin 6)) :
    c6ExtendedEntry C e a i j hK hΩ hKΩ kl =ᶠ[𝓝ˢ K] c6Entry C e a i j kl :=
  CoefficientExtension.compactExtension_eventuallyEq hK
    (hΩ.inter (isOpen_c6Domain C e a i j)) hKΩ _

/-- One genuine source cutoff and one constant control all real entries of the
actual exterior-square transition through any specified finite order. -/
theorem exists_c6_entry_transport_bound [IsManifold I ∞ M] [NeZero d]
    (a : M) (i j : ι) {kmax : ℕ} {Ω Ω' K : Set Ed}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (hk : k ≤ kmax)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω ∩ c6Domain C e a i j) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ kl (u : Ed → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      MemWkp k 2 (fun x => c6ExtendedEntry C e a i j hK hΩ hKΩ kl x *
        u (Φ.toFun x)) univ ∧
      iteratedWeakSobolevNorm k 2 (fun x => c6ExtendedEntry C e a i j hK hΩ hKΩ kl x *
        u (Φ.toFun x)) univ ≤ ENNReal.ofReal C' * iteratedWeakSobolevNorm k 2 u univ := by
  let hN := hΩ.inter (isOpen_c6Domain C e a i j)
  let χ := CoefficientExtension.compactCutoff hK hN hKΩ
  have hχ := CoefficientExtension.compactCutoff_spec hK hN hKΩ
  have hAs : ∀ kl, tsupport (c6ExtendedEntry C e a i j hK hΩ hKΩ kl) ⊆ tsupport χ := by
    intro kl
    exact tsupport_smul_subset_left _ _
  have hA : ∀ kl, ContDiff ℝ ∞ (c6ExtendedEntry C e a i j hK hΩ hKΩ kl) := by
    intro kl
    exact CoefficientExtension.contDiff_compactExtension hK hN hKΩ
      ((contDiffOn_c6Entry C e a i j kl).mono inter_subset_right)
  obtain ⟨_η, _hη, _hηc, _hηs, _hone, C', hC', hb⟩ :=
    exists_uniform_supported_transport_bound hΩ hΩ' Φ k hk hχ.2.1
      (hχ.2.2.1.trans inter_subset_left) (c6ExtendedEntry C e a i j hK hΩ hKΩ) hA hAs
  exact ⟨C', hC', hb⟩

/-- Finite real matrix assembly of the actual exterior-square transition. One
constant controls every real output coordinate before the twelve inputs are chosen. -/
theorem exists_c6_matrix_transport_bound [IsManifold I ∞ M] [NeZero d]
    (a : M) (i j : ι) {kmax : ℕ} {Ω Ω' K : Set Ed}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (hk : k ≤ kmax)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω ∩ c6Domain C e a i j) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (u : Bool × Fin 6 → Ed → ℝ),
      (∀ l, ContDiff ℝ ∞ (u l)) → (∀ l, HasCompactSupport (u l)) → ∀ r,
      MemWkp k 2 (fun x => ∑ l, c6ExtendedEntry C e a i j hK hΩ hKΩ (r,l) x *
        u l (Φ.toFun x)) univ ∧
      iteratedWeakSobolevNorm k 2
        (fun x => ∑ l, c6ExtendedEntry C e a i j hK hΩ hKΩ (r,l) x * u l (Φ.toFun x)) univ ≤
        ENNReal.ofReal C' * ∑ l, iteratedWeakSobolevNorm k 2 (u l) univ := by
  classical
  obtain ⟨C', hC', hb⟩ :=
    exists_c6_entry_transport_bound C e a i j hΩ hΩ' Φ k hk hK hKΩ
  refine ⟨C', hC', ?_⟩
  intro u hu huc r
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let f : Bool × Fin 6 → Ed → ℝ := fun l x =>
    c6ExtendedEntry C e a i j hK hΩ hKΩ (r,l) x * u l (Φ.toFun x)
  have hf : ∀ l, MemWkp k 2 (f l) univ := fun l => (hb (r,l) (u l) (hu l) (huc l)).1
  refine ⟨MemWkp.finset_sum hp isOpen_univ Finset.univ f (fun l _ => hf l), ?_⟩
  calc
    iteratedWeakSobolevNorm k 2 (fun x => ∑ l, f l x) univ
        ≤ ∑ l, iteratedWeakSobolevNorm k 2 (f l) univ :=
          wkpNorm_sum_le hp isOpen_univ Finset.univ f (fun l _ => hf l)
    _ ≤ ∑ l, ENNReal.ofReal C' * iteratedWeakSobolevNorm k 2 (u l) univ :=
      Finset.sum_le_sum (fun l _ => (hb (r,l) (u l) (hu l) (huc l)).2)
    _ = ENNReal.ofReal C' * ∑ l, iteratedWeakSobolevNorm k 2 (u l) univ :=
      (Finset.mul_sum _ _ _).symm

end Transition

/-! ### Actual chart coordinates of the C6 bundle and their overlap transport -/

section Chart
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Actual global cocycle coordinates, before restriction to a bundle chart. -/
def c6FrameValue (b x : M) (v : (complexCore C).Fiber x) : C6 :=
  (complexCore C).coordChange (C.indexAt x) (C.indexAt b) x v

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
/-- The genuine exterior-square transition acts on the actual coordinates. -/
theorem c6FrameValue_transition (b c x : M) (hb : x ∈ C.baseSet (C.indexAt b))
    (hc : x ∈ C.baseSet (C.indexAt c)) (v : (complexCore C).Fiber x) :
    c6FrameValue C c x v =
      action (C.transition (C.indexAt b) (C.indexAt c) x) (c6FrameValue C b x v) :=
  ((complexCore C).coordChange_comp (C.indexAt x) (C.indexAt b) (C.indexAt c) x
    ⟨⟨C.mem_baseSet_at x, hb⟩, hc⟩ v).symm

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
/-- On its actual bundle chart the linear coordinate map has the same genuine
cocycle value. -/
theorem c6_linearMapAt_eq_frameValue (b x : M) (hx : x ∈ C.baseSet (C.indexAt b))
    (v : (complexCore C).Fiber x) :
    (trivializationAt C6 (complexCore C).Fiber b).linearMapAt ℂ x v =
      c6FrameValue C b x v := by
  rw [(trivializationAt C6 (complexCore C).Fiber b).coe_linearMapAt_of_mem (R := ℂ) hx]
  rfl

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
/-- Actual chart values at a genuine base-chart image. -/
theorem c6_chart_at_image (a b x : M) (ρ : M → ℝ)
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber)
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    chartCoordinatesLinear I a b ρ s (toEuclidean (extChartAt I a x)) =
      ρ x • c6FrameValue C b x (s x) := by
  have hx : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxa
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hx, rfl⟩
  change pushed I a (cutoffCoordinates I b ρ s) _ = _
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hx]
  change ρ x • _ = _
  rw [c6_linearMapAt_eq_frameValue C b x hxb]

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
/-- On the genuine overlap, the cutoff product has the actual source-to-target
exterior-square action. The source cutoff is retained without division. -/
theorem c6_chart_product_transition_at (a b c d x : M) (χ ρ : M → ℝ)
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber)
    (hxa : x ∈ (chartAt H a).source) (hxc : x ∈ (chartAt H c).source)
    (hxb : x ∈ C.baseSet (C.indexAt b)) (hxd : x ∈ C.baseSet (C.indexAt d)) :
    chartCoordinatesLinear I a b (fun x => χ x * ρ x) s (toEuclidean (extChartAt I a x)) =
    χ x • action (C.transition (C.indexAt d) (C.indexAt b) x)
      (chartCoordinatesLinear I c d ρ s (toEuclidean (extChartAt I c x))) := by
  rw [c6_chart_at_image C a b x _ s hxa hxb, c6_chart_at_image C c d x _ s hxc hxd,
    c6FrameValue_transition C d b x hxd hxb, ContinuousLinearMap.map_smul_of_tower, smul_smul]

/-- The target cutoff is part of the extended real matrix coefficient. -/
def c6TargetEntry (a b d : M) (χ : M → ℝ) {Ω K : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω ∩ c6Domain C toEuclidean a (C.indexAt d) (C.indexAt b))
    (kl : (Bool × Fin 6) × (Bool × Fin 6)) (y : E) : ℝ :=
  pushed I a χ y * c6ExtendedEntry C toEuclidean a (C.indexAt d) (C.indexAt b) hK hΩ hKΩ kl y

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private theorem c6_chart_at_image_raw (a b x : M) (ρ : M → ℝ)
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber)
    (hxa : x ∈ (chartAt H a).source) :
    chartCoordinatesLinear I a b ρ s (toEuclidean (extChartAt I a x)) =
      ρ x • (trivializationAt C6 (complexCore C).Fiber b).linearMapAt ℂ x (s x) := by
  have hx : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxa
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hx, rfl⟩
  change pushed I a (cutoffCoordinates I b ρ s) _ = _
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hx]
  rfl

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private theorem c6_pushed_at_image (a x : M) (χ : M → ℝ)
    (hxa : x ∈ (chartAt H a).source) :
    pushed I a χ (toEuclidean (extChartAt I a x)) = χ x := by
  have hx : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxa
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hx, rfl⟩
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hx]

omit [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
/-- Global exact equality for every real coordinate of the actual transported
cutoff piece. The extension is tested only where BOTH original cutoffs are nonzero. -/
theorem c6TargetEntry_piece_eq (a b c d : M) (χ ρ : M → ℝ)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    (hρd : tsupport ρ ⊆ C.baseSet (C.indexAt d))
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    (hΩoverlap : Ω ⊆ chartOverlapEuclid (I := I) a c)
    (Φ : SmoothDiffeoBoundedAtOrder (Module.finrank ℝ R4) Ω Ω' 3)
    (hΦ : ∀ y ∈ Ω, Φ.toFun y = chartTransitionEuclid (I := I) a c y)
    (hK : IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' (tsupport χ ∩ tsupport ρ)))
    (hKΩ : ((fun x => toEuclidean (extChartAt I a x)) '' (tsupport χ ∩ tsupport ρ)) ⊆
      Ω ∩ c6Domain C toEuclidean a (C.indexAt d) (C.indexAt b))
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) (k : Bool × Fin 6) :
    (fun y => realComp6 k (chartCoordinatesLinear I a b (fun x => χ x * ρ x) s y)) =
      fun y => ∑ l, c6TargetEntry C a b d χ hK hΩ hKΩ (k,l) y *
        realComp6 l (chartCoordinatesLinear I c d ρ s (Φ.toFun y)) := by
  funext y
  by_cases hy : y ∈ Ω
  · obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := hΩoverlap hy
    have htrans := hΦ _ hy
    rw [chartTransitionEuclid_eq_chartα_image a c hx.1] at htrans
    simp only [htrans, c6TargetEntry, c6_pushed_at_image a x χ hx.1]
    by_cases hχ : χ x = 0
    · rw [c6_chart_at_image_raw C a b x _ s hx.1]
      simp only [hχ, zero_mul, zero_smul, map_zero, Finset.sum_const_zero]
    by_cases hρ : ρ x = 0
    · rw [c6_chart_at_image_raw C a b x _ s hx.1, c6_chart_at_image_raw C c d x _ s hx.2]
      simp only [hρ, mul_zero, zero_smul, map_zero, Finset.sum_const_zero]
    have hxK : x ∈ tsupport χ ∩ tsupport ρ :=
      ⟨subset_tsupport _ hχ, subset_tsupport _ hρ⟩
    rw [c6_chart_product_transition_at C a b c d x χ ρ s hx.1 hx.2 (hχb hxK.1) (hρd hxK.2),
      map_smul, smul_eq_mul,
      realComp6_apply_clm (action (C.transition (C.indexAt d) (C.indexAt b) x)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [(c6ExtendedEntry_eventuallyEq C toEuclidean a (C.indexAt d) (C.indexAt b)
      hK hΩ hKΩ (k,l)).self_of_nhdsSet ⟨x,hxK,rfl⟩]
    have hxa : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hx.1
    simp only [c6Entry, ContinuousLinearEquiv.symm_apply_apply, (extChartAt I a).left_inv hxa]
    exact (mul_assoc _ _ _).symm
  · have hzero : chartCoordinatesLinear I a b (fun x => χ x * ρ x) s y = 0 := by
      apply notMem_support.mp
      intro hs
      have hsupport : tsupport (cutoffCoordinates I b (fun x => χ x * ρ x) s) ⊆
          tsupport χ ∩ tsupport ρ := fun x hx =>
        ⟨tsupport_mul_subset_left (cutoffCoordinates_tsupport I b _ s hx),
          tsupport_mul_subset_right (cutoffCoordinates_tsupport I b _ s hx)⟩
      exact hy (hKΩ (pushed_support_subset I a hsupport hs)).1
    rw [hzero, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro l _
    have hnot : y ∉ tsupport (c6ExtendedEntry C toEuclidean a (C.indexAt d) (C.indexAt b)
        hK hΩ hKΩ (k,l)) := by
      intro hs
      exact hy ((CoefficientExtension.tsupport_compactExtension_subset hK
        (hΩ.inter (isOpen_c6Domain C toEuclidean a (C.indexAt d) (C.indexAt b)))
        hKΩ _ hs).1)
    simp only [c6TargetEntry, image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

private theorem sum_bound {T : Type*} [Fintype T] (D : T → ℝ) (hD : ∀ q, 0 ≤ D q)
    (N : ℝ≥0∞) (u : T → ℝ≥0∞) (hu : ∀ q, u q ≤ ENNReal.ofReal (D q) * N) :
    ∑ q, u q ≤ ENNReal.ofReal (1 + ∑ q, D q) * N := by
  calc
    ∑ q, u q ≤ ∑ q, ENNReal.ofReal (D q) * N := Finset.sum_le_sum (fun q _ => hu q)
    _ = ENNReal.ofReal (∑ q, D q) * N := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun q _ => hD q)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

private theorem mul_factor (A B : ℝ) (hA : 0 ≤ A) (N : ℝ≥0∞) :
    ENNReal.ofReal A * (ENNReal.ofReal B * N) = ENNReal.ofReal (A * B) * N := by
  rw [ENNReal.ofReal_mul hA, mul_assoc]

omit [T2Space M] in
/-- A genuine target-cutoff/source-defining-cutoff piece of an original smooth
section of the C6 two-form bundle has every real-coordinate W3,2 norm bounded by
its twelve defining real input component norms. The chart diffeomorphism,
compact transition extensions and source buffer are constructed before the
section. No cutoff division or coordinate identity is assumed. -/
theorem exists_c6_defining_piece_bound
    {J : Type*} (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C6 (complexCore C).Fiber (b j)).baseSet)
    (j : J) (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C6 (complexCore C).Fiber d).baseSet) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) (k : Bool × Fin 6),
      MemWkp 3 2
        (fun y => realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)) univ ∧
      iteratedWeakSobolevNorm 3 2
        (fun y => realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)) univ ≤
        ENNReal.ofReal K * ∑ l, iteratedWeakSobolevNorm 3 2
          (fun y => realComp6 l (chartCoordinatesLinear I (a j) (b j) (ρ j) s y)) univ := by
  classical
  have : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
  let K : Set M := tsupport χ ∩ tsupport (ρ j)
  have hK : IsCompact K := (isClosed_tsupport χ).isCompact.inter_right (isClosed_tsupport _)
  have hKc : K ⊆ (chartAt H c).source := fun x hx => hχc hx.1
  have hKa : K ⊆ (chartAt H (a j)).source := fun x hx => ha j hx.2
  obtain ⟨Ω, Ω', hΩ, hΩ', _hΩt, _hΩ't, hΩo, _hΩ'o, hKΩbase, Φ, hΦ, _hΦinv⟩ :=
    chartTransition_smoothDiffeoBoundedAtOrder_strict (I := I) c (a j) hK hKc hKa 3
  have hL : IsCompact ((fun x => toEuclidean (extChartAt I c x)) '' K) := by
    have ht := (image_extChartAt_compact_subset_target_of_subset (I := I) hK hKc).1
    simpa only [Set.image_image] using ht.image toEuclidean.continuous
  have hLD : ((fun x => toEuclidean (extChartAt I c x)) '' K) ⊆
      c6Domain C toEuclidean c (C.indexAt (b j)) (C.indexAt d) := by
    rintro y ⟨x,hx,rfl⟩
    apply (mem_c6Domain C toEuclidean c (C.indexAt (b j)) (C.indexAt d) _).mpr
    have hxs : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hKc hx
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨(extChartAt I c).map_source hxs, ?_⟩
    rw [(extChartAt I c).left_inv hxs]
    exact ⟨hb j hx.2, hχd hx.1⟩
  have hLΩ : ((fun x => toEuclidean (extChartAt I c x)) '' K) ⊆
      Ω ∩ c6Domain C toEuclidean c (C.indexAt (b j)) (C.indexAt d) :=
    fun y hy => ⟨hKΩbase hy, hLD hy⟩
  obtain ⟨A,hA,hAb⟩ := exists_c6_matrix_transport_bound C toEuclidean c
    (C.indexAt (b j)) (C.indexAt d) hΩ hΩ' Φ 3 (by omega) hL hLΩ
  have hχp : ContDiff ℝ ∞ (pushed I c χ) := contDiff_pushed I c
    (isClosed_tsupport χ).isCompact hχc (Subset.refl _) hχ
  have hχpc : HasCompactSupport (pushed I c χ) := pushed_hasCompactSupport I c
    (isClosed_tsupport χ).isCompact hχc (Subset.refl _)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨D,hD,hDb⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχp hχpc 3
  obtain ⟨B,hB,hBb⟩ := wkpNorm_smul_smooth_bounded_le 3 hp hpt isOpen_univ hχp hD
    (fun k hk y _ => hDb y k hk)
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  intro s k
  let u : Bool × Fin 6 → E → ℝ := fun l y =>
    realComp6 l (chartCoordinatesLinear I (a j) (b j) (ρ j) s y)
  have hu : ∀ l, ContDiff ℝ ∞ (u l) := fun l => (realComp6 l).contDiff.comp
    (chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s)
  have huc : ∀ l, HasCompactSupport (u l) := fun l =>
    (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) s).comp_left (realComp6 l).map_zero
  have hm := hAb u hu huc k
  have heq := c6TargetEntry_piece_eq C c d (a j) (b j) χ (ρ j) hχd (hb j)
    hΩ hΩo Φ hΦ hL hLΩ s k
  have heq' : (fun y => realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)) =
      fun y => pushed I c χ y * ∑ l, c6ExtendedEntry C toEuclidean c
        (C.indexAt (b j)) (C.indexAt d) hL hΩ hLΩ (k,l) y * u l (Φ.toFun y) := by
    exact heq.trans (funext (fun y => by simp only [c6TargetEntry, Finset.mul_sum, mul_assoc]; rfl))
  have hproduct : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => χ x * ρ j x) := hχ.mul (ρ j).contMDiff
  have hpa : tsupport (fun x => χ x * ρ j x) ⊆ (chartAt H c).source :=
    (tsupport_mul_subset_left (f := χ) (g := fun x => ρ j x)).trans hχc
  have hpb : tsupport (fun x => χ x * ρ j x) ⊆
      (trivializationAt C6 (complexCore C).Fiber d).baseSet :=
    (tsupport_mul_subset_left (f := χ) (g := fun x => ρ j x)).trans hχd
  have hf : ContDiff ℝ ∞
      (fun y => realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)) :=
    (realComp6 k).contDiff.comp (chartCoordinates_contDiff I c d hproduct hpa hpb s)
  have hfc : HasCompactSupport
      (fun y => realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)) :=
    (chartCoordinates_hasCompactSupport I c d hpa s).comp_left (realComp6 k).map_zero
  refine ⟨MemWkp_of_smooth_compactSupport isOpen_univ hf hfc (subset_univ _) hp 3, ?_⟩
  have hmul := hBb hm.1
  have houtbound :=
    (congrArg (fun f : E → ℝ => iteratedWeakSobolevNorm 3 2 f univ) heq').le.trans hmul
  calc
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal A * ∑ l, iteratedWeakSobolevNorm 3 2 (u l) univ) :=
      houtbound.trans (mul_le_mul_right hm.2 _)
    _ = _ := mul_factor B A hB.le _

/-- The actual transported C6 piece is uniformly controlled, in every real
coordinate, by the literal original H3 norm. -/
theorem exists_c6_defining_piece_H3_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C6 (complexCore C).Fiber (b j)).baseSet)
    (j : J) (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C6 (complexCore C).Fiber d).baseSet) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) (k : Bool × Fin 6),
      MemWkp 3 2
        (fun y => realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)) univ ∧
      iteratedWeakSobolevNorm 3 2
        (fun y => realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)) univ ≤
        ENNReal.ofReal K * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
          (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖ := by
  classical
  have hgeo := exists_c6_defining_piece_bound C ρ a b ha hb j c d hχ hχc hχd
  let A := hgeo.choose
  have hA := hgeo.choose_spec.1
  have hAb := hgeo.choose_spec.2
  let N : ℝ := ∑ k ∈ Finset.range 4, (Fintype.card (Fin k → Fin (Module.finrank ℝ R4)) : ℝ)
  let K : ℝ := 1 + ∑ q : Bool × Fin 6, ‖realComp6 q‖ * N
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hK : 0 < K := by
    have ht : 0 ≤ ∑ q : Bool × Fin 6, ‖realComp6 q‖ * N :=
      Finset.sum_nonneg (fun q _ => mul_nonneg (norm_nonneg _) hN)
    exact add_pos_of_pos_of_nonneg zero_lt_one ht
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  intro s k
  have ht := hAb s k
  have hsumb := sum_bound (fun q => ‖realComp6 q‖ * N) (fun q => mul_nonneg (norm_nonneg _) hN)
    (ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb s‖)
    (fun q => iteratedWeakSobolevNorm 3 2
      (fun y => realComp6 q (chartCoordinatesLinear I (a j) (b j) (ρ j) s y)) univ)
    (fun q => (defining_scalar_weakSobolev_le_H3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb (realComp6 q) s j).2)
  refine ⟨ht.1, ?_⟩
  calc
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal K * ENNReal.ofReal
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
          I g ρ a b ha hb s‖) :=
      ht.2.trans (mul_le_mul_right hsumb _)
    _ = _ := mul_factor A K hA.le _

end Chart

end IndexTheory.Index.C6TransportedH3Piece
#lint- only unusedArguments simpNF checkType synTaut
