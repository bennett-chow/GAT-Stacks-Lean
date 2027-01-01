import IndexTheory.Index.SupportedTransition
import IndexTheory.Index.MetricComplexCotangent
import IndexTheory.Index.SpinorChartCoefficientExtension4

noncomputable section
namespace IndexTheory.Index.MetricCoefficientTransition

open Bundle Set Filter Topology MeasureTheory Manifold
open MetricComplexCotangent CoefficientRelocalization
open DifferentialGeometry DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff ENNReal

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : SmoothRiemannianMetric I M} {ι : Type*}
  (Q : MetricCoframeCover g ι)
  {d : ℕ} (e : R4 ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual common base-chart/two-coframe overlap, in the chosen ordinary
Euclidean coordinates. The coordinate equivalence need not be an isometry. -/
def frameDomain (a : M) (i j : ι) : Set E :=
  e '' ((extChartAt I a).target ∩
    (extChartAt I a).symm ⁻¹' (Q.baseSet i ∩ Q.baseSet j))

omit [I.Boundaryless] in
theorem mem_frameDomain (a : M) (i j : ι) (y : E) :
    y ∈ frameDomain Q e a i j ↔ e.symm y ∈ (extChartAt I a).target ∧
      (extChartAt I a).symm (e.symm y) ∈ Q.baseSet i ∩ Q.baseSet j := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply, Set.mem_inter_iff, Set.mem_preimage] using hz
  · rintro ⟨hz, hi⟩
    exact ⟨e.symm y, ⟨hz, hi⟩, e.apply_symm_apply y⟩

theorem isOpen_frameDomain (a : M) (i j : ι) : IsOpen (frameDomain Q e a i j) := by
  apply e.isOpenMap
  exact (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) ((Q.isOpen_baseSet i).inter (Q.isOpen_baseSet j))

/-- Entries of the genuine metric orthogonal frame transition. -/
def entry (a : M) (i j : ι) (rc : Fin 4 × Fin 4) (y : E) : ℝ :=
  Q.realTransition i j ((extChartAt I a).symm (e.symm y))
    (EuclideanSpace.single rc.2 1) rc.1

theorem contDiffOn_entry (a : M) (i j : ι) (rc : Fin 4 × Fin 4) :
    ContDiffOn ℝ ∞ (entry Q e a i j rc) (frameDomain Q e a i j) := by
  intro y hy
  obtain ⟨hz, hb⟩ := (mem_frameDomain Q e a i j y).mp hy
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hf := (Q.contMDiffOn_realTransition i j).contMDiffAt
    (((Q.isOpen_baseSet i).inter (Q.isOpen_baseSet j)).mem_nhds hb)
  have ht : ContDiffAt ℝ ∞
      (fun z => Q.realTransition i j ((extChartAt I a).symm (e.symm z))) y :=
    (hf.comp (e.symm y) hi).contDiffAt.comp y e.symm.contDiff.contDiffAt
  exact ((EuclideanSpace.proj rc.1).contDiff.contDiffAt.comp y
    (ht.clm_apply contDiffAt_const)).contDiffWithinAt

/-- A single fixed buffer produces all sixteen actual transition entries.
The coefficient is extended, not assumed globally smooth. -/
def extendedEntry (a : M) (i j : ι) {Ω K : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω ∩ frameDomain Q e a i j)
    (rc : Fin 4 × Fin 4) : E → ℝ :=
  CoefficientExtension.compactExtension hK (hΩ.inter (isOpen_frameDomain Q e a i j))
    hKΩ (entry Q e a i j rc)

theorem extendedEntry_eventuallyEq (a : M) (i j : ι) {Ω K : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω ∩ frameDomain Q e a i j)
    (rc : Fin 4 × Fin 4) :
    extendedEntry Q e a i j hK hΩ hKΩ rc =ᶠ[𝓝ˢ K] entry Q e a i j rc :=
  CoefficientExtension.compactExtension_eventuallyEq hK
    (hΩ.inter (isOpen_frameDomain Q e a i j)) hKΩ _

/-- One genuine source cutoff and one constant, fixed before the scalar
components, control all sixteen actual metric transition entries through any
specified finite order. No original-Hk norm comparison is assumed or claimed. -/
theorem exists_actual_entry_transport_bound [NeZero d]
    (a : M) (i j : ι) {kmax : ℕ} {Ω Ω' K : Set E}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (hk : k ≤ kmax)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω ∩ frameDomain Q e a i j) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω' ∧
      (∀ rc y, y ∈ Φ.toFun '' tsupport (extendedEntry Q e a i j hK hΩ hKΩ rc) →
        η y = 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ rc (u : E → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
        MemWkp k 2 (fun x => extendedEntry Q e a i j hK hΩ hKΩ rc x *
          u (Φ.toFun x)) univ ∧
        iteratedWeakSobolevNorm k 2 (fun x => extendedEntry Q e a i j hK hΩ hKΩ rc x *
          u (Φ.toFun x)) univ ≤ ENNReal.ofReal C * iteratedWeakSobolevNorm k 2 u univ := by
  let hN := hΩ.inter (isOpen_frameDomain Q e a i j)
  let χ := CoefficientExtension.compactCutoff hK hN hKΩ
  have hχ := CoefficientExtension.compactCutoff_spec hK hN hKΩ
  have hAs : ∀ rc, tsupport (extendedEntry Q e a i j hK hΩ hKΩ rc) ⊆ tsupport χ := by
    intro rc
    exact tsupport_smul_subset_left _ _
  have hA : ∀ rc, ContDiff ℝ ∞ (extendedEntry Q e a i j hK hΩ hKΩ rc) := by
    intro rc
    exact CoefficientExtension.contDiff_compactExtension hK hN hKΩ
      ((contDiffOn_entry Q e a i j rc).mono inter_subset_right)
  obtain ⟨η, hη, hηc, hηs, hone, C, hC, hb⟩ :=
    exists_uniform_supported_transport_bound hΩ hΩ' Φ k hk hχ.2.1
      (hχ.2.2.1.trans inter_subset_left) (extendedEntry Q e a i j hK hΩ hKΩ) hA hAs
  exact ⟨η, hη, hηc, hηs, fun rc y hy => hone y ((image_mono (hAs rc)) hy), C, hC, hb⟩

/-- Finite matrix assembly of the actual metric frame transition. One
constant controls every output row before any four input components are chosen. -/
theorem exists_actual_matrix_transport_bound [NeZero d]
    (a : M) (i j : ι) {kmax : ℕ} {Ω Ω' K : Set E}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (hk : k ≤ kmax)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω ∩ frameDomain Q e a i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Fin 4 → E → ℝ),
      (∀ c, ContDiff ℝ ∞ (u c)) → (∀ c, HasCompactSupport (u c)) → ∀ r,
      MemWkp k 2 (fun x => ∑ c, extendedEntry Q e a i j hK hΩ hKΩ (r,c) x *
        u c (Φ.toFun x)) univ ∧
      iteratedWeakSobolevNorm k 2
        (fun x => ∑ c, extendedEntry Q e a i j hK hΩ hKΩ (r,c) x * u c (Φ.toFun x)) univ ≤
        ENNReal.ofReal C * ∑ c, iteratedWeakSobolevNorm k 2 (u c) univ := by
  classical
  obtain ⟨_η, _hη, _hηc, _hηs, _hone, C, hC, hb⟩ :=
    exists_actual_entry_transport_bound Q e a i j hΩ hΩ' Φ k hk hK hKΩ
  refine ⟨C, hC, ?_⟩
  intro u hu huc r
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let f : Fin 4 → E → ℝ := fun c x =>
    extendedEntry Q e a i j hK hΩ hKΩ (r,c) x * u c (Φ.toFun x)
  have hf : ∀ c, MemWkp k 2 (f c) univ := fun c => (hb (r,c) (u c) (hu c) (huc c)).1
  refine ⟨MemWkp.finset_sum hp isOpen_univ Finset.univ f (fun c _ => hf c), ?_⟩
  calc
    iteratedWeakSobolevNorm k 2 (fun x => ∑ c, f c x) univ
        ≤ ∑ c, iteratedWeakSobolevNorm k 2 (f c) univ :=
          wkpNorm_sum_le hp isOpen_univ Finset.univ f (fun c _ => hf c)
    _ ≤ ∑ c, ENNReal.ofReal C * iteratedWeakSobolevNorm k 2 (u c) univ :=
      Finset.sum_le_sum (fun c _ => (hb (r,c) (u c) (hu c) (huc c)).2)
    _ = ENNReal.ofReal C * ∑ c, iteratedWeakSobolevNorm k 2 (u c) univ :=
      (Finset.mul_sum _ _ _).symm

omit [I.Boundaryless] in
/-- The finite matrix expression is the genuine real frame action, not a
new or assumed coefficient representation. -/
theorem realTransition_apply_row (i j : ι) (x : M) (v : R4) (r : Fin 4) :
    (Q.realTransition i j x v) r =
      ∑ c : Fin 4, (Q.realTransition i j x (EuclideanSpace.single c 1)) r * v c := by
  have hv : v = ∑ c : Fin 4, v c • EuclideanSpace.single c 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v).symm
  calc
    (Q.realTransition i j x v) r =
        (Q.realTransition i j x (∑ c : Fin 4, v c • EuclideanSpace.single c 1)) r :=
          congrArg (fun w : R4 => (Q.realTransition i j x w) r) hv
    _ = ∑ c : Fin 4, (Q.realTransition i j x (EuclideanSpace.single c 1)) r * v c := by
      change (EuclideanSpace.proj r)
        (Q.realTransition i j x (∑ c : Fin 4, v c • EuclideanSpace.single c 1)) = _
      simp only [map_sum, map_smul, smul_eq_mul]
      change (∑ c : Fin 4, v c * (Q.realTransition i j x (EuclideanSpace.single c 1)) r) = _
      apply Finset.sum_congr rfl
      intro c _
      exact mul_comm _ _

/-- On the prescribed compact set the extended matrix is exactly the
original metric frame action, including its real column convention. -/
theorem extendedEntry_action_on (a : M) (i j : ι) {Ω K : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω ∩ frameDomain Q e a i j)
    {y : E} (hy : y ∈ K) (v : R4) (r : Fin 4) :
    (∑ c : Fin 4, extendedEntry Q e a i j hK hΩ hKΩ (r,c) y * v c) =
      (Q.realTransition i j ((extChartAt I a).symm (e.symm y)) v) r := by
  rw [realTransition_apply_row Q i j _ v r]
  apply Finset.sum_congr rfl
  intro c _
  rw [(extendedEntry_eventuallyEq Q e a i j hK hΩ hKΩ (r,c)).self_of_nhdsSet hy]
  rfl

end IndexTheory.Index.MetricCoefficientTransition
