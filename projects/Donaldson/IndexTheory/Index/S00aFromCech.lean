import IndexTheory.Index.S00aCover
import IndexTheory.Index.S00aCorrection
import IndexTheory.Index.S00aCoframes
import IndexTheory.Index.S00TwistReduction
import IndexTheory.Index.SpinCDefectGeometry4
import IndexTheory.Index.CechThreeManifold
import Mathlib.Tactic.Linter

/-!
# S00a, unconditionally (via integral Čech `H³` vanishing)

* `s00aInput_of_cech : CechH3Vanishing M → S00aInput o` for every orientation `o` of a compact
  Hausdorff smooth `4`-manifold `M`, and `allS00aInput_of_cech : AllCechH3Vanishing → AllS00aInput`
  (the reduction);
* `cechH3Vanishing_of_simplyConnected`: G4 (`CechSingular.cech_three_coboundary` with
  `integralH3_subsingleton`) discharges `CechH3Vanishing M` when `M` is moreover simply connected;
* `s00aInput`, `allS00aInput : AllS00aInput`: **S00a, unconditionally.**

Construction of the reduction.
1. A smooth metric `g` (`exists_smoothMetric_of_compact`) and, around every point `a`, a smooth
   positive metric coframe `Q a` on `V a ∋ a` (`S00aCoframes.exists_local_positive_coframe`); the
   transitions `T a b` are smooth and have determinant one.
2. A finite chart-convex good cover `U`, `U i ⊆ V (c i)`, with smooth spin lifts `s i j` of
   `T (c i) (c j)` on the whole overlaps (`S00aCover.exists_liftCover`).
3. The overlap lifts `L` with transitions `[s i j, 1] ∈ Spin(4)·1 ⊆ Spin^c(4)` match the coframes
   `Q (c i)` exactly; their transitions have spin-c determinant one.
4. Nonempty intersections of at most three members are contractible (convex in one chart,
   `S00aCech.contractibleSpace_of_convex_chart`), so `CechH3Vanishing M` gives a `Correction`
   (`S00aCorrection.exists_correction`).
5. `L.corrected` is a smooth spin-c cocycle whose tangent transitions are still `T` (so it matches
   the coframes, `corrected_matchesMetricCoframes_iff`), with smooth coframes of volume one for `o`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle DifferentialGeometry Set
open IndexTheory.Index IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology

namespace IndexTheory.Index.S00aFromCech

open IndexTheory IndexTheory.Index.S00TwistReduction
open IndexTheory.Index.Spin4.SpinCDefect4 IndexTheory.Index.Spin4.SpinCDefectGeometry4
open IndexTheory.Index.MetricComplexCotangent
open IndexTheory.Index.S00aCech IndexTheory.Index.S00aCover IndexTheory.Index.S00aCorrection
open IndexTheory.Index.S00aCoframes
open IndexTheory.Index.CechSingular (cov)

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local notation "I₄" => 𝓘(ℝ, Euclidean4)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

/-- **S00a from integral Čech `H³` vanishing**, for every orientation. -/
theorem s00aInput_of_cech (hcech : CechH3Vanishing M) (o : ManifoldOrientation I₄ M 4) :
    S00aInput o := by
  classical
  obtain ⟨g⟩ := exists_smoothMetric_of_compact (I := I₄) (M := M)
  have hloc := fun a : M => exists_local_positive_coframe (by norm_num : 0 < 4)
    (EuclideanSpace.basisFun (Fin 4) ℝ) g o a
  choose V hVo haV Q hQ hQpos using hloc
  let QC : MetricCoframeCover g M := ⟨V, hVo, id, haV, Q, hQ⟩
  have hT : ∀ a b, ContMDiffOn I₄ 𝓘(ℝ, Euclidean4 →L[ℝ] Euclidean4) ∞
      (fun y => orthogonalCLM (QC.transitionIsometry a b y)) (V a ∩ V b) :=
    fun a b => QC.contMDiffOn_realTransition a b
  have hdet : ∀ a b, ∀ y ∈ V a ∩ V b,
      LinearMap.det (QC.transitionIsometry a b y).toLinearMap = 1 := fun a b y hy =>
    det_transitionIsometry_eq_one QC a b y ((hQpos a y hy.1).trans (hQpos b y hy.2).symm)
  obtain ⟨ι, hι, U, c, s, hUo, hUc, hUV, hUconv, hs, hsm⟩ :=
    exists_liftCover V hVo haV QC.transitionIsometry hT hdet
  let L : OverlapLifts I₄ M ι :=
    { baseSet := U
      isOpen_baseSet := hUo
      indexAt := fun x => (hUc x).choose
      mem_baseSet_at := fun x => (hUc x).choose_spec
      transition := fun i j y => QuotientGroup.mk (s i j y, (1 : Circle))
      tangent_comp := fun i j k y hy => by
        simp only [spinCTangentIsometry_mk]
        rw [hs j k y ⟨hy.1.2, hy.2⟩, hs i j y hy.1, hs i k y ⟨hy.1.1, hy.2⟩]
        exact transitionIsometry_mul QC (c i) (c j) (c k) y
      contMDiffOn_matrix := fun i j => by
        simpa only [spinCMatrixRepresentation_mk, Circle.coe_one, one_smul] using hsm i j }
  have hraw : RawMatchesMetricCoframes L g (fun i => Q (c i)) := fun i j y hy => hs i j y hy
  have hdetL : ∀ i j y, spinCDeterminant (L.transition i j y) = 1 := fun i j y => by
    change spinCDeterminant (QuotientGroup.mk (s i j y, (1 : Circle))) = 1
    rw [spinCDeterminant_mk, one_pow]
  have hcontr : ∀ p (σ : Fin (p+1) → ι), p ≤ 2 → (cov L.baseSet σ).Nonempty →
      ContractibleSpace ↥(cov L.baseSet σ) := by
    intro p σ _ hne
    change (cov U σ).Nonempty at hne
    change ContractibleSpace ↥(cov U σ)
    rw [cov_eq_biInter] at hne ⊢
    obtain ⟨a, hsub, hconv⟩ := hUconv _ (Finset.univ_nonempty.image σ) hne
    exact contractibleSpace_of_convex_chart a hsub hconv hne
  obtain ⟨corr⟩ := exists_correction L hcech hdetL hcontr
  refine ⟨_, g, ι, L.corrected corr, fun i => Q (c i),
    (corrected_matchesMetricCoframes_iff L corr g _).2 hraw,
    fun i v => (hQ (c i) v).mono (hUV i), rfl, fun j x hx => ?_⟩
  exact metricVolumeFormAt_coframe_eq_one (EuclideanSpace.basisFun (Fin 4) ℝ) g o
    (Q (c j) x) (hQpos (c j) x (hUV j hx))

/-- Integral Čech `H³` vanishing on every compact simply connected smooth `4`-manifold. -/
def AllCechH3Vanishing : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], CechH3Vanishing X

/-- **`AllS00aInput` from integral Čech `H³` vanishing.** -/
theorem allS00aInput_of_cech (h : AllCechH3Vanishing) : AllS00aInput :=
  fun X _ _ _ _ _ _ _ _ _ => s00aInput_of_cech (h X) _

/-- **G4 discharges the hypothesis**: integral Čech `H³` vanishing on a compact simply connected
smooth `4`-manifold, from singular `H³(M; ℤ) = 0`. -/
theorem cechH3Vanishing_of_simplyConnected [SimplyConnectedSpace M] : CechH3Vanishing M :=
  fun U hU hcover hcontr n hn =>
    CechSingular.cech_three_coboundary U hU hcover integralH3_subsingleton hcontr n hn

theorem allCechH3Vanishing : AllCechH3Vanishing :=
  fun _ _ _ _ _ _ _ => cechH3Vanishing_of_simplyConnected

/-- **S00a** on a compact simply connected smooth `4`-manifold, for every orientation. -/
theorem s00aInput [SimplyConnectedSpace M] (o : ManifoldOrientation I₄ M 4) : S00aInput o :=
  s00aInput_of_cech cechH3Vanishing_of_simplyConnected o

/-- **S00a, unconditionally**: `AllS00aInput`. -/
theorem allS00aInput : AllS00aInput :=
  allS00aInput_of_cech allCechH3Vanishing

end IndexTheory.Index.S00aFromCech

#lint- only unusedArguments simpNF checkType synTaut
