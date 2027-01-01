import Continuation.SpinCCompatibility.Donor.SmoothScalarSections
import Continuation.SpinCCompatibility.Donor.HermitianSectionH1
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.Spin4.DiracChartEstimate4
open Bundle Filter Set Manifold DifferentialGeometry
open HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
open scoped IndexTheory.Index.ComplexSmoothSections

section PushedNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  {κ : Type*} [Fintype κ]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A supported pointwise manifold bound transports to the actual zero
extension. Only the genuine compact-chart estimate will supply the bound. -/
theorem norm_pushed_le_of_bound (a : M) {K : Set M} {u : M → F} {v : M → G}
    {w : κ → EuStd → G} {B : ℝ} (hB : 0 ≤ B) (hu : tsupport u ⊆ K)
    (h : ∀ x ∈ K, ‖u x‖ ≤ B *
      (‖v x‖ + ∑ k, ‖w k (toEuclidean (extChartAt I a x))‖)) :
    ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
  intro y
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · obtain ⟨z, hz, rfl⟩ := hy
    have hyt : toEuclidean z ∈ chartTargetEuclid (I := I) a := ⟨z, hz, rfl⟩
    rw [pushed_apply_of_mem I a u hyt, pushed_apply_of_mem I a v hyt,
      ContinuousLinearEquiv.symm_apply_apply]
    by_cases hx : (extChartAt I a).symm z ∈ K
    · simpa only [(extChartAt I a).right_inv hz] using h ((extChartAt I a).symm z) hx
    · have hu0 : u ((extChartAt I a).symm z) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hxu => hx (hu hxu))
      rw [hu0, norm_zero]
      exact mul_nonneg hB
        (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  · rw [pushed_apply_of_notMem I a u hy, norm_zero]
    exact mul_nonneg hB
      (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

end PushedNorm

section Partition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {J : Type*} [Fintype J]

/-- The finite genuine smooth partition reconstructs the original smooth
section in its actual dependent bundle carrier. -/
theorem sum_partition_smul
    (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (s : ContMDiffSection I F ∞ V) : (∑ j, ρ j • s) = s := by
  classical
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.finset_sum_apply]
  simp only [ContMDiffSection.coe_smulContMDiffMap]
  rw [← Finset.sum_smul]
  have hρ : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  rw [hρ, one_smul]

end Partition

section FiniteEstimate
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A direction derivative is bounded by the direction's Euclidean norm
times the sum of the norms of the actual standard partial derivatives. -/
theorem norm_apply_le_norm_mul_sum_coordinate
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (v : EuclideanSpace ℝ (Fin n)) :
    ‖L v‖ ≤ ‖v‖ * ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖ := by
  have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  have hL : L v = ∑ k : Fin n, v k • L (EuclideanSpace.single k 1) := by
    calc
      L v = L (∑ k : Fin n, v k • EuclideanSpace.single k 1) := congrArg L hv
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖L v‖ = ‖∑ k : Fin n, v k • L (EuclideanSpace.single k 1)‖ := congrArg norm hL
    _ ≤ ∑ k : Fin n, ‖v k • L (EuclideanSpace.single k 1)‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, ‖v k‖ * ‖L (EuclideanSpace.single k 1)‖ := by
      simp only [norm_smul]
    _ ≤ ∑ k : Fin n, ‖v‖ * ‖L (EuclideanSpace.single k 1)‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v k) (norm_nonneg _)
    _ = ‖v‖ * ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖ :=
      (Finset.mul_sum _ _ _).symm

theorem norm_firstOrder_sum_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {κ : Type*} [Fintype κ] (S : κ → F →L[ℝ] G)
    (v : κ → EuclideanSpace ℝ (Fin n)) (B : κ → F →L[ℝ] F)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (w : F) :
    ‖∑ r, S r (L (v r) + B r w)‖ ≤
      (∑ r, ‖S r‖ * (‖v r‖ + ‖B r‖)) *
        (‖w‖ + ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖) := by
  calc
    _ ≤ ∑ r, ‖S r (L (v r) + B r w)‖ := norm_sum_le _ _
    _ ≤ ∑ r, (‖S r‖ * (‖v r‖ + ‖B r‖)) *
        (‖w‖ + ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖) := by
      apply Finset.sum_le_sum
      intro r _
      have hsum : 0 ≤ ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hcoeff : ‖v r‖ * (∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖) +
          ‖B r‖ * ‖w‖ ≤ (‖v r‖ + ‖B r‖) *
            (‖w‖ + ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖) := by
        nlinarith [norm_nonneg (v r), norm_nonneg (B r), norm_nonneg w]
      calc
        _ ≤ ‖S r‖ * ‖L (v r) + B r w‖ := (S r).le_opNorm _
        _ ≤ ‖S r‖ * (‖L (v r)‖ + ‖B r w‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ ‖S r‖ * (‖v r‖ * (∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖) +
            ‖B r‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (norm_apply_le_norm_mul_sum_coordinate L (v r)) ((B r).le_opNorm w))
            (norm_nonneg _)
        _ ≤ ‖S r‖ * ((‖v r‖ + ‖B r‖) *
            (‖w‖ + ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖)) :=
          mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
    _ = _ := (Finset.sum_mul _ _ _).symm

end FiniteEstimate

section FiniteLpEstimate
open MeasureTheory Filter
open scoped BigOperators ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  {κ : Type*} [Fintype κ]
  {u : X → F} {v : X → G} {w : κ → X → G} {B : ℝ}

/-- A finite pointwise majorant controls the genuine extended L2 seminorm. -/
theorem eLpNorm_le_of_norm_le_add_sum
    (hB : 0 ≤ B) (hu : AEStronglyMeasurable u μ)
    (hv : MemLp v 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (h : ∀ x, ‖u x‖ ≤ B * (‖v x‖ + ∑ k, ‖w k x‖)) :
    eLpNorm u 2 μ ≤ ENNReal.ofReal B *
      (eLpNorm v 2 μ + ∑ k, eLpNorm (w k) 2 μ) := by
  have hmajor : eLpNorm u 2 μ ≤ ENNReal.ofReal B *
      eLpNorm (fun x => ‖v x‖ + ∑ k, ‖w k x‖) 2 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu _ 2
    exact Eventually.of_forall fun x => (h x).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hB)
  have htriangle : eLpNorm (fun x => ‖v x‖ + ∑ k, ‖w k x‖) 2 μ ≤
      eLpNorm v 2 μ + ∑ k, eLpNorm (w k) 2 μ := by
    calc
      _ = eLpNorm ((fun x => ‖v x‖) + ∑ k, fun x => ‖w k x‖) 2 μ := by
        congr 1
        funext x
        simp only [Pi.add_apply, Finset.sum_apply]
      _ ≤ eLpNorm (fun x => ‖v x‖) 2 μ +
          eLpNorm (∑ k, fun x => ‖w k x‖) 2 μ := eLpNorm_add_le (by norm_num)
      _ ≤ eLpNorm (fun x => ‖v x‖) 2 μ +
          ∑ k, eLpNorm (fun x => ‖w k x‖) 2 μ :=
        add_le_add le_rfl (eLpNorm_sum_le (μ := μ) (p := 2)
          (f := fun k x => ‖w k x‖) (s := Finset.univ) (by norm_num))
      _ = _ := by
        rw [eLpNorm_norm _ hv.aestronglyMeasurable]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        exact eLpNorm_norm _ (hw k).aestronglyMeasurable
  exact hmajor.trans (mul_le_mul' le_rfl htriangle)

/-- The same bound for the real-valued L2 seminorms; finiteness is derived
from the supplied L2 majorant functions before applying `toReal`. -/
theorem toReal_eLpNorm_le_of_norm_le_add_sum
    (hB : 0 ≤ B) (hu : AEStronglyMeasurable u μ)
    (hv : MemLp v 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (h : ∀ x, ‖u x‖ ≤ B * (‖v x‖ + ∑ k, ‖w k x‖)) :
    (eLpNorm u 2 μ).toReal ≤ B *
      ((eLpNorm v 2 μ).toReal + ∑ k, (eLpNorm (w k) 2 μ).toReal) := by
  have hsum : (∑ k, eLpNorm (w k) 2 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => (hw k).ne
  have hfinite : ENNReal.ofReal B *
      (eLpNorm v 2 μ + ∑ k, eLpNorm (w k) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hv.ne, hsum⟩)
  have ht := ENNReal.toReal_mono hfinite
    (eLpNorm_le_of_norm_le_add_sum hB hu hv hw h)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_add hv.ne hsum, ENNReal.toReal_sum (fun k _ => (hw k).ne)] using ht

/-- On actual Lp representatives this is the ordinary norm estimate. -/
theorem norm_toLp_le_of_norm_le_add_sum
    (hB : 0 ≤ B) (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (h : ∀ x, ‖u x‖ ≤ B * (‖v x‖ + ∑ k, ‖w k x‖)) :
    ‖hu.toLp u‖ ≤ B * (‖hv.toLp v‖ + ∑ k, ‖(hw k).toLp (w k)‖) := by
  simpa only [Lp.norm_toLp] using
    toReal_eLpNorm_le_of_norm_le_add_sum hB hu.aestronglyMeasurable hv hw h

end FiniteLpEstimate

end IndexTheory.Index.Spin4.DiracChartEstimate4
