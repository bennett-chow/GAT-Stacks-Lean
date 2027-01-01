import IndexTheory.Index.HermitianSectionH1
import IndexTheory.Index.HermitianSectionRellich
import IndexTheory.Index.HermitianSectionChartReconstruction
import IndexTheory.Index.SpinorWeakDirac4
import IndexTheory.Index.SpinCBundleSquareTransport4

/-!
# Uniform H1 bounds for the original smooth chiral Dirac operators

Actual chart inverse and tangent identities identify manifold derivatives with
the exact zero-extended Euclidean coordinates in the existing H1 graph. The
genuine frame and connection coefficients are uniformly bounded on each fixed
compact cutoff support. Reverse Riemannian density comparison and a genuine
finite smooth partition then give one bound for every original smooth section,
in both chiral directions and on the original bundle/L2/H1 carriers.

No Dirac bound, norm equivalence, elliptic estimate, or operator compactness premise is
supplied. The fixed geometric coefficient regularity is the released
SpinCFrameRegularity4, constructed for the reference connection and its smooth
determinant perturbations by existing producers. Completion extension, weak
elliptic gain and Fredholmness are separate interfaces.
-/

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section
namespace IndexTheory.Index.Spin4.DiracChartEstimate4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

section ChartDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual zero-extended H1 coordinate has the ordinary inverse-chart
derivative composed with the fixed Euclidean identification. -/
theorem fderiv_pushed_apply (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) {u : M → F}
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u ((extChartAt I a).symm z))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    fderiv ℝ (pushed I a u) (toEuclidean z) v =
      fderiv ℝ (u ∘ (extChartAt I a).symm) z (toEuclidean.symm v) := by
  have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (u ∘ (extChartAt I a).symm) z :=
    (hu.comp z hi).differentiableAt
  have ht : toEuclidean z ∈ chartTargetEuclid (I := I) a := ⟨z, hz, rfl⟩
  have heq : pushed I a u =ᶠ[𝓝 (toEuclidean z)]
      (u ∘ (extChartAt I a).symm) ∘ toEuclidean.symm := by
    filter_upwards [(chartTargetEuclid_isOpen (I := I) a).mem_nhds ht] with y hy
    exact pushed_apply_of_mem I a u hy
  rw [heq.fderiv_eq]
  have hd' : HasFDerivAt (u ∘ (extChartAt I a).symm)
      (fderiv ℝ (u ∘ (extChartAt I a).symm) z) (toEuclidean.symm (toEuclidean z)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd.hasFDerivAt
  have hc := hd'.comp (toEuclidean z) toEuclidean.symm.hasFDerivAt
  simpa only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using congrArg (fun L => L v) hc.fderiv

/-- Genuine manifold directional derivatives are the exact H1 chart
derivatives on the transported tangent vector. No support or global smoothness
assumption is needed for this local identity. -/
theorem mvfderiv_inverseChart_eq_fderiv_pushed (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) {u : M → F}
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u ((extChartAt I a).symm z))
    (X : ∀ x : M, TangentSpace I x) :
    mvfderiv I u ((extChartAt I a).symm z) (X ((extChartAt I a).symm z)) =
      fderiv ℝ (pushed I a u) (toEuclidean z)
        (toEuclidean (frameChartDirection a X z)) := by
  rw [fderiv_pushed_apply a hz hu, ContinuousLinearEquiv.symm_apply_apply,
    BundleSquareTransport4.fderiv_inverseChart_apply a hz hu,
    mfderiv_inverseChart_frameChartDirection a X hz]

/-- The preceding comparison at any point of the selected base-chart source;
the tangent coordinates are those of its actual tangent trivialization. -/
theorem mvfderiv_eq_fderiv_pushed (a : M) {x : M}
    (hx : x ∈ (chartAt H a).source) {u : M → F}
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u x) (X : ∀ y : M, TangentSpace I y) :
    mvfderiv I u x (X x) =
      fderiv ℝ (pushed I a u) (toEuclidean (extChartAt I a x))
        (toEuclidean (chartESectionRepr (I := I) a X x)) := by
  have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hx
  have h := mvfderiv_inverseChart_eq_fderiv_pushed a ((extChartAt I a).map_source hxs)
    (by simpa only [(extChartAt I a).left_inv hxs] using hu) X
  have hc : (extChartAt I a).symm (extChartAt I a x) = x := (extChartAt I a).left_inv hxs
  rw [hc] at h
  simpa only [frameChartDirection, hc] using h

end ChartDerivative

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
      exact mul_nonneg hB (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  · rw [pushed_apply_of_notMem I a u hy, norm_zero]
    exact mul_nonneg hB (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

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

section CutoffSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [∀ x, InnerProductSpace ℂ (V x)] [VectorBundle ℂ F V] in
/-- Multiplication by a genuine smooth cutoff is performed on the original
smooth-section carrier and has the expected closed norm-support. -/
theorem tsupport_norm_cutoff_section (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I F ∞ V) :
    tsupport (fun x => ‖(ρ • s) x‖) ⊆ tsupport (ρ : M → ℝ) := by
  apply closure_mono
  intro x hx
  change ‖(ρ • s) x‖ ≠ 0 at hx
  change ρ x ≠ 0
  intro hz
  apply hx
  change ‖ρ x • s x‖ = 0
  rw [hz, zero_smul, norm_zero]

omit [IsScalarTower ℝ ℂ F] in
/-- The cutoff coordinate map is exactly the coordinate of the cutoff
section wherever the actual bundle trivialization is valid. -/
theorem cutoffCoordinates_eq_trivialization_cutoff (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I F ∞ V) {x : M}
    (hx : x ∈ (trivializationAt F V b).baseSet) :
    cutoffCoordinates I b ρ s x =
      (trivializationAt F V b ⟨x, (ρ • s) x⟩).2 := by
  rw [cutoffCoordinates,
    (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hx]
  have hc := (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℝ) hx
  change ρ x • (trivializationAt F V b ⟨x, s x⟩).2 =
    (trivializationAt F V b ⟨x, ρ x • s x⟩).2
  rw [← congrFun hc (s x), ← congrFun hc (ρ x • s x), map_smul]

/-- Actual bundle coordinates, set to zero by `linearMapAt` outside the
trivialization. Smoothness is derived below for supported sections. -/
def sectionCoordinates (b : M) (s : ContMDiffSection I F ∞ V) (x : M) : F :=
  (trivializationAt F V b).linearMapAt ℂ x (s x)

omit [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem sectionCoordinates_tsupport (b : M) (s : ContMDiffSection I F ∞ V) :
    tsupport (sectionCoordinates b s) ⊆ tsupport (fun x => ‖s x‖) := by
  apply closure_mono
  intro x hx
  change (trivializationAt F V b).linearMapAt ℂ x (s x) ≠ 0 at hx
  change ‖s x‖ ≠ 0
  intro hn
  apply hx
  rw [norm_eq_zero.mp hn, map_zero]

omit [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem norm_sectionCoordinates [HermitianSectionL2.UnitaryAtlas F V]
    (b : M) (s : ContMDiffSection I F ∞ V)
    (hs : tsupport (fun x => ‖s x‖) ⊆ (trivializationAt F V b).baseSet) (x : M) :
    ‖sectionCoordinates b s x‖ = ‖s x‖ := by
  by_cases hx : s x = 0
  · simp only [sectionCoordinates, hx, map_zero, norm_zero]
  · have hxb := hs (subset_tsupport (fun y => ‖s y‖) (by simpa only [Function.mem_support,
      norm_ne_zero_iff] using hx))
    rw [sectionCoordinates, (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hxb]
    exact HermitianSectionLocalL2.norm_trivializationAt b x hxb (s x)

omit [IsScalarTower ℝ ℂ F] in
theorem contMDiff_sectionCoordinates [ContMDiffVectorBundle ∞ F V I]
    (b : M) (s : ContMDiffSection I F ∞ V)
    (hs : tsupport (fun x => ‖s x‖) ⊆ (trivializationAt F V b).baseSet) :
    ContMDiff I 𝓘(ℝ, F) ∞ (sectionCoordinates b s) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxb := hs (sectionCoordinates_tsupport b s hx)
  have hc := ((trivializationAt F V b).contMDiffAt_section_iff hxb).mp s.contMDiff.contMDiffAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V b).open_baseSet.mem_nhds hxb] with y hy
  exact congrFun ((trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hy) (s y)

end CutoffSections

section ChiralCutoffs
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem positiveCoordinates_cutoff_eventuallyEq (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hx : x ∈ C.baseSet (C.indexAt b)) :
    coreChartCoordinates C.positiveRealCore (C.indexAt b) (ρ • s) =ᶠ[𝓝 x]
      cutoffCoordinates I b ρ s := by
  filter_upwards [(C.isOpen_baseSet (C.indexAt b)).mem_nhds hx] with y hy
  exact (cutoffCoordinates_eq_trivialization_cutoff b ρ s hy).symm

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem negativeCoordinates_cutoff_eventuallyEq (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hx : x ∈ C.baseSet (C.indexAt b)) :
    coreChartCoordinates C.negativeRealCore (C.indexAt b) (ρ • s) =ᶠ[𝓝 x]
      cutoffCoordinates I b ρ s := by
  filter_upwards [(C.isOpen_baseSet (C.indexAt b)).mem_nhds hx] with y hy
  exact (cutoffCoordinates_eq_trivialization_cutoff b ρ s hy).symm

variable {C} (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)

include hmatch in
set_option backward.isDefEq.respectTransparency false in
/-- The actual positive Dirac operator on a cutoff section uses precisely
the zero-extended coordinate function whose partials enter the H1 graph. -/
theorem bundleDiracPlus_cutoff_chartFormula (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    (C.negativeCore.localTriv (C.indexAt b) ⟨x, bundleDiracPlus A g q
      (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x⟩).2 =
      ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
          (toEuclidean (chartESectionRepr (I := I) a
            (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) x)) +
          A.positiveForm (C.indexAt b) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
            (cutoffCoordinates I b ρ s x)) := by
  have he := positiveCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.positiveRealCore (C.indexAt b) (ρ • s)) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    rw [he.self_of_nhds]
    rfl
  rw [bundleDiracPlus_localFormula A g q hmatch (ρ • s).mdifferentiableAt
    (C.indexAt b) hxb, hd, he.self_of_nhds]
  apply Finset.sum_congr rfl
  intro r _
  rw [mvfderiv_eq_fderiv_pushed a hxa
    ((contMDiff_cutoffCoordinates I b ρ.contMDiff hb s).mdifferentiable (by simp) x)
    (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))]
  rfl

include hmatch in
set_option backward.isDefEq.respectTransparency false in
/-- The actual negative Dirac operator on a cutoff section uses precisely
the zero-extended coordinate function whose partials enter the H1 graph. -/
theorem bundleDiracMinus_cutoff_chartFormula (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    (C.positiveCore.localTriv (C.indexAt b) ⟨x, bundleDiracMinus A g q
      (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x⟩).2 =
      ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
        (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
          (toEuclidean (chartESectionRepr (I := I) a
            (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) x)) +
          A.negativeForm (C.indexAt b) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
            (cutoffCoordinates I b ρ s x)) := by
  have he := negativeCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.negativeRealCore (C.indexAt b) (ρ • s)) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    rw [he.self_of_nhds]
    rfl
  rw [bundleDiracMinus_localFormula A g q hmatch (ρ • s).mdifferentiableAt
    (C.indexAt b) hxb, hd, he.self_of_nhds]
  apply Finset.sum_congr rfl
  intro r _
  rw [mvfderiv_eq_fderiv_pushed a hxa
    ((contMDiff_cutoffCoordinates I b ρ.contMDiff hb s).mdifferentiable (by simp) x)
    (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))]
  rfl

/-- The coefficient bound is computed from the actual coordinate frame and
the actual positive connection, with fixed Clifford operator norms. -/
def positiveChartCoefficientBound (a b : M) (x : M) : ℝ :=
  ∑ r : Fin 4,
    ‖(chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ‖ *
      (‖toEuclidean (chartESectionRepr (I := I) a
        (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) x)‖ +
        ‖A.positiveForm (C.indexAt b) x
          (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖)

omit [I.Boundaryless] in
theorem positiveChartCoefficientBound_nonneg (a b : M) (x : M) :
    0 ≤ positiveChartCoefficientBound A g q a b x := by
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [I.Boundaryless] in
theorem continuousOn_positiveChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ContinuousOn (positiveChartCoefficientBound A g q a b) K := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro r _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · apply ContinuousAt.norm
    have hbase : x ∈ (trivializationAt E4 (TangentSpace I) a).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
    have hX := ((R.frame_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)))
    have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hX
    exact toEuclidean.continuous.continuousAt.comp hc.continuousAt
  · exact (((R.positiveForm_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx))).continuousAt).norm

omit [I.Boundaryless] in
theorem exists_positiveChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, positiveChartCoefficientBound A g q a b x ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuousOn_positiveChartCoefficientBound A g q R a b ha hb)
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

include hmatch in
set_option backward.isDefEq.respectTransparency false in
/-- Pointwise estimate for the ACTUAL cutoff Dirac output, using the exact
H1 coordinate function and its actual ordinary coordinate partials. -/
theorem norm_bundleDiracPlus_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    ‖bundleDiracPlus A g q
      (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x‖ ≤
      positiveChartCoefficientBound A g q a b x *
        (‖cutoffCoordinates I b ρ s x‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
              (EuclideanSpace.single k 1)‖) := by
  rw [← HermitianSectionLocalL2.norm_trivializationAt (F := negativeSpinors) b x hxb
    (bundleDiracPlus A g q
      (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x)]
  change ‖(C.negativeCore.localTriv (C.indexAt b) ⟨x, bundleDiracPlus A g q
    (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x⟩).2‖ ≤ _
  rw [bundleDiracPlus_cutoff_chartFormula A g q hmatch a b ρ hb s hxa hxb]
  exact norm_firstOrder_sum_le
    (fun r => (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
    (fun r => toEuclidean (chartESectionRepr (I := I) a
      (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) x))
    (fun r => A.positiveForm (C.indexAt b) x
      (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)))
    (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x)))
    (cutoffCoordinates I b ρ s x)

/-- The coefficient bound is computed from the actual coordinate frame and
the actual negative connection, with fixed Clifford operator norms. -/
def negativeChartCoefficientBound (a b : M) (x : M) : ℝ :=
  ∑ r : Fin 4,
    ‖(chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ‖ *
      (‖toEuclidean (chartESectionRepr (I := I) a
        (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) x)‖ +
        ‖A.negativeForm (C.indexAt b) x
          (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖)

omit [I.Boundaryless] in
theorem negativeChartCoefficientBound_nonneg (a b : M) (x : M) :
    0 ≤ negativeChartCoefficientBound A g q a b x := by
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [I.Boundaryless] in
theorem continuousOn_negativeChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ContinuousOn (negativeChartCoefficientBound A g q a b) K := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro r _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · apply ContinuousAt.norm
    have hbase : x ∈ (trivializationAt E4 (TangentSpace I) a).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
    have hX := ((R.frame_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)))
    have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hX
    exact toEuclidean.continuous.continuousAt.comp hc.continuousAt
  · exact (((R.negativeForm_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx))).continuousAt).norm

omit [I.Boundaryless] in
theorem exists_negativeChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, negativeChartCoefficientBound A g q a b x ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuousOn_negativeChartCoefficientBound A g q R a b ha hb)
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

include hmatch in
set_option backward.isDefEq.respectTransparency false in
/-- Pointwise estimate for the ACTUAL cutoff Dirac output, using the exact
H1 coordinate function and its actual ordinary coordinate partials. -/
theorem norm_bundleDiracMinus_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    ‖bundleDiracMinus A g q
      (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x‖ ≤
      negativeChartCoefficientBound A g q a b x *
        (‖cutoffCoordinates I b ρ s x‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
              (EuclideanSpace.single k 1)‖) := by
  rw [← HermitianSectionLocalL2.norm_trivializationAt (F := positiveSpinors) b x hxb
    (bundleDiracMinus A g q
      (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x)]
  change ‖(C.positiveCore.localTriv (C.indexAt b) ⟨x, bundleDiracMinus A g q
    (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x⟩).2‖ ≤ _
  rw [bundleDiracMinus_cutoff_chartFormula A g q hmatch a b ρ hb s hxa hxb]
  exact norm_firstOrder_sum_le
    (fun r => (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
    (fun r => toEuclidean (chartESectionRepr (I := I) a
      (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) x))
    (fun r => A.negativeForm (C.indexAt b) x
      (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)))
    (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x)))
    (cutoffCoordinates I b ρ s x)

end ChiralCutoffs

section SectionL2
open MeasureTheory HermitianSectionL2 HermitianSectionChartReconstruction
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One reverse density constant controls every actual smooth bundle section
supported in the same compact set, through its actual zero-extended coordinates. -/
theorem exists_smooth_norm_le_pushed_sectionCoordinates (g : SmoothRiemannianMetric I M)
    (a b : M) {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source)
    (hKb : K ⊆ (trivializationAt F V b).baseSet) :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      ‖s‖ ≤ C * (eLpNorm
        (pushed I a (sectionCoordinates b (toSection I (riemannianVolumeMeasure I M g) s)))
        2 volume).toReal := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_le_pushed (F := F) I g a hK hKa
  refine ⟨C, hC, ?_⟩
  intro s hs
  let μ := riemannianVolumeMeasure I M g
  let u := sectionCoordinates b (toSection I μ s)
  have hu : ContMDiff I 𝓘(ℝ, F) ∞ u :=
    contMDiff_sectionCoordinates b (toSection I μ s) (hs.trans hKb)
  have huK : tsupport u ⊆ K := (sectionCoordinates_tsupport b (toSection I μ s)).trans hs
  have hp := pushed_memLp I a hK hKa huK hu
  have hnorm : (fun x => ‖u x‖) = fun x => ‖toSection I μ s x‖ :=
    funext (norm_sectionCoordinates b (toSection I μ s) (hs.trans hKb))
  have hn : eLpNorm u 2 μ = eLpNorm (fun x => ‖toSection I μ s x‖) 2 μ := by
    rw [← eLpNorm_norm u hu.continuous.aestronglyMeasurable, hnorm]
  have h := hbound u hu huK
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hp.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, hn] at ht
  rw [smoothL2_norm_eq_eLpNorm_norm I μ s]
  exact ht

end SectionL2

section LocalDiracL2
open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def positiveCutoffSection (ρ : C^∞⟮I, M; ℝ⟯) (s : PositiveSmoothL2 C g) : PositiveSmoothL2 C g :=
  (ρ • toSection I (riemannianVolumeMeasure I M g) s :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)

def negativeCutoffSection (ρ : C^∞⟮I, M; ℝ⟯) (s : NegativeSmoothL2 C g) : NegativeSmoothL2 C g :=
  (ρ • toSection I (riemannianVolumeMeasure I M g) s :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)

set_option backward.isDefEq.respectTransparency false in
/-- A fixed nonnegative constant controls the actual positive Dirac image of
every cutoff section by the exact value and derivative coordinates used in H1. -/
theorem exists_norm_positiveTestOperator_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖WeakDirac4.positiveTestOperator A g q hmatch R (positiveCutoffSection g ρ s)‖ ≤
        B * (‖smoothChartL2 I g a b ρ.contMDiff ha hb s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I a b ρ.contMDiff ha hb (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B, hB, hbound⟩ := exists_positiveChartCoefficientBound A g q R a b hK ha hb
  obtain ⟨D, hD, hreverse⟩ := exists_smooth_norm_le_pushed_sectionCoordinates
    (F := negativeSpinors) (V := C.negativeCore.Fiber) g a b hK ha hb
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber := ρ • toSection I μ s
  let d : NegativeSmoothL2 C g := WeakDirac4.positiveTestOperator A g q hmatch R t
  have hds : tsupport (fun x => ‖toSection I μ d x‖) ⊆ tsupport (ρ : M → ℝ) :=
    (WeakDirac4.tsupport_bundleDiracPlus_subset A g q t).trans
      (tsupport_norm_cutoff_section ρ (toSection I μ s))
  let u := sectionCoordinates b (toSection I μ d)
  let v := cutoffCoordinates I b ρ (toSection I μ s)
  let w (k : Fin (Module.finrank ℝ E4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ (toSection I μ s)) y (EuclideanSpace.single k 1)
  have hu : ContMDiff I 𝓘(ℝ, negativeSpinors) ∞ u :=
    contMDiff_sectionCoordinates b (toSection I μ d) (hds.trans hb)
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    (sectionCoordinates_tsupport b (toSection I μ d)).trans hds
  have hp := pushed_memLp I a hK ha huK hu
  have hpoint : ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    rw [norm_sectionCoordinates b (toSection I μ d) (hds.trans hb) x]
    exact (norm_bundleDiracPlus_cutoff_le A g q hmatch a b ρ hb
      (toSection I μ s) (ha hx) (hb hx)).trans
        (mul_le_mul_of_nonneg_right (hbound x hx)
          (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb (toSection I μ s)
  have hw (k : Fin (Module.finrank ℝ E4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb (toSection I μ s) (EuclideanSpace.single k 1)
  have hlocal := toReal_eLpNorm_le_of_norm_le_add_sum hB hp.aestronglyMeasurable hv hw hpoint
  have hglobal := (hreverse d hds).trans (mul_le_mul_of_nonneg_left hlocal hD.le)
  simpa only [smoothChartL2, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_toLp, mul_assoc, d, positiveCutoffSection, t, u, v, w, μ] using hglobal

set_option backward.isDefEq.respectTransparency false in
/-- A fixed nonnegative constant controls the actual negative Dirac image of
every cutoff section by the exact value and derivative coordinates used in H1. -/
theorem exists_norm_negativeTestOperator_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖WeakDirac4.negativeTestOperator A g q hmatch R (negativeCutoffSection g ρ s)‖ ≤
        B * (‖smoothChartL2 I g a b ρ.contMDiff ha hb s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I a b ρ.contMDiff ha hb (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B, hB, hbound⟩ := exists_negativeChartCoefficientBound A g q R a b hK ha hb
  obtain ⟨D, hD, hreverse⟩ := exists_smooth_norm_le_pushed_sectionCoordinates
    (F := positiveSpinors) (V := C.positiveCore.Fiber) g a b hK ha hb
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber := ρ • toSection I μ s
  let d : PositiveSmoothL2 C g := WeakDirac4.negativeTestOperator A g q hmatch R t
  have hds : tsupport (fun x => ‖toSection I μ d x‖) ⊆ tsupport (ρ : M → ℝ) :=
    (WeakDirac4.tsupport_bundleDiracMinus_subset A g q t).trans
      (tsupport_norm_cutoff_section ρ (toSection I μ s))
  let u := sectionCoordinates b (toSection I μ d)
  let v := cutoffCoordinates I b ρ (toSection I μ s)
  let w (k : Fin (Module.finrank ℝ E4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ (toSection I μ s)) y (EuclideanSpace.single k 1)
  have hu : ContMDiff I 𝓘(ℝ, positiveSpinors) ∞ u :=
    contMDiff_sectionCoordinates b (toSection I μ d) (hds.trans hb)
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    (sectionCoordinates_tsupport b (toSection I μ d)).trans hds
  have hp := pushed_memLp I a hK ha huK hu
  have hpoint : ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    rw [norm_sectionCoordinates b (toSection I μ d) (hds.trans hb) x]
    exact (norm_bundleDiracMinus_cutoff_le A g q hmatch a b ρ hb
      (toSection I μ s) (ha hx) (hb hx)).trans
        (mul_le_mul_of_nonneg_right (hbound x hx)
          (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb (toSection I μ s)
  have hw (k : Fin (Module.finrank ℝ E4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb (toSection I μ s) (EuclideanSpace.single k 1)
  have hlocal := toReal_eLpNorm_le_of_norm_le_add_sum hB hp.aestronglyMeasurable hv hw hpoint
  have hglobal := (hreverse d hds).trans (mul_le_mul_of_nonneg_left hlocal hD.le)
  simpa only [smoothChartL2, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_toLp, mul_assoc, d, negativeCutoffSection, t, u, v, w, μ] using hglobal

set_option backward.isDefEq.respectTransparency false in
/-- The ORIGINAL positive smooth Dirac operator is bounded by the actual
finite-chart H1 graph norm, with one constant for every original section. -/
theorem exists_norm_positiveTestOperator_le_H1 {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖WeakDirac4.positiveTestOperator A g q hmatch R s‖ ≤
        B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  choose B hB hbound using fun j =>
    exists_norm_positiveTestOperator_cutoff_le A g q hmatch R (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ E4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N, Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN), ?_⟩
  intro s
  have hsum : (∑ j, positiveCutoffSection g (ρ j) s) = s := by
    change (∑ j, ρ j • toSection I (riemannianVolumeMeasure I M g) s :
      ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) = toSection I _ s
    exact sum_partition_smul ρ (toSection I _ s)
  have hD : WeakDirac4.positiveTestOperator A g q hmatch R s =
      ∑ j, WeakDirac4.positiveTestOperator A g q hmatch R (positiveCutoffSection g (ρ j) s) := by
    rw [← map_sum, hsum]
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        N * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
    have hv : ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, none)
    have hd (k : Fin (Module.finrank ℝ E4)) :
        ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, some k)
    calc
      _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ∑ _k : Fin (Module.finrank ℝ E4), ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
        add_le_add hv (Finset.sum_le_sum (fun k _ => hd k))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]; ring
  rw [hD]
  calc
    _ ≤ ∑ j, ‖WeakDirac4.positiveTestOperator A g q hmatch R (positiveCutoffSection g (ρ j) s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, (B j * N) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j s).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The ORIGINAL negative smooth Dirac operator is bounded by the actual
finite-chart H1 graph norm, with one constant for every original section. -/
theorem exists_norm_negativeTestOperator_le_H1 {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖WeakDirac4.negativeTestOperator A g q hmatch R s‖ ≤
        B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  choose B hB hbound using fun j =>
    exists_norm_negativeTestOperator_cutoff_le A g q hmatch R (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ E4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N, Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN), ?_⟩
  intro s
  have hsum : (∑ j, negativeCutoffSection g (ρ j) s) = s := by
    change (∑ j, ρ j • toSection I (riemannianVolumeMeasure I M g) s :
      ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) = toSection I _ s
    exact sum_partition_smul ρ (toSection I _ s)
  have hD : WeakDirac4.negativeTestOperator A g q hmatch R s =
      ∑ j, WeakDirac4.negativeTestOperator A g q hmatch R (negativeCutoffSection g (ρ j) s) := by
    rw [← map_sum, hsum]
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        N * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
    have hv : ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, none)
    have hd (k : Fin (Module.finrank ℝ E4)) :
        ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, some k)
    calc
      _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ∑ _k : Fin (Module.finrank ℝ E4), ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
        add_le_add hv (Finset.sum_le_sum (fun k _ => hd k))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]; ring
  rw [hD]
  calc
    _ ≤ ∑ j, ‖WeakDirac4.negativeTestOperator A g q hmatch R (negativeCutoffSection g (ρ j) s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, (B j * N) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j s).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

end LocalDiracL2
end IndexTheory.Index.Spin4.DiracChartEstimate4
