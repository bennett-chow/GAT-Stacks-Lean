import Continuation.DiracFirstJet.Donor.SmoothCommutator
import Continuation.DiracFirstJet.SupportCompatibility
import Continuation.SpinCCompatibility.Donor.DiracFiniteEstimates

/-! The original compact-coefficient L2 bound for the differentiated input. -/
noncomputable section
namespace IndexTheory.Index.FirstOrderJetEstimate
open MeasureTheory Filter Set
open FirstOrderGraphMollification FirstOrderSmoothCommutator
open scoped ContDiff Topology
variable {n : ℕ} {V W ι : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Smooth coefficients and an actual smooth input produce an actual smooth
first-order expression, with no weak-derivative hypothesis. -/
theorem contDiff_firstOrder (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) {u : E → V} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (firstOrder a b v u) := by
  apply ContDiff.add
  · apply ContDiff.sum
    intro j _
    exact (ha j).clm_apply ((hu.contDiff_fderiv_apply (by simp)).comp
      (contDiff_id.prodMk contDiff_const))
  · exact hb.clm_apply hu

/-- A compactly supported smooth function has a genuine compactly supported
first-order image and ordinary Euclidean L2 class. -/
theorem memLp_firstOrder (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) {u : E → V} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    MemLp (firstOrder a b v u) 2 volume :=
  (contDiff_firstOrder a b v ha hb hu).continuous.memLp_of_hasCompactSupport
    (huc.of_isClosed_subset (isClosed_tsupport _)
      (SupportedMollification.tsupport_firstOrder_subset a b v u))

/-- The genuine differentiated expression has one L2 estimate chosen before
all smooth compact inputs. This is the classical commutator estimate; no
elliptic estimate or desired operator commutator is assumed. -/
theorem exists_firstJet_image_bound
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (w : E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : E → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (firstOrder a b v (fun y => fderiv ℝ u y w)) 2 volume).toReal ≤
        B * ((eLpNorm u 2 volume).toReal +
          (eLpNorm (fun y => fderiv ℝ (firstOrder a b v u) y w) 2 volume).toReal +
          ∑ j, (eLpNorm (fun y => fderiv ℝ u y (v j)) 2 volume).toReal) := by
  classical
  choose C hC using fun j => ((hac j).fderiv_apply ℝ w).exists_bound_of_continuous
    (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨C₀,hC₀⟩ := (hbc.fderiv_apply ℝ w).exists_bound_of_continuous
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  let B := 1 + (∑ j, max (C j) 0) + max C₀ 0
  have hB1 : 1 ≤ B := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => le_max_right (C j) 0)
    dsimp only [B]
    linarith [le_max_right C₀ 0]
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hBa (j : ι) (x : E) : ‖fderiv ℝ (a j) x w‖ ≤ B := by
    have hs := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => le_max_right (C k) 0)
      (Finset.mem_univ j)
    have hj := (hC j x).trans (le_max_left (C j) 0)
    dsimp only [B]
    linarith [le_max_right C₀ 0]
  have hBb (x : E) : ‖fderiv ℝ b x w‖ ≤ B := by
    have hs := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => le_max_right (C j) 0)
    have hj := (hC₀ x).trans (le_max_left C₀ 0)
    dsimp only [B]
    linarith
  refine ⟨B,hB,?_⟩
  intro u hu huc
  have hdu (z : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x z) :=
    (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hm := memLp_firstOrder a b v ha hb (hdu w) (huc.fderiv_apply ℝ w)
  have hum : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
  have hdm (j : ι) : MemLp (fun x => fderiv ℝ u x (v j)) 2 volume :=
    (hdu (v j)).continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ (v j))
  have hP := contDiff_firstOrder a b v ha hb hu
  have hPc : HasCompactSupport (firstOrder a b v u) :=
    huc.of_isClosed_subset (isClosed_tsupport _)
      (SupportedMollification.tsupport_firstOrder_subset a b v u)
  have hPm : MemLp (fun x => fderiv ℝ (firstOrder a b v u) x w) 2 volume :=
    ((hP.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hPc.fderiv_apply ℝ w)
  let f : Option ι → E → ℝ := fun i => match i with
    | none => fun x => ‖fderiv ℝ (firstOrder a b v u) x w‖
    | some j => fun x => ‖fderiv ℝ u x (v j)‖
  have hfm (i : Option ι) : MemLp (f i) 2 volume := by
    cases i with
    | none => exact hPm.norm
    | some j => exact (hdm j).norm
  have hp (x : E) : ‖firstOrder a b v (fun y => fderiv ℝ u y w) x‖ ≤
      B * (‖‖u x‖‖ + ∑ i : Option ι, ‖f i x‖) := by
    rw [firstOrder_derivative a b v (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt w]
    simp only [f,Fintype.sum_option,norm_norm]
    have he := (norm_sub_le (fderiv ℝ (firstOrder a b v u) x w -
      ∑ j, (fderiv ℝ (a j) x w) (fderiv ℝ u x (v j)))
      ((fderiv ℝ b x w) (u x))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    have hsum := (norm_sum_le (s := Finset.univ)
      (fun j => (fderiv ℝ (a j) x w) (fderiv ℝ u x (v j)))).trans
      (Finset.sum_le_sum fun j _ => ((fderiv ℝ (a j) x w).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBa j x) (norm_nonneg _)))
    have hbnd := ((fderiv ℝ b x w).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hBb x) (norm_nonneg _))
    have hmain := mul_le_mul_of_nonneg_right hB1 (norm_nonneg (fderiv ℝ (firstOrder a b v u) x w))
    rw [← Finset.mul_sum] at hsum
    nlinarith
  have h := Spin4.DiracChartEstimate4.toReal_eLpNorm_le_of_norm_le_add_sum
    hB hm.aestronglyMeasurable hum.norm hfm hp
  simp only [f,Fintype.sum_option] at h
  rw [eLpNorm_norm _ hum.aestronglyMeasurable,eLpNorm_norm _ hPm.aestronglyMeasurable] at h
  simp_rw [eLpNorm_norm _ (hdm _).aestronglyMeasurable] at h
  simpa only [add_assoc] using h
end IndexTheory.Index.FirstOrderJetEstimate
