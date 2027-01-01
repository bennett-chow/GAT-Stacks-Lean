import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Matrix.PosDef

/-! Uniform ellipticity of positive definite real coefficients on compact sets. -/
noncomputable section
open Set Matrix
open scoped Matrix
namespace TauCeti.PDE
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]

theorem exists_uniformlyEllipticOn_of_posDef_compact {K : Set X} (hK : IsCompact K)
    (A : X → Matrix ι ι ℝ) (hA : ContinuousOn A K) (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ l L : ℝ, UniformlyEllipticOn K A l L := by
  classical
  let V := EuclideanSpace ℝ ι
  let S := Metric.sphere (0 : V) 1
  let Q := fun z : X × V => matrixBilinearForm (A z.1) z.2 z.2
  have hB : ContinuousOn (fun x => matrixBilinearForm (A x)) K :=
    continuous_matrixBilinearForm.comp_continuousOn hA
  have hm : MapsTo Prod.fst (K ×ˢ S) K := fun _ hz => hz.1
  have hq : ContinuousOn Q (K ×ˢ S) :=
    ((hB.comp continuous_fst.continuousOn hm).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨l, hl, hlo⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).exists_forall_le' hq
    (a := 0) (by
      intro z hz
      have hnorm : ‖z.2‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hz.2
      have hne : (fun i => z.2 i) ≠ 0 := by
        intro h
        have he : z.2 = 0 := by ext i; exact congrFun h i
        simp [he] at hnorm
      simpa only [Q, matrixBilinearForm_apply, star_trivial] using
        (hpos z.1 hz.1).dotProduct_mulVec_pos hne)
  let D := K ×ˢ (S ×ˢ S)
  let P := fun z : X × V × V => matrixBilinearForm (A z.1) z.2.1 z.2.2
  have hmD : MapsTo Prod.fst D K := fun _ hz => hz.1
  have hP : ContinuousOn P D :=
    ((hB.comp continuous_fst.continuousOn hmD).clm_apply
      continuous_snd.fst.continuousOn).clm_apply continuous_snd.snd.continuousOn
  have hD : IsCompact D := hK.prod ((isCompact_sphere (0 : V) 1).prod (isCompact_sphere _ _))
  obtain ⟨C, hC⟩ := (hD.image_of_continuousOn hP.abs).bddAbove
  refine ⟨l, max l C, hl, le_max_left _ _, fun x hx => ⟨?_, ?_⟩⟩
  · intro v
    rw [← matrixBilinearForm_self]
    by_cases hv : v = 0
    · simp [hv]
    let w := (‖v‖⁻¹ : ℝ) • v
    have hw : w ∈ S := by
      simp [S, w, norm_smul, hv]
    have hd : ‖v‖ • w = v := by simp [w, smul_smul, hv]
    have h := mul_le_mul_of_nonneg_right (hlo (x, w) ⟨hx, hw⟩) (sq_nonneg ‖v‖)
    calc
      l * ‖v‖ ^ 2 ≤ Q (x, w) * ‖v‖ ^ 2 := h
      _ = matrixBilinearForm (A x) (‖v‖ • w) (‖v‖ • w) := by
        simp only [Q, map_smul, _root_.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [hd]
  · intro u v
    rw [← matrixBilinearForm_apply]
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    let u' := (‖u‖⁻¹ : ℝ) • u
    let v' := (‖v‖⁻¹ : ℝ) • v
    have hu' : u' ∈ S := by
      simp [S, u', norm_smul, hu]
    have hv' : v' ∈ S := by
      simp [S, v', norm_smul, hv]
    have hdu : ‖u‖ • u' = u := by simp [u', smul_smul, hu]
    have hdv : ‖v‖ • v' = v := by simp [v', smul_smul, hv]
    have hbound : |P (x, u', v')| ≤ max l C :=
      (hC (mem_image_of_mem _ (show (x, u', v') ∈ D from ⟨hx, hu', hv'⟩))).trans
        (le_max_right _ _)
    calc
      |matrixBilinearForm (A x) u v| =
          |matrixBilinearForm (A x) (‖u‖ • u') (‖v‖ • v')| := by rw [hdu, hdv]
      _ = |P (x, u', v')| * ‖u‖ * ‖v‖ := by
        simp only [P, map_smul, _root_.smul_apply, smul_eq_mul, abs_mul, abs_norm]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)) (norm_nonneg _)

end TauCeti.PDE
