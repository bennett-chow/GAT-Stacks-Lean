import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Embedding
import DifferentialGeometry.Analysis.Calculus.Retraction.Compact
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Explicit coordinate projections and a neighborhood retraction of the actual body image. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {J M : Type*} [Fintype J] [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : J → M} {r : ℝ} {φ : J → OpenPartialHomeomorph (Coordinates n) M}
local notation "E" => Coordinates n
local notation "V" => J → Coordinates n × ℝ

private def bodyReciprocal (a : ℝ) := a / (a^2 + Real.smoothTransition (1-4*a))

private theorem bodyReciprocal_smooth : ContDiff ℝ ∞ bodyReciprocal := by
  refine contDiff_id.div ((contDiff_id.pow 2).add (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))) ?_
  intro a
  by_cases ha : a = 0
  · simp [ha]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (Real.smoothTransition.nonneg _)).ne'

private theorem bodyReciprocal_eq {a : ℝ} (ha : 1 / 2 < a) : bodyReciprocal a = a⁻¹ := by
  rw [bodyReciprocal,Real.smoothTransition.zero_of_nonpos (by linarith),add_zero]
  field_simp

/-- A globally smooth coordinate readout, equal to the true inverse coordinate wherever the
scalar block exceeds 1 / 2. -/
def bodyReadout (j : J) (v : V) : E := bodyReciprocal (v j).2 • (v j).1

omit [Fintype J] in
theorem bodyReadout_of_unit_block {j : J} {v : V} {z : E} (hv : v j = (z, 1)) :
    bodyReadout j v = z := by
  simp only [bodyReadout,hv,bodyReciprocal_eq (by norm_num : (1 / 2 : ℝ) < 1),inv_one,one_smul]

theorem bodyReadout_smooth (j : J) : ContDiff ℝ ∞ (bodyReadout (n := n) j) :=
  (bodyReciprocal_smooth.comp (contDiff_snd.comp (contDiff_apply ℝ _ j))).smul
    (contDiff_fst.comp (contDiff_apply ℝ _ j))

omit [Fintype J] [T2Space M] in
theorem bodyReadout_image (h : ∀ j, IsChart g (x j) r (φ j)) (b : ContDiffBump (0 : E))
    (j : J) (y : M) (hy : 1 / 2 < (bodyChartMap φ r b y j).2) :
    ∃ z ∈ ball (0 : E) r, φ j z = y ∧ bodyReadout j (bodyChartMap φ r b y) = z := by
  by_cases hmem : y ∈ φ j '' ball 0 r
  · obtain ⟨z,hz,rfl⟩ := hmem
    have he : bodyChartMap φ r b (φ j z) j = (b z • z,b z) := (h j).transplant_comp _ hz
    rw [he] at hy
    refine ⟨z,hz,rfl,?_⟩
    simp only [bodyReadout,he,bodyReciprocal_eq hy,smul_smul,
      inv_mul_cancel₀ (by linarith : b z ≠ 0),
      one_smul]
  · change 1 / 2 < ((φ j '' ball 0 r).indicator _ y : E × ℝ).2 at hy
    rw [indicator_of_notMem hmem] at hy
    norm_num at hy

private theorem smooth_cutoff_on_parameter (β : ContDiffBump (0 : E)) (hr : β.rOut < r)
    {G : E → V} (hG : ContDiffOn ℝ ∞ G (ball 0 r)) :
    ContDiff ℝ ∞ (fun z : E => β z • G z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ball (0 : E) r
  · exact β.contDiffAt.smul (hG.contDiffAt (isOpen_ball.mem_nhds hz))
  · have ho : z ∈ (closedBall (0 : E) β.rOut)ᶜ := fun hc => hz (closedBall_subset_ball hr hc)
    apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds ho] with w hw
    rw [β.zero_of_le_dist (lt_of_not_ge (mt mem_closedBall.mpr hw)).le,zero_smul]

/-- One smooth ambient operation fixes the entire chart-block image and projects a smaller
part of the ambient product exactly onto the indicated sheet. -/
def bodyChartProjection (φ : J → OpenPartialHomeomorph E M) (r : ℝ) (b β : ContDiffBump (0 : E))
    (j : J) (v : V) : V :=
  let z := bodyReadout j v
  v + Real.smoothTransition (4*(v j).2-2) •
    (β z • bodyChartMap φ r b (φ j z) - β z • v)

theorem bodyChartProjection_smooth (h : ∀ j, IsChart g (x j) r (φ j))
    (b β : ContDiffBump (0 : E)) (hb : b.rOut < r) (hβ : β.rOut < r) (j : J) :
    ContDiff ℝ ∞ (bodyChartProjection φ r b β j) := by
  have hF := bodyChartMap_smooth h b hb
  have hG := smooth_cutoff_on_parameter (J := J) β hβ
    ((hF.comp_contMDiffOn (h j).smooth).contDiffOn)
  exact contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_snd.comp (contDiff_apply ℝ _ j))).sub contDiff_const)).smul
      ((hG.comp (bodyReadout_smooth j)).sub ((β.contDiff.comp (bodyReadout_smooth j)).smul
        contDiff_id)))

omit [Fintype J] [T2Space M] in
theorem bodyChartProjection_fix (h : ∀ j, IsChart g (x j) r (φ j))
    (b β : ContDiffBump (0 : E)) (j : J) (y : M) :
    bodyChartProjection φ r b β j (bodyChartMap φ r b y) = bodyChartMap φ r b y := by
  by_cases hsmall : (bodyChartMap φ r b y j).2 ≤ 1 / 2
  · simp [bodyChartProjection,Real.smoothTransition.zero_of_nonpos (by linarith :
      4 * (bodyChartMap φ r b y j).2 - 2 ≤ 0)]
  obtain ⟨z,_,hy,he⟩ := bodyReadout_image h b j y (lt_of_not_ge hsmall)
  simp [bodyChartProjection,he,hy]

omit [Fintype J] [ChartedSpace E M] [IsManifold (𝓡 n) ∞ M] [T2Space M] in
theorem bodyChartProjection_collapse (φ : J → OpenPartialHomeomorph E M) (r : ℝ)
    (b β : ContDiffBump (0 : E)) (j : J) (v : V) (hv : 3 / 4 ≤ (v j).2)
    (hz : bodyReadout j v ∈ closedBall 0 β.rIn) :
    bodyChartProjection φ r b β j v = bodyChartMap φ r b (φ j (bodyReadout j v)) := by
  simp [bodyChartProjection,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*(v j).2-2),
    β.one_of_mem_closedBall hz]

end DifferentialGeometry.FourManifold
