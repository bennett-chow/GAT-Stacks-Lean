import IndexTheory.SpinCIndex.WeightedRadialJet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The one-sixth curvature contraction from an actual radial quadratic source

The local first connection jets and normal-center metric values determine the
second jet of the actual weighted radial integral. The pairing can be the real
part of a complex supertrace of a matrix product; it need not be symmetric.
Connecting this source to the original spinor transport coefficient is a
separate geometric theorem, not an assumption hidden in the definitions here.
-/

noncomputable section
open Filter Set DifferentialGeometry.Integral
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual scalar quadratic connection source, before radial integration. -/
def quadraticConnectionSource (B : F →L[ℝ] F →L[ℝ] ℝ)
    (g : ι → ι → E → ℝ) (a : ι → E → F) (x : E) : ℝ :=
  ∑ p : ι × ι, g p.1 p.2 x * B (a p.1 x) (a p.2 x)

omit [DecidableEq ι] in
/-- Finite sums commute with the actual second Frechet derivative. -/
theorem fderiv_fderiv_fintype_sum {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i, f i y)) x X Y =
      ∑ i, fderiv ℝ (fderiv ℝ (f i)) x X Y := by
  have heq : fderiv ℝ (fun y => ∑ i, f i y) =ᶠ[𝓝 x]
      fun y => ∑ i, fderiv ℝ (f i) y := by
    filter_upwards [Filter.eventually_all.mpr (fun i => (hf i).eventually (by norm_num))] with y hy
    exact fderiv_fun_sum (fun i _ => (hy i).differentiableAt (by norm_num))
  rw [heq.fderiv_eq, fderiv_fun_sum (fun i _ =>
    ((hf i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))]
  simp only [sum_apply]

/-- Normal-center metric coefficients and vanishing connection matrices remove
all metric derivatives from the quadratic source Hessian. -/
theorem quadraticConnectionSource_hessian (B : F →L[ℝ] F →L[ℝ] ℝ)
    (g : ι → ι → E → ℝ) (a : ι → E → F) {x : E}
    (hg : ∀ i j, ContDiffAt ℝ 2 (g i j) x) (ha : ∀ i, ContDiffAt ℝ 2 (a i) x)
    (hg0 : ∀ i j, g i j x = if i = j then 1 else 0) (ha0 : ∀ i, a i x = 0)
    (X Y : E) :
    fderiv ℝ (fderiv ℝ (quadraticConnectionSource B g a)) x X Y =
      ∑ i, (B (fderiv ℝ (a i) x X) (fderiv ℝ (a i) x Y) +
        B (fderiv ℝ (a i) x Y) (fderiv ℝ (a i) x X)) := by
  have hp (p : ι × ι) : ContDiffAt ℝ 2 (fun y => g p.1 p.2 y * B (a p.1 y) (a p.2 y)) x :=
    (hg p.1 p.2).mul (B.isBoundedBilinearMap.contDiff.comp₂_contDiffAt (ha p.1) (ha p.2))
  unfold quadraticConnectionSource
  rw [fderiv_fderiv_fintype_sum hp]
  simp_rw [fderiv_fderiv_weighted_bilinear_of_zero B (ha _) (ha _) (hg _ _) (ha0 _) (ha0 _), hg0]
  simp [Fintype.sum_prod_type]

omit [DecidableEq ι] in
/-- The same quadratic source has zero first jet, not merely zero value. -/
theorem quadraticConnectionSource_fderiv_zero (B : F →L[ℝ] F →L[ℝ] ℝ)
    (g : ι → ι → E → ℝ) (a : ι → E → F) {x : E}
    (hg : ∀ i j, DifferentiableAt ℝ (g i j) x) (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (ha0 : ∀ i, a i x = 0) :
    fderiv ℝ (quadraticConnectionSource B g a) x = 0 := by
  have hp (p : ι × ι) : DifferentiableAt ℝ (fun y => B (a p.1 y) (a p.2 y)) x :=
    (B.hasFDerivAt_of_bilinear (ha p.1).hasFDerivAt (ha p.2).hasFDerivAt).differentiableAt
  unfold quadraticConnectionSource
  rw [fderiv_fun_sum (A := fun p : ι × ι =>
    fun y => g p.1 p.2 y * B (a p.1 y) (a p.2 y)) (fun p _ => (hg p.1 p.2).mul (hp p))]
  apply Finset.sum_eq_zero
  intro p _
  rw [fderiv_fun_mul (hg p.1 p.2) (hp p),
    fderiv_bilinear_of_zero B (ha p.1) (ha p.2) (ha0 p.1) (ha0 p.2)]
  simp [ha0]

/-- The exact one-sixth curvature contraction produced by the first radial
transport integral, once the actual radial first connection jets are supplied. -/
theorem radial_quadraticConnectionSource_laplacian (B : F →L[ℝ] F →L[ℝ] ℝ)
    (g : ι → ι → E → ℝ) (a : ι → E → F) (j : E → ℝ)
    (e : ι → E) (Ω : ι → ι → F) {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U)
    (hg : ∀ i k, ContDiffOn ℝ 2 (g i k) U) (ha : ∀ i, ContDiffOn ℝ 2 (a i) U)
    (hj : ContDiffAt ℝ 2 j 0) (hj0 : j 0 = 1)
    (hg0 : ∀ i k, g i k 0 = if i = k then 1 else 0) (ha0 : ∀ i, a i 0 = 0)
    (hjet : ∀ k i, fderiv ℝ (a i) 0 (e k) = (1 / 2 : ℝ) • Ω k i) :
    (∑ k, fderiv ℝ (fderiv ℝ (fun y => j y *
      radialIntegral 0 (quadraticConnectionSource B g a) y)) 0 (e k) (e k)) =
      (1 / 6 : ℝ) * ∑ k, ∑ i, B (Ω k i) (Ω k i) := by
  have hga i k := (hg i k).contDiffAt (hU.mem_nhds h0)
  have haa i := (ha i).contDiffAt (hU.mem_nhds h0)
  have hq : ContDiffOn ℝ 2 (quadraticConnectionSource B g a) U := by
    unfold quadraticConnectionSource
    apply ContDiffOn.sum
    intro p _
    exact (hg p.1 p.2).mul
      (B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn (ha p.1) (ha p.2))
  have hq0 : quadraticConnectionSource B g a 0 = 0 := by
    simp [quadraticConnectionSource, ha0]
  have hDq0 := quadraticConnectionSource_fderiv_zero B g a
    (fun i k => (hga i k).differentiableAt (by norm_num))
    (fun i => (haa i).differentiableAt (by norm_num)) ha0
  simp_rw [fderiv_fderiv_weighted_radial_of_zero_first_jet 0 hU hstar hq h0 hj hq0 hDq0,
    hj0, one_mul, quadraticConnectionSource_hessian B g a hga haa hg0 ha0, hjet]
  simp only [map_smul, smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  norm_num
  ring

end IndexTheory.SpinCIndex
