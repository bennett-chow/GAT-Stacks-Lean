/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingIntegrated

/-! # Uniform smooth weight cost in the resolution metric -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- A common bound on the cost of finitely many smooth functions on
a compact complex manifold, for every holomorphic probe and every
finite list of directions. Use the fixed physical metric for the cost. -/
def nativeDiscMarkingCostContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    {l : ℕ} (w : Fin l → Y → ℝ), (∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (w i)) →
    ∃ J : ℝ, 0 < J ∧ ∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
      (G : N → Y) (x : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G x →
      ∀ {m : ℕ} (v : Fin m → N),
        let D := fun i => ∑ k, ((fderiv ℝ (w i ∘ G) x (v k)) ^ 2 +
          (fderiv ℝ (w i ∘ G) x (Complex.I • v k)) ^ 2)
        let T := fun i => ∑ k, nativeDiscLevi (w i ∘ G) x (v k)
        let R := ∑ k, pullbackMetricCoefficients h G x (v k) (v k)
        (∑ i, Real.sqrt (D i)) ^ 2 + ∑ i, |T i| ≤ J * R

private def weightCost {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (f : N → ℝ) (x v : N) : ℝ :=
  (fderiv ℝ f x v) ^ 2 + (fderiv ℝ f x (Complex.I • v)) ^ 2 + |nativeDiscLevi f x v|

omit [FiniteDimensional ℂ E] in
private lemma weightCost_bound (f : E → ℝ) (x v : E) :
    weightCost f x v ≤
      (2 * ‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ f) x‖) * ‖v‖ ^ 2 := by
  let D := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  have hd (u : E) : (D u) ^ 2 ≤ ‖D‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (D.le_opNorm _) _
  have hh (u : E) : |H u u| ≤ ‖H‖ * ‖u‖ ^ 2 := by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact H.le_opNorm₂ _ _
  have hn : ‖Complex.I • v‖ = ‖v‖ := by simp [norm_smul]
  have hd' := hd (Complex.I • v)
  have hh' := hh (Complex.I • v)
  rw [hn] at hd' hh'
  change (D v) ^ 2 + (D (Complex.I • v)) ^ 2 +
    |(H v v + H (Complex.I • v) (Complex.I • v)) / 2| ≤ (2 * ‖D‖ ^ 2 + ‖H‖) * ‖v‖ ^ 2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hd v, hd', hh v, hh', abs_add_le (H v v) (H (Complex.I • v) (Complex.I • v))]

omit [FiniteDimensional ℂ E] in
private lemma weightCost_pull {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (f : E → ℝ) (g : N → E) (a : N → ℝ) (x v : N) (hf : ContDiffAt ℝ 2 f (g x))
    (hg : ContDiffAt ℂ 2 g x) (ha : a =ᶠ[𝓝 x] f ∘ g) :
    weightCost a x v = weightCost f (g x) (fderiv ℂ g x v) := by
  have hgr := (hg.restrict_scalars ℝ).differentiableAt (by decide)
  have hg' := hg.differentiableAt (by decide)
  have he : nativeDiscLevi a x v = nativeDiscLevi (f ∘ g) x v := by
    unfold nativeDiscLevi
    rw [(ha.fderiv (𝕜 := ℝ)).fderiv_eq]
  unfold weightCost
  rw [ha.fderiv_eq, fderiv_comp x (hf.differentiableAt (by decide)) hgr,
    hg'.fderiv_restrictScalars ℝ, he, (native_disc_pullback g f x hg hf).2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    map_smul]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma weightCost_compact (h : SmoothRiemannianMetric II M)
    (a : M → ℝ) (ha : ContMDiff II 𝓘(ℝ) ∞ a) (K : Set M) (hk : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
      (G : N → M) (x : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, E) 2 G x → G x ∈ K →
      ∀ v, weightCost (a ∘ G) x v ≤ B * pullbackMetricCoefficients h G x v v := by
  let P := fun U : Set M => ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : Type} [NormedAddCommGroup N]
    [NormedSpace ℂ N] (G : N → M) (x : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, E) 2 G x → G x ∈ U →
    ∀ v, weightCost (a ∘ G) x v ≤ B * pullbackMetricCoefficients h G x v v
  refine hk.induction_on (p := P) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s u hsu ⟨B, hb, hB⟩
    exact ⟨B, hb, fun G x hg hx => hB G x hg (hsu hx)⟩
  · rintro s u ⟨A, ha', hA⟩ ⟨B, hb, hB⟩
    refine ⟨max A B, ha'.trans (le_max_left _ _), ?_⟩
    intro N _ _ G x hg hx v
    have hn : 0 ≤ pullbackMetricCoefficients h G x v v := metric_inner_self_nonneg h _ _
    rcases hx with hx | hx
    · exact (hA G x hg hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    exact (hB G x hg hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  intro y _
  let q := chartAt E y
  have hy : y ∈ q.source := mem_chart_source E y
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) y
  have ht (z) (hz : z ∈ q.target) : ContMDiffAt II II ∞ q.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hz
  let f := a ∘ q.symm
  have hf (z) (hz : z ∈ q.target) : ContDiffAt ℝ 2 f z :=
    contMDiffAt_iff_contDiffAt.mp (((ha _).comp z (ht z hz)).of_le (by simp))
  obtain ⟨V, hv, hi, hu⟩ := exists_compact_subset q.open_target (q.map_source hy)
  obtain ⟨R, hr, hR⟩ := native_disc_local_orders h y V 1 1 hv hu one_pos one_pos
  have hlow := hR h (by intros; simp)
  let C := fun z => 2 * ‖fderiv ℝ f z‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ f) z‖
  have hC : ContinuousOn C V := by
    intro z hz
    have hd := (hf z (hu hz)).fderiv_right (m := 1) (by decide)
    exact ((continuousAt_const.mul (hd.continuousAt.norm.pow 2)).add
      (hd.continuousAt_fderiv one_ne_zero).norm).continuousWithinAt
  obtain ⟨A, hA⟩ := hv.exists_bound_of_continuousOn hC
  have hA' : 0 ≤ A := (norm_nonneg _).trans (hA _ (interior_subset hi))
  refine ⟨q.source ∩ q ⁻¹' V, mem_nhdsWithin_of_mem_nhds
    (inter_mem (q.open_source.mem_nhds hy)
      ((q.continuousAt hy) (mem_interior_iff_mem_nhds.mp hi))),
    A * R, mul_nonneg hA' (zero_le_one.trans hr), ?_⟩
  rintro N _ _ G x hg ⟨hx, hx'⟩ v
  let p := q ∘ G
  have hp : ContDiffAt ℂ 2 p x := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffAt_of_mem_maximalAtlas hc hx).of_le (by simp)).comp x hg)
  have he : q.symm ∘ p =ᶠ[𝓝 x] G := by
    filter_upwards [hg.continuousAt (q.open_source.mem_nhds hx)] with z hz using q.left_inv hz
  let u := fderiv ℂ p x v
  have hmetric : pullbackMetricCoefficients h q.symm (p x) u u =
      pullbackMetricCoefficients h G x v v := by
    have hl := mfderiv_comp x ((ht (p x) (q.map_source hx)).mdifferentiableAt (by simp))
      ((hp.restrict_scalars ℝ).differentiableAt (by decide)).mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hp.differentiableAt (by decide)).fderiv_restrictScalars ℝ] at hl
    have hd : (mfderiv II II q.symm (p x) u : E) = mfderiv 𝓘(ℝ, N) II G x v :=
      DFunLike.congr_fun (hl.symm.trans he.mfderiv_eq) v
    let J := fun z => (h.inner z : E →L[ℝ] E →L[ℝ] ℝ)
    change J (q.symm (p x)) (mfderiv II II q.symm (p x) u) (mfderiv II II q.symm (p x) u) = _
    rw [hd, show q.symm (p x) = G x from he.eq_of_nhds]
    rfl
  have hnorm : ‖u‖ ^ 2 ≤ R * pullbackMetricCoefficients h G x v v :=
    ((hlow (p x) hx' u).1).trans_eq (congrArg (R * ·) hmetric)
  rw [weightCost_pull f p _ x v (hf _ (q.map_source hx)) hp (he.symm.fun_comp a), mul_assoc]
  exact (weightCost_bound f (p x) u).trans (mul_le_mul
    ((le_abs_self _).trans (hA _ hx')) hnorm (sq_nonneg _) hA')

/-- Bound each smooth weight against the fixed metric before summing
over all directions and then over the finite partition. -/
theorem native_disc_marking_cost : nativeDiscMarkingCostContract := by
  intro F _ _ _ Y _ _ _ _ _ h l w hw
  choose B hb hB using fun i => weightCost_compact h (w i) (hw i) univ isCompact_univ
  let A := ∑ i, B i
  let L := ∑ _i : Fin l, (1 : ℝ)
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => hb i
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => zero_le_one
  refine ⟨(L + 1) * A + 1, by positivity, ?_⟩
  intro N _ _ G x hg m v D T R
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg h _ _
  have hd (i) : 0 ≤ D i := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi (i) : D i + |T i| ≤ B i * R := by
    refine (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) (D i)).trans ?_
    unfold R D
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hB i G x hg (mem_univ _) (v k)
  have hsum : (∑ i, D i) + ∑ i, |T i| ≤ A * R := by
    unfold A
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hi i
  have hs : (∑ i, Real.sqrt (D i)) ^ 2 ≤ L * ∑ i, D i := by
    unfold L
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => zero_le_one
    · exact fun i _ => hd i
    intro i _
    rw [Real.sq_sqrt (hd i), one_mul]
  have ht : 0 ≤ ∑ i, |T i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hs, mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right ht) hsum) hl,
    le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hd i)) hsum, hr]

end DifferentialGeometry.PDE.RicciFlow
end
