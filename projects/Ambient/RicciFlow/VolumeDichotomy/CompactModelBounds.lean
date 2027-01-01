/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.JointScalarOperators
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence

/-! # Finite model bounds are consequences of compactness and smoothness -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Joint within-time regularity on the closed test band follows from the
open time buffer; there is no endpoint smoothness assumption. -/
theorem scalar_time_derivWithin_continuousOn
    (v : ℝ → M → ℝ) {S J : Set ℝ} (hS : IsOpen S) (hJS : J ⊆ S)
    (hJ : UniqueDiffOn ℝ J)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × M => derivWithin (fun s => v s z.2) J z.1) (J ×ˢ univ) := by
  have hfull (z : ℝ × M) (hz : z ∈ J ×ˢ (univ : Set M)) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) z :=
    hv.contMDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hJS hz.1,hz.2⟩)
  have hderiv : ContinuousOn (fun z : ℝ × M => deriv (fun s => v s z.2) z.1)
      (J ×ˢ univ) := by
    intro z hz
    exact (DifferentialGeometry.timeDeriv_smoothAt (hfull z hz)
      (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).continuousAt.continuousWithinAt
  apply hderiv.congr
  intro z hz
  have hd := (hfull z hz).comp z.1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hdf : DifferentiableAt ℝ (fun s => v s z.2) z.1 :=
    hd.contDiffAt.differentiableAt (by simp)
  exact hdf.derivWithin (hJ z.1 hz.1)

omit [SigmaCompactSpace M] in
/-- The two model error functions have one finite bound on every compact
space-time cylinder. This bound may depend on the fixed outer row. -/
theorem exists_compact_model_weak_error_bound
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsCompact J)
    (hJd : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ univ))
    (v : ℝ → M → ℝ) {S : Set ℝ} (hS : IsOpen S) (hJS : J ⊆ S)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    {C : Set M} (hC : IsCompact C) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ t ∈ J, ∀ x ∈ C, |derivWithin (fun s => v s x) J t -
        laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ A) ∧
      (∀ t ∈ J, ∀ x ∈ C, abs (|normGradSqFun (g t) (v t) x - 1| - 1) ≤ A) := by
  have hsp := joint_scalar_operators_continuousOn g hJd hg v
    (hv.mono (Set.prod_mono hJS Subset.rfl))
  have htime := scalar_time_derivWithin_continuousOn v hS hJS hJd hv
  have hH := (htime.sub hsp.fst).abs
  have hD : ContinuousOn (fun z : ℝ × M =>
      |normGradSqFun (g z.1) (v z.1) z.2 - 1| - 1) (J ×ˢ univ) :=
    (hsp.snd.sub continuousOn_const).abs.sub continuousOn_const
  obtain ⟨A₁,hA₁⟩ := (hJ.prod hC).exists_bound_of_continuousOn
    (hH.mono (Set.prod_mono Subset.rfl (subset_univ C)))
  obtain ⟨A₂,hA₂⟩ := (hJ.prod hC).exists_bound_of_continuousOn
    (hD.mono (Set.prod_mono Subset.rfl (subset_univ C)))
  refine ⟨max 0 (max A₁ A₂),le_max_left _ _,?_,?_⟩
  · intro t ht x hx
    have hh := hA₁ (t,x) ⟨ht,hx⟩
    simp only [Real.norm_eq_abs,abs_abs] at hh
    exact hh.trans ((le_max_left A₁ A₂).trans (le_max_right _ _))
  · intro t ht x hx
    have hh := hA₂ (t,x) ⟨ht,hx⟩
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans ((le_max_right A₁ A₂).trans (le_max_right _ _))

omit [I.Boundaryless] in
/-- Finite reference comparison and actual volume-Jacobian bounds, derived
from the same smooth model on the compact cylinder. -/
theorem exists_compact_reference_volume_bounds
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) :
    ∃ L V : ℝ, 0 < L ∧ 0 < V ∧
      (∀ t ∈ Icc a b, ∀ x ∈ C, ∀ z : TangentSpace I x,
        R.inner x z z ≤ L * (g t).inner x z z) ∧
      (∀ t ∈ Icc a b, ∀ x ∈ C, riemannianVolumeDensity R (g t) x ≤ V) := by
  have hs := metricFamilySmoothOn_of_contMDiffOn (RealTimeInterval.closed a b hab) g hg
  obtain ⟨L,hL,hcmp⟩ := exists_metric_uniform_equivalent_on_compact_of_metricFamilySmoothOn
    g hs isCompact_Icc Subset.rfl hC R
  have hLp : 0 < L := zero_lt_one.trans_le hL
  refine ⟨L,Real.sqrt (L ^ Module.finrank ℝ E) + 1,hLp,by positivity,?_,?_⟩
  · intro t ht x hx z
    have hh := mul_le_mul_of_nonneg_left ((hcmp t ht).2 x hx z).1 hLp.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hLp.ne',one_mul] using hh
  · intro t ht x hx
    exact (riemannianVolumeDensity_le_of_inner_le R (g t) hLp x
      (fun z => ((hcmp t ht).2 x hx z).2)).trans (by linarith)

end RicciFlow.VolumeDichotomy
