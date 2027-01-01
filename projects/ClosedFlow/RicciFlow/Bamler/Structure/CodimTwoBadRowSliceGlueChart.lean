/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChart
import RicciFlow.Bamler.Structure.RowSliceRegularCoreProof

/-! # The slice convergence of glued maps at a fixed slice

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31(a) (l.5430).

For glued maps `D` along the sequence itself (`κ = id`) whose `ℛ*` contains the slice manifold
`ℛ_t = SliceManifold R.flow t n`, `LimitRowSpacetimeMapsAlong'.sliceConvergence` is the slice
convergence of the rows at times `Tᵢ + t` onto `(ℛ_t, g^∞_t)` with domains `ι⁻¹(Uᵢ)` and charts
`z ↦ ψᵢ(ι z)` (`ι` the inclusion). Its metric field is `D.slice_metric`, transported through the
slice charts `c = L ∘ c₀ ∘ ι_φ⁻¹` of `ℛ_t` (`L` the dimension cast, a linear isometry), as in
`rowSliceGlueMetricGen_of_regularChart` but at the single time `t`; its floors are those of
`D` on compact images.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Three-variable chart transport -/

section Tools

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The linear isometry `(z, v, w) ↦ (L z, L v, L w)`. -/
def coordIso3 (L : V ≃ₗᵢ[ℝ] W) : V × V × V ≃ₗᵢ[ℝ] W × W × W where
  toLinearEquiv := L.toLinearEquiv.prodCongr (L.toLinearEquiv.prodCongr L.toLinearEquiv)
  norm_map' q := by
    simp [Prod.norm_def, LinearEquiv.prodCongr_apply]

@[simp] theorem coordIso3_apply (L : V ≃ₗᵢ[ℝ] W) (q : V × V × V) :
    coordIso3 L q = (L q.1, L q.2.1, L q.2.2) :=
  rfl

end Tools

section SliceCharts

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {N : Type*}
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]

/-- **The pulled back row metric in a slice chart** is that of the regular chart, precomposed
with the dimension cast. -/
theorem rowSliceMetricCoord_sliceManifoldChart (φ : F.RegularChart)
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E') N) (f : SliceManifold F t n → N)
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : q.1 ∈ (φ.sliceManifoldChart ht hn a).target) :
    rowSliceMetricCoord g f (φ.sliceManifoldChart ht hn a) q =
      rowSliceMetricCoord g (f ∘ φ.toSliceManifold ht hn)
        (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a)
        (coordIso3 (SliceManifold.euclideanCast hn).symm q) := by
  set c := φ.sliceManifoldChart ht hn a
  set c₀ := chartAt (EuclideanSpace ℝ (Fin φ.dim)) a
  set L := (SliceManifold.euclideanCast hn).symm
  have hev : f ∘ c.symm =ᶠ[𝓝 q.1] ((f ∘ φ.toSliceManifold ht hn) ∘ c₀.symm) ∘ L := by
    filter_upwards [c.open_target.mem_nhds hq] with w hw
    simp only [Function.comp_apply]
    rw [(sliceManifoldChart_symm_eqGen φ ht hn a hw).2]
  have hd : ∀ v : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) 𝓘(ℝ, E') (f ∘ c.symm) q.1 v =
      mfderiv (𝓡 φ.dim) 𝓘(ℝ, E') ((f ∘ φ.toSliceManifold ht hn) ∘ c₀.symm) (L q.1) (L v) := by
    intro v
    rw [hev.mfderiv_eq]
    exact mfderiv_comp_linearIsometryEquivGen_apply L
      (f := (f ∘ φ.toSliceManifold ht hn) ∘ c₀.symm) q.1 v
  have hpt : f (c.symm q.1) = (f ∘ φ.toSliceManifold ht hn) (c₀.symm (L q.1)) := by
    simp only [Function.comp_apply]
    rw [(sliceManifoldChart_symm_eqGen φ ht hn a hq).2]
  simp only [rowSliceMetricCoord, coordIso3_apply]
  exact (inner_congr_pointGen g hpt _ _).trans (congrArg₂
    (fun u v : E' => g.inner ((f ∘ φ.toSliceManifold ht hn) (c₀.symm (L q.1))) u v)
    (hd q.2.1) (hd q.2.2))

/-- **The slice metric in a slice chart** is the chart metric of the regular chart, precomposed
with the dimension cast. -/
theorem sliceMetricCoord_sliceManifoldChart (φ : F.RegularChart)
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : q.1 ∈ (φ.sliceManifoldChart ht hn a).target) :
    sliceMetricCoord (SliceManifold.metric F t n) (φ.sliceManifoldChart ht hn a) q =
      sliceMetricCoord (φ.metric t) (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a)
        (coordIso3 (SliceManifold.euclideanCast hn).symm q) := by
  set c := φ.sliceManifoldChart ht hn a
  set c₀ := chartAt (EuclideanSpace ℝ (Fin φ.dim)) a
  set L := (SliceManifold.euclideanCast hn).symm
  obtain ⟨hLz, hsymm⟩ := sliceManifoldChart_symm_eqGen φ ht hn a hq
  have hev : c.symm =ᶠ[𝓝 q.1] φ.toSliceManifold ht hn ∘ (c₀.symm ∘ L) := by
    filter_upwards [c.open_target.mem_nhds hq] with w hw
    exact (sliceManifoldChart_symm_eqGen φ ht hn a hw).2
  have hc₀ : MDifferentiableAt (𝓡 φ.dim) (𝓡 φ.dim) c₀.symm (L q.1) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ a) hLz
  have hL : MDifferentiableAt (𝓡 n) (𝓡 φ.dim) L q.1 :=
    mdifferentiableAt_linearIsometryEquivGen L q.1
  have hι : MDifferentiableAt (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.1)) :=
    (φ.contMDiff_toSliceManifold ht hn).mdifferentiableAt (by decide)
  have hd : ∀ v : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 n) c.symm q.1 v =
      mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.1))
        (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) c₀.symm (L q.1) (L v)) := by
    intro v
    have h2 : mfderiv (𝓡 n) (𝓡 n) (φ.toSliceManifold ht hn ∘ (c₀.symm ∘ L)) q.1 v =
        mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.1))
          (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) c₀.symm (L q.1) (L v)) := by
      rw [mfderiv_comp (x := q.1) hι (hc₀.comp q.1 hL)]
      exact congrArg (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.1)))
        (mfderiv_comp_linearIsometryEquivGen_apply L c₀.symm q.1 v)
    rw [hev.mfderiv_eq]
    exact h2
  simp only [sliceMetricCoord, coordIso3_apply]
  exact (inner_congr_pointGen _ hsymm _ _).trans ((congrArg₂
    (fun u v : EuclideanSpace ℝ (Fin n) => (SliceManifold.metric F t n).inner
      (φ.toSliceManifold ht hn (c₀.symm (L q.1))) u v) (hd q.2.1) (hd q.2.2)).trans
    (RegularChart.inner_sliceMetric_toSliceManifold φ ht hn _ _ _))

end SliceCharts

/-! ## The slice convergence of glued maps -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRowSpacetimeMapsAlong'

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {w : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}

/-- **The slice convergence of glued maps along the sequence at the slice `t`**: domains
`ι⁻¹(Uᵢ)`, charts `z ↦ ψᵢ(ι z)`. -/
def sliceConvergence (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id) (t : ℝ)
    (n : ℕ)
    (hstar : ∀ z : SliceManifold R.flow t n, sliceManifoldInclusion R.flow t n z ∈
      limitRowStar Z φ R C M w hI hIn hcompat) :
    SliceConvergence Z φ t (SliceManifold.metric R.flow t n) :=
  have hcont := (isEmbedding_sliceManifoldInclusion R.flow t n).continuous
  have htw : ∀ z : SliceManifold R.flow t n,
      ((sliceManifoldInclusion R.flow t n z).time : ℝ) = t :=
    fun z => SliceManifold.time_val z
  have himg : ∀ K : Set (SliceManifold R.flow t n),
      sliceManifoldInclusion R.flow t n '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro K _ ⟨z, -, rfl⟩
    exact hstar z
  { domain := fun i => sliceManifoldInclusion R.flow t n ⁻¹' D.domain i
    domain_open := fun i => (D.domain_open i).preimage hcont
    exhausts := fun K hK => (D.exhausts _ (hK.image hcont) (himg K)).mono
      fun i hi z hz => hi ⟨z, hz, rfl⟩
    chart := fun i z => D.map i (sliceManifoldInclusion R.flow t n z)
    chart_smooth := fun i z hz => by
      have hta := z.mem_openTimes_regularChartAt
      have hdz := z.dim_regularChartAt
      have hU : IsOpen (z.regularChartAt.toSliceManifold hta hdz ⁻¹'
          (sliceManifoldInclusion R.flow t n ⁻¹' D.domain i)) :=
        ((D.domain_open i).preimage hcont).preimage
          (z.regularChartAt.continuous_toSliceManifold hta hdz)
      have hpz : z.pointAt ∈ z.regularChartAt.toSliceManifold hta hdz ⁻¹'
          (sliceManifoldInclusion R.flow t n ⁻¹' D.domain i) := by
        rw [mem_preimage, SliceManifold.toSliceManifold_pointAt]
        exact hz
      have h2 : ContMDiffAt (𝓡 z.regularChartAt.dim) 𝓘(ℝ, E) ∞
          ((fun z => D.map i (sliceManifoldInclusion R.flow t n z)) ∘
            z.regularChartAt.toSliceManifold hta hdz) z.pointAt :=
        ((D.slice_smooth z.regularChartAt i t hta.1).mono fun _ hy => hy).contMDiffAt
          (hU.mem_nhds hpz)
      have h3 := SliceManifold.contMDiffAt_of_comp_toSliceManifold _ hta hdz h2
      rw [SliceManifold.toSliceManifold_pointAt] at h3
      exact h3.contMDiffWithinAt
    chart_injOn := fun i z hz z' hz' h =>
      (isEmbedding_sliceManifoldInclusion R.flow t n).injective
        (D.injOn i _ hz _ hz' ((htw z).trans (htw z').symm) h)
    metric_converges := by
      rintro c ⟨φc, ht, hn, a0, rfl⟩ K hKc hK p
      set c₀ := chartAt (EuclideanSpace ℝ (Fin φc.dim)) a0
      set L := (SliceManifold.euclideanCast hn).symm
      have hK' : L '' K ⊆ c₀.target := by
        rintro _ ⟨z, hz, rfl⟩
        exact (sliceManifoldChart_symm_eqGen φc ht hn a0 (hKc hz)).1
      have hconv := D.slice_metric φc t ht.1 c₀ (chart_mem_atlas _ a0) (L '' K) hK'
        (hK.image L.continuous) (fun y _ => hstar (φc.toSliceManifold ht hn (c₀.symm y))) p
      have hsub : coordIso3 L '' (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) ⊆
          (L '' K) ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) := by
        rintro _ ⟨q, ⟨hz, hv, hw⟩, rfl⟩
        refine ⟨mem_image_of_mem L hz, ?_, ?_⟩
        · change L q.2.1 ∈ Metric.closedBall 0 1
          rw [mem_closedBall_zero_iff, L.norm_map]
          exact mem_closedBall_zero_iff.1 hv
        · change L q.2.2 ∈ Metric.closedBall 0 1
          rw [mem_closedBall_zero_iff, L.norm_map]
          exact mem_closedBall_zero_iff.1 hw
      have h1 := MapCPConvergenceOn.comp_linearIsometryEquivGen (coordIso3 L)
        (K := K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) (hconv.mono_set hsub)
      refine h1.congr_eventually
        (U := (φc.sliceManifoldChart ht hn a0).target ×ˢ univ)
        ((φc.sliceManifoldChart ht hn a0).open_target.prod isOpen_univ) ?_
        (Eventually.of_forall fun i q hq => ?_) fun q hq => ?_
      · rintro q ⟨hq, -⟩
        exact ⟨hKc hq, mem_univ _⟩
      · exact rowSliceMetricCoord_sliceManifoldChart φc ht hn a0 _ _ hq.1
      · exact sliceMetricCoord_sliceManifoldChart φc ht hn a0 hq.1
    radius_lower := fun K hK => by
      obtain ⟨r, hr, h⟩ := D.radius_lower _ (hK.image hcont) (himg K)
      refine ⟨r, hr, h.mono fun i hi z hz => ?_⟩
      have := hi _ ⟨z, hz, rfl⟩
      rwa [htw] at this
    density_lower := fun K hK => by
      obtain ⟨η, hη, c, hc, h⟩ := D.density_lower _ (hK.image hcont) (himg K)
      refine ⟨η, hη, c, hc, h.mono fun i hi σ hσ z hz => ?_⟩
      have := hi σ hσ _ ⟨z, hz, rfl⟩
      rwa [htw] at this }

@[simp] theorem sliceConvergence_chart
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id) (t : ℝ) (n : ℕ)
    (hstar : ∀ z : SliceManifold R.flow t n, sliceManifoldInclusion R.flow t n z ∈
      limitRowStar Z φ R C M w hI hIn hcompat) (i : ℕ) (z : SliceManifold R.flow t n) :
    (D.sliceConvergence t n hstar).chart i z = D.map i (sliceManifoldInclusion R.flow t n z) :=
  rfl

@[simp] theorem sliceConvergence_domain
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id) (t : ℝ) (n : ℕ)
    (hstar : ∀ z : SliceManifold R.flow t n, sliceManifoldInclusion R.flow t n z ∈
      limitRowStar Z φ R C M w hI hIn hcompat) (i : ℕ) :
    (D.sliceConvergence t n hstar).domain i =
      sliceManifoldInclusion R.flow t n ⁻¹' D.domain i :=
  rfl

end LimitRowSpacetimeMapsAlong'

end RicciFlow.Bamler.Structure
