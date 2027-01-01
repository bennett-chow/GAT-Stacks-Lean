/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedKernelBounds
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # One global smooth limit of the original pointed backward densities -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

namespace ClosedPointedFlowLimit

/-- The unchanged original pointed pullbacks of nonnegative smooth backward
solutions with uniformly bounded mass have one globally smooth nonnegative limit,
with compact smooth convergence in every genuine smooth coordinate system. -/
theorem exists_original_density_smooth_limit
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (hdim : 0 < Module.finrank ℝ E)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hPDE : ∀ i t, t ∈ Ioo 0 T → ∀ x, HasDerivAt (fun s => u i s x)
      (laplacian (LeviCivita (g i (-t))) (g i (-t)) (u i t) x -
        metricScalarAt (g i (-t)) x * u i t x) t)
    (hu0 : ∀ i t, t ∈ Ioo 0 T → ∀ x, 0 ≤ u i t x)
    (hmass : ∀ i t, t ∈ Ioo 0 T →
      ∫⁻ x, ENNReal.ofReal (u i t x)
        ∂riemannianVolumeMeasure I (X.obj i).M (g i (-t)) ≤ ENNReal.ofReal M₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.space.M → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ) ∧
      (∀ z ∈ Ioo 0 T ×ˢ univ, 0 ≤ v z) ∧
      TendstoLocallyUniformlyOn
        (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n) z.2))
        v atTop (Ioo 0 T ×ˢ univ) ∧
      (∀ K, K ⊆ Ioo 0 T ×ˢ univ → IsCompact K → TendstoUniformlyOn
        (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n) z.2)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
        ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
          (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
          (fun z => v (c.symm z))) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        HasDerivAt (fun s => v (s, x))
          (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
            metricScalarAt (L.flow (-t)) x * v (t, x)) t) := by
  classical
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology L.space.M :=
    ChartedSpace.secondCountable_of_sigmaCompact H L.space.M
  have : Nonempty L.space.M := ⟨L.space.basepoint⟩
  obtain ⟨k, p, a₀, a, a₁, b, r, R, Rext, ht, hr, houter, hcover⟩ :=
    exists_countable_buffered_spacetime_cover (I := I) L.domain L.covers hT
  let S : Set (ℝ × L.space.M) := Ioo 0 T ×ˢ univ
  let f := fun n (z : ℝ × L.space.M) => u (L.subseq n) z.1 (L.maps.map n z.2)
  let chart := fun i => openDomainSpacetimeChart I (L.domain (k i)) (p i)
  let center := fun i => toEuclidean (extChartAt I (p i) (p i))
  let U := fun i => (toEuclidean (E := E)).symm ⁻¹' (extChartAt I (p i)).target
  let A := fun i n t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    (fun s => L.localMetric (k i) n (-s)) (p i) j l (parabolicPoint t y))
  let Alim := fun i t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    (fun s => (L.flow (-s)).restrictOpen (L.domain (k i))) (p i) j l (parabolicPoint t y))
  let drift := fun i n t y => ∑ j, parabolicChartDriftCoefficient
    (fun s => L.localMetric (k i) n (-s)) (p i) j (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  let driftlim := fun i t y => ∑ j, parabolicChartDriftCoefficient
    (fun s => (L.flow (-s)).restrictOpen (L.domain (k i))) (p i) j (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  let c := fun i n t y => parabolicChartPotentialCoefficient (I := I)
    (fun s x => -metricScalarAt (L.localMetric (k i) n (-s)) x) (p i) (parabolicPoint t y)
  let clim := fun i t y => parabolicChartPotentialCoefficient (I := I)
    (fun s x => -metricScalarAt ((L.flow (-s)).restrictOpen (L.domain (k i))) x)
      (p i) (parabolicPoint t y)
  have hU (i : ℕ) : IsOpen (U i) :=
    (isOpen_extChartAt_target (p i)).preimage (toEuclidean (E := E)).symm.continuous
  have hball (i : ℕ) : Metric.closedBall (center i) (R i) ⊆ U i :=
    (Metric.closedBall_subset_closedBall (hr i).2.2.1.le).trans (houter i)
  have hsmall (i : ℕ) : Metric.ball (center i) (R i) ⊆ U i :=
    Metric.ball_subset_closedBall.trans (hball i)
  have hab (i : ℕ) : a i < b i := (ht i).2.2.1.trans (ht i).2.2.2.1
  have hsub (i : ℕ) : Icc (a i) (b i) ⊆ Ioo 0 T := by
    intro t hh
    exact ⟨((ht i).1.trans (ht i).2.1).trans_le hh.1, hh.2.trans_lt (ht i).2.2.2.2⟩
  have hsub₀ (i : ℕ) : Icc (a₀ i) (b i) ⊆ Ioo 0 T := by
    intro t hh
    exact ⟨(ht i).1.trans_le hh.1, hh.2.trans_lt (ht i).2.2.2.2⟩
  let σ := fun i => (b i + T) / 2
  have hσ (i : ℕ) : 0 < σ i := by
    have hh := ht i
    dsimp [σ]
    linarith [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2]
  have hσT (i : ℕ) : σ i < T := by dsimp [σ]; linarith [(ht i).2.2.2.2]
  have hJσ (i : ℕ) : Icc (a i) (b i) ⊆ Ioo 0 (σ i) := by
    intro t hh
    refine ⟨(hsub i hh).1, ?_⟩
    dsimp [σ]
    linarith [hh.2, (ht i).2.2.2.2]
  have hs (i : ℕ) := L.backward_coordinate_coefficients_contDiffOn hg (k i) (p i)
    (hσ i) (hσT i) ((hJσ i).trans Ioo_subset_Icc_self)
  have hj (i q s : ℕ) := L.backward_coordinate_coefficients_mixed_jets hg (k i) (p i)
    (hσ i) (hσT i) (uniqueDiffOn_Icc (hab i)) isCompact_Icc (hJσ i)
    (isCompact_closedBall (center i) (R i)) (hball i) q s
  have hgeom (i : ℕ) := L.exists_eventual_backward_euclidean_bounds (k i) (p i)
    (hσ i) (hσT i) (isCompact_closedBall (center i) (R i)) (hball i)
  have hcover' : ∀ z ∈ S, ∃ i, z ∈ (chart i).source ∧
      chart i z ∈ Icc (a₁ i) (b i) ×ˢ Metric.ball (center i) (r i) ∧
      (chart i).source ∩ chart i ⁻¹'
        (Icc (a₁ i) (b i) ×ˢ Metric.ball (center i) (r i)) ∈ 𝓝[S] z := by
    intro z hz
    obtain ⟨i, hi, hc⟩ := hcover z hz
    exact ⟨i, hi, ⟨Ioo_subset_Icc_self hc.1, hc.2⟩,
      nhdsWithin_le_nhds (closed_cylinder_preimage_mem_nhds (chart i) hi hc)⟩
  have hsource (i : ℕ) : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (fun t x => f n ((chart i).symm (t, x))))
        (Icc (a i) (b i) ×ˢ U i) := by
    filter_upwards [eventually_ge_atTop (L.tail (k i))] with n hn
    exact RicciFlow.Geometry.Operator.contDiffOn_parabolicEuclideanChartRepresentation
      (fun t (x : L.domain (k i)) => u (L.subseq n) t (L.maps.map n x.val))
      (Icc (a i) (b i)) (p i)
      (L.local_pullback_density_contMDiffOn u
        (fun j => (hu j).mono (prod_mono (hsub i) Subset.rfl)) (k i) n hn)
  obtain ⟨φ, v, hφ, hvsmooth, hvlocal, hvcompact, hvpatch, hvcharts, hvpos⟩ :=
    exists_smooth_chart_parabolic_limit f S chart
      (fun i => openDomainSpacetimeChart_contMDiffOn _ (p i)) a a₁ b R r center
      (fun i => (ht i).2.2.1) (fun i => (ht i).2.2.2.1)
      (fun i => (hr i).1) (fun i => (hr i).2.1) U hU hball hcover'
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      A Alim drift driftlim c clim hsource
      (fun i => Filter.Eventually.of_forall fun n j l =>
        ((hs i).1 n).1 j l |>.mono (prod_mono Subset.rfl (hsmall i)))
      (fun i => Filter.Eventually.of_forall fun n =>
        ((hs i).1 n).2.1.mono (prod_mono Subset.rfl (hsmall i)))
      (fun i => Filter.Eventually.of_forall fun n =>
        ((hs i).1 n).2.2.mono (prod_mono Subset.rfl (hsmall i)))
      (by
        intro i
        obtain ⟨ell, δ, hell, hδ, _, hh⟩ := hgeom i
        filter_upwards [hh] with n hn
        exact fun t ht x hx => (hn.2 t (Ioo_subset_Icc_self (hJσ i ht)) x
          (Metric.ball_subset_closedBall hx)).1)
      (by
        intro i
        obtain ⟨ell, δ, hell, hδ, _, hh⟩ := hgeom i
        refine ⟨ell, hell, ?_⟩
        filter_upwards [hh] with n hn
        exact fun t ht x hx => (hn.2 t (Ioo_subset_Icc_self (hJσ i ht)) x
          (Metric.ball_subset_closedBall hx)).2.1)
      (by
        intro i
        exact L.exists_eventual_local_density_bound hg hdim u (ht i).1 (ht i).2.1
          (hab i) (ht i).2.2.2.2 hM₀
          (fun j => (hu j).mono (prod_mono (hsub₀ i) Subset.rfl))
          (fun j t ht x => (hPDE j t (hsub₀ i ht) x).hasDerivWithinAt)
          (fun j t ht => hu0 j t (hsub₀ i ht))
          (fun j t ht => hmass j t (hsub₀ i ht)) (k i) (p i) (center i)
          ((hr i).1.trans ((hr i).2.1.trans (hr i).2.2.1))
          (hr i).2.2.2 (hr i).2.2.1 (houter i))
      (by
        intro i
        filter_upwards [eventually_ge_atTop (L.tail (k i))] with n hn
        intro t ht x hx
        exact L.euclidean_local_pullback_density_equation u (hab i)
          (fun j => (hu j).mono (prod_mono (hsub i) Subset.rfl))
          (fun j t ht x => (hPDE j t (hsub i ht) x).hasDerivWithinAt)
          (k i) n hn (p i) (parabolicPoint t x) ht (hsmall i hx))
      (fun i j l => (hs i).2.1 j l) (fun i j l q s => (hj i q s).1 j l)
      (fun i => (hs i).2.2.1) (fun i q s => (hj i q s).2.1)
      (fun i => (hs i).2.2.2) (fun i q s => (hj i q s).2.2)
  have hvnonneg : ∀ z ∈ S, 0 ≤ v z := hvpos (fun i => Filter.Eventually.of_forall
    fun n z hz => hu0 (L.subseq n) z.1
      ⟨((ht i).1.trans ((ht i).2.1.trans (ht i).2.2.1)).trans_le hz.1.1,
        hz.1.2.trans_lt (ht i).2.2.2.2⟩ _)
  refine ⟨φ, v, hφ, hvsmooth, hvnonneg, hvlocal, hvcompact, ?_, ?_⟩
  · intro c hc
    simpa only [S, (isOpen_Ioo.prod isOpen_univ).interior_eq] using hvcharts c hc
  · intro t ht x
    obtain ⟨i, hi, hc⟩ := hcover (t, x) ⟨ht, mem_univ x⟩
    let y := (chart i (t, x)).2
    let q : L.domain (k i) := (extChartAt I (p i)).symm ((toEuclidean (E := E)).symm y)
    have hyx : q.val = x := congrArg Prod.snd ((chart i).left_inv hi)
    have htc : t ∈ Ioo (a₁ i) (b i) := hc.1
    have hy : y ∈ Metric.ball (center i) (r i) := hc.2
    have hyt : y ∈ (openDomainEuclideanChart I (L.domain (k i)) (p i)).target :=
      ((chart i).map_source hi).2
    rw [openDomainEuclideanChart_target] at hyt
    have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : L.space.M => v (t, z)) :=
      hvsmooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun z => ⟨ht, mem_univ z⟩)
    have hsloc : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun z : L.domain (k i) => v (t, z.val)) :=
      hslice.comp contMDiff_subtype_val
    have htime : ContDiffOn ℝ ∞ (fun s => v (s, q.val)) (Ioo 0 T) :=
      (hvsmooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun s hs => ⟨hs, mem_univ _⟩)).contDiffOn
    have hdt : DifferentiableAt ℝ (fun s => v (s, q.val)) t :=
      (htime.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have heq := (hvpatch i).2.2.2.2 t (Ioo_subset_Icc_self htc) y hy
    have hheat := RicciFlow.Geometry.Operator.hasDerivAt_heat_of_cylinder_equation
      (fun s => (L.flow (-s)).restrictOpen (L.domain (k i)))
      (fun s z => -metricScalarAt ((L.flow (-s)).restrictOpen (L.domain (k i))) z)
      (p i) (fun s (z : L.domain (k i)) => v (s, z.val)) (parabolicPoint t y)
      htc hsloc hdt hyt heq
    change HasDerivAt (fun s => v (s, q.val))
      (laplacian (LeviCivita ((L.flow (-t)).restrictOpen (L.domain (k i))))
        ((L.flow (-t)).restrictOpen (L.domain (k i)))
        (fun z : L.domain (k i) => v (t, z.val)) q +
        -metricScalarAt ((L.flow (-t)).restrictOpen (L.domain (k i))) q * v (t, q.val)) t
      at hheat
    rw [laplacian_restrictOpen _ _ _ hslice, metricScalarAt_restrictOpen, hyx] at hheat
    simpa only [neg_mul, sub_eq_add_neg] using hheat

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
