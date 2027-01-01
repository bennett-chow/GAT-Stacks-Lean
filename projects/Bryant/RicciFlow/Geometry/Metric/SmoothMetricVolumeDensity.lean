/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothFiniteProductJetContinuity
import RicciFlow.Geometry.Manifold.PositiveSmoothFunctions
import RicciFlow.Geometry.Manifold.SmoothMapPullback
import RicciFlow.Geometry.Manifold.SmoothTensorCanonicalFrame
import RicciFlow.Geometry.Metric.SmoothMetricTopology
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-!
# Continuity of actual Riemannian volume densities

The existing geometric density producer is continuous in every compact chart
jet. The proof retains actual Gram components and their positive determinants.
-/

noncomputable section
open Set Bundle Filter IsManifold ChartedSpace
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Integral.Measure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private instance instManifoldOne : IsManifold 𝓘(ℝ, E) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

private def gramEntry (p : M) (i j : Fin (Module.finrank ℝ E))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E) : ℝ :=
  chartGramMatrix g p ((chartAt E p).symm y) i j

private theorem gramEntry_eq_component (p : M) (i j : Fin (Module.finrank ℝ E))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    EqOn (gramEntry p i j g)
      (SmoothTensorTopology.component (SmoothTensorTopology.canonicalChartFrame p)
        (SmoothTensorTopology.coordinateIndexEquiv ![i, j]) (metricTensorField g) ∘
          (chartAt E p).symm) (chartAt E p).target := by
  intro y hy
  rw [Function.comp_apply, SmoothTensorTopology.component_canonicalChartFrame p
    ((chartAt E p).map_target hy), metricTensorField_apply]
  rfl

private theorem contDiffOn_gramEntry (p : M) (i j : Fin (Module.finrank ℝ E))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ContDiffOn ℝ ∞ (gramEntry p i j g) (chartAt E p).target :=
  (SmoothTensorTopology.contDiffOn_component (SmoothTensorTopology.canonicalChartFrame p)
    (SmoothTensorTopology.coordinateIndexEquiv ![i, j]) (metricTensorField g)).congr
      (gramEntry_eq_component p i j g)

private theorem continuous_gramEntry_jet (p : M) (i j : Fin (Module.finrank ℝ E))
    (n : ℕ) : Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (chartAt E p).target => iteratedFDerivWithin ℝ n (gramEntry p i j z.1)
        (chartAt E p).target z.2) := by
  have hc := (SmoothTensorTopology.continuous_iff_joint_componentJet
    (metricTensorField (I := 𝓘(ℝ, E)) (M := M))).mp
      SmoothRiemannianMetric.continuous_metricTensorField
      (SmoothTensorTopology.canonicalChartFrame p)
      (SmoothTensorTopology.coordinateIndexEquiv ![i, j]) n
  refine hc.congr fun z => ?_
  exact (iteratedFDerivWithin_congr (gramEntry_eq_component p i j z.1) z.2.property n).symm

private theorem contDiffOn_gramDet (p : M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ContDiffOn ℝ ∞ (fun y => (chartGramMatrix g p ((chartAt E p).symm y)).det)
      (chartAt E p).target := by
  simpa [Function.comp_def] using ((chartGramMatrix_det_contMDiffOn g p).comp
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p)
    (fun _ hy => extChartAt_symm_mem_trivializationAt_baseSet p hy)).contDiffOn

private theorem continuous_gramDet_jet (p : M) (n : ℕ) :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × (chartAt E p).target =>
      iteratedFDerivWithin ℝ n
        (fun y => (chartGramMatrix z.1 p ((chartAt E p).symm y)).det)
          (chartAt E p).target z.2) := by
  classical
  let s := (chartAt E p).target
  have hs : IsOpen s := (chartAt E p).open_target
  have hprod (σ : Equiv.Perm (Fin (Module.finrank ℝ E))) (k : ℕ) :=
    continuous_iteratedFDerivWithin_finsetProd hs Finset.univ
      (fun i _ g => contDiffOn_gramEntry p (σ i) i g)
      (fun i _ j => continuous_gramEntry_jet p (σ i) i j) k
  have hsign (a : ℝ) (k : ℕ) :
      Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × s =>
        iteratedFDerivWithin ℝ k (fun _ : E => a) s z.2) := by
    have hconst : ContDiffOn ℝ ∞ (fun _ : E => a) s := contDiffOn_const
    exact (continuousOn_iff_continuous_domRestrict.mp
      (hconst.continuousOn_iteratedFDerivWithin (by simp) hs.uniqueDiffOn)).comp continuous_snd
  have hterm (σ : Equiv.Perm (Fin (Module.finrank ℝ E))) (k : ℕ) :=
    continuous_iteratedFDerivWithin_mul hs
      (fun _ : SmoothRiemannianMetric 𝓘(ℝ, E) M =>
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E => (σ.sign : ℝ)) s))
      (fun g => contDiffOn_prod (fun i _ => contDiffOn_gramEntry p (σ i) i g))
      (hsign (σ.sign : ℝ)) (hprod σ) k
  have hc := continuous_iteratedFDerivWithin_finsetSum hs Finset.univ
    (fun σ _ g => (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : E => (Equiv.Perm.sign σ : ℝ)) s).mul
        (contDiffOn_prod (fun i _ => contDiffOn_gramEntry p (σ i) i g)))
    (fun σ _ j => hterm σ j) n
  convert hc using 1
  simp only [Matrix.det_apply, Units.smul_def, gramEntry, zsmul_eq_mul]
  rfl

private theorem continuous_chartDensity_jet (p : M) (n : ℕ) :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × (chartAt E p).target =>
      iteratedFDerivWithin ℝ n (fun y => chartDensity z.1 p ((chartAt E p).symm y))
        (chartAt E p).target z.2) := by
  exact continuous_iteratedFDerivWithin_comp_left (chartAt E p).open_target isOpen_Ioi
    (contDiffOn_id.sqrt (fun _ hx => ne_of_gt hx))
    (fun g => contDiffOn_gramDet p g)
    (fun g _ hy => chartGramMatrix_det_pos g p ((chartAt E p).map_target hy))
    (fun j => continuous_gramDet_jet p j) n

variable [T2Space M] [SigmaCompactSpace M]

/-- The actual bundled density of the varying metric relative to a fixed metric is continuous. -/
theorem continuous_riemannianVolumeDensitySmoothMap_right
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous (fun h => riemannianVolumeDensitySmoothMap q h) := by
  let A : Set (SmoothMapTopology.Chart E M) :=
    Set.range (fun p : M => ⟨chartAt E p, chart_mem_maximalAtlas p⟩)
  apply (SmoothMapTopology.continuous_iff_joint_chartJet_of_cover _ A
    (fun x => ⟨⟨chartAt E x, chart_mem_maximalAtlas x⟩, ⟨x, rfl⟩,
      mem_chart_source E x⟩)).mpr
  rintro _ ⟨p, rfl⟩ n
  let s := (chartAt E p).target
  have hs : IsOpen s := (chartAt E p).open_target
  have hden : ContDiffOn ℝ ∞ (fun y => (chartDensity q p ((chartAt E p).symm y))⁻¹) s := by
    apply (show ContDiffOn ℝ ∞ (fun y => chartDensity q p ((chartAt E p).symm y)) s from
      by
        have hd := chartDensityOnE_contDiffOn q p
        unfold chartDensityOnE at hd
        simpa [s] using hd).inv
    intro y hy
    exact ne_of_gt (chartDensity_pos q p ((chartAt E p).map_target hy))
  have hdenjet (j : ℕ) := (continuousOn_iff_continuous_domRestrict.mp
    (hden.continuousOn_iteratedFDerivWithin (m := j) (by simp) hs.uniqueDiffOn)).comp
      (continuous_snd : Continuous (Prod.snd : SmoothRiemannianMetric 𝓘(ℝ, E) M × s → s))
  have hc := continuous_iteratedFDerivWithin_mul hs
    (fun g : SmoothRiemannianMetric 𝓘(ℝ, E) M =>
      by
        have hd := chartDensityOnE_contDiffOn g p
        unfold chartDensityOnE at hd
        simpa [s] using hd)
    (fun _ => hden) (fun j => continuous_chartDensity_jet p j) hdenjet n
  refine hc.congr fun z => ?_
  apply iteratedFDerivWithin_congr _ z.2.property n
  intro y hy
  change chartDensity z.1 p ((chartAt E p).symm y) *
      (chartDensity q p ((chartAt E p).symm y))⁻¹ =
        riemannianVolumeDensity q z.1 ((chartAt E p).symm y)
  rw [riemannianVolumeDensity_apply_of_mem_chart_source q z.1 p
    ((chartAt E p).map_target hy), div_eq_mul_inv]

/-- The existing volume-density map lifted to the existing positive-function subtype. -/
def riemannianVolumeDensityPositive (q h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    PositiveSmoothFunctions E M :=
  ⟨riemannianVolumeDensitySmoothMap q h, riemannianVolumeDensity_pos q h⟩

/-- The positive lift retains the literal existing bundled density. -/
@[simp] theorem riemannianVolumeDensityPositive_val
    (q h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (riemannianVolumeDensityPositive q h).val = riemannianVolumeDensitySmoothMap q h := rfl

/-- The positive lift retains the literal existing pointwise density. -/
theorem riemannianVolumeDensityPositive_apply
    (q h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    (riemannianVolumeDensityPositive q h).val x = riemannianVolumeDensity q h x := rfl

/-- Fixed-reference continuity also holds into the inherited positive subtype. -/
theorem continuous_riemannianVolumeDensityPositive_right
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous (riemannianVolumeDensityPositive q) :=
  (continuous_riemannianVolumeDensitySmoothMap_right q).subtype_mk _

/-- The actual bundled relative density of a metric to itself is one. -/
@[simp] theorem riemannianVolumeDensitySmoothMap_self
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) : riemannianVolumeDensitySmoothMap q q = 1 := by
  ext x
  exact riemannianVolumeDensity_self q x

/-- The actual bundled densities satisfy the reference-change cocycle identity. -/
theorem riemannianVolumeDensitySmoothMap_mul
    (q h k : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    riemannianVolumeDensitySmoothMap q h * riemannianVolumeDensitySmoothMap h k =
      riemannianVolumeDensitySmoothMap q k := by
  ext x
  exact riemannianVolumeDensity_mul q h k x

/-- Swapping the metrics is actual positive reciprocal. -/
@[simp] theorem riemannianVolumeDensityPositive_inv
    (q h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    PositiveSmoothFunctions.inv (riemannianVolumeDensityPositive q h) =
      riemannianVolumeDensityPositive h q := by
  apply Subtype.ext
  ext x
  change (riemannianVolumeDensity q h x)⁻¹ = riemannianVolumeDensity h q x
  have hc := riemannianVolumeDensity_mul_swap q h x
  exact inv_eq_of_mul_eq_one_right hc

private theorem density_reference_factor
    (r q h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    riemannianVolumeDensitySmoothMap r h *
        (PositiveSmoothFunctions.inv (riemannianVolumeDensityPositive r q)).val =
      riemannianVolumeDensitySmoothMap q h := by
  rw [riemannianVolumeDensityPositive_inv, riemannianVolumeDensityPositive_val,
    mul_comm, riemannianVolumeDensitySmoothMap_mul]

/-- Both metrics may vary continuously in the actual smooth volume-density map. -/
theorem continuous_riemannianVolumeDensitySmoothMap :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      SmoothRiemannianMetric 𝓘(ℝ, E) M => riemannianVolumeDensitySmoothMap z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc := ((continuous_riemannianVolumeDensitySmoothMap_right z.1).comp
    continuous_snd).mul
      (continuous_subtype_val.comp (PositiveSmoothFunctions.continuous_inv.comp
        ((continuous_riemannianVolumeDensityPositive_right z.1).comp continuous_fst)))
  exact (hc.congr (fun q => density_reference_factor z.1 q.1 q.2)).continuousAt

/-- Both metrics may vary continuously into the existing positive smooth-function subtype. -/
theorem continuous_riemannianVolumeDensityPositive :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      SmoothRiemannianMetric 𝓘(ℝ, E) M => riemannianVolumeDensityPositive z.1 z.2) :=
  continuous_riemannianVolumeDensitySmoothMap.subtype_mk _

/-- Actual density maps preserve arbitrary continuously parametrized metric families. -/
theorem continuous_riemannianVolumeDensitySmoothMap_of_continuous
    {P : Type*} [TopologicalSpace P]
    {q h : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hq : Continuous q) (hh : Continuous h) :
    Continuous (fun p => riemannianVolumeDensitySmoothMap (I := 𝓘(ℝ, E)) (M := M) (q p) (h p)) :=
  (continuous_riemannianVolumeDensitySmoothMap (E := E) (M := M)).comp
    (f := fun p => (q p, h p)) (hq.prodMk hh)

/-- Positive density maps preserve arbitrary continuously parametrized metric families. -/
theorem continuous_riemannianVolumeDensityPositive_of_continuous
    {P : Type*} [TopologicalSpace P]
    {q h : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hq : Continuous q) (hh : Continuous h) :
    Continuous (fun p => riemannianVolumeDensityPositive (E := E) (M := M) (q p) (h p)) :=
  (continuous_riemannianVolumeDensityPositive (E := E) (M := M)).comp
    (f := fun p => (q p, h p)) (hq.prodMk hh)

/-- Actual bundled density convergence is preserved along arbitrary filters. -/
theorem tendsto_riemannianVolumeDensitySmoothMap {P : Type*} {l : Filter P}
    {q h : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {q₀ h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hq : Tendsto q l (𝓝 q₀)) (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun p => riemannianVolumeDensitySmoothMap (I := 𝓘(ℝ, E)) (M := M) (q p) (h p)) l
      (𝓝 (riemannianVolumeDensitySmoothMap (I := 𝓘(ℝ, E)) (M := M) q₀ h₀)) :=
  ((continuous_riemannianVolumeDensitySmoothMap (E := E) (M := M)).tendsto (q₀, h₀)).comp
    (f := fun p => (q p, h p)) (hq.prodMk_nhds hh)

/-- Positive density convergence is preserved along arbitrary filters. -/
theorem tendsto_riemannianVolumeDensityPositive {P : Type*} {l : Filter P}
    {q h : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {q₀ h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hq : Tendsto q l (𝓝 q₀)) (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun p => riemannianVolumeDensityPositive (E := E) (M := M) (q p) (h p)) l
      (𝓝 (riemannianVolumeDensityPositive (E := E) (M := M) q₀ h₀)) :=
  ((continuous_riemannianVolumeDensityPositive (E := E) (M := M)).tendsto (q₀, h₀)).comp
    (f := fun p => (q p, h p)) (hq.prodMk_nhds hh)

end DifferentialGeometry.Integral.Measure
