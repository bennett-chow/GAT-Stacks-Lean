/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.JointSpacetimeSpatialJets
import RicciFlow.VolumeDichotomy.JointClosedSpatialJets
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity

/-! # Joint chart convergence gives genuine fixed-reference covariant metric jets

This is the sufficient joint-coefficient-to-spatial-covariant direction. The
fixed-reference seminorm agrees with MSM135, `tex/chapters/chapter3.tex`,
subsection "Definition of convergence" and `notes_and_commentary:lbl330`.
The source-domain/common-comparison-map adapter and the reverse recovery of
all mixed time jets are separate statements; neither is assumed here.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem scalar_mapCInf_sub_on
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} (hU : IsOpen U) {f g : ℕ → D → ℝ} {f₀ g₀ : D → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U) (hg₀ : ContDiffOn ℝ ∞ g₀ U)
    (hfc : MapCInfConvergenceOnCompacts U f f₀)
    (hgc : MapCInfConvergenceOnCompacts U g g₀) :
    MapCInfConvergenceOnCompacts U (fun n x => f n x-g n x) (fun x => f₀ x-g₀ x) := by
  intro K hK hKU p ε hε
  obtain ⟨N₁,hN₁⟩ := hfc K hK hKU p (ε/2) (by positivity)
  obtain ⟨N₂,hN₂⟩ := hgc K hK hKU p (ε/2) (by positivity)
  refine ⟨max N₁ N₂,fun n hn r hr x hx => ?_⟩
  have hdf : ContDiffAt ℝ r (fun y => f n y-f₀ y) x :=
    (((hf n).sub hf₀).contDiffAt (hU.mem_nhds (hKU hx))).of_le
      (by exact_mod_cast le_top)
  have hdg : ContDiffAt ℝ r (fun y => g n y-g₀ y) x :=
    (((hg n).sub hg₀).contDiffAt (hU.mem_nhds (hKU hx))).of_le
      (by exact_mod_cast le_top)
  have heq : (fun y => (f n y-g n y)-(f₀ y-g₀ y)) =
      (fun y => f n y-f₀ y)-(fun y => g n y-g₀ y) := by
    funext y
    dsimp only [Pi.sub_apply]
    ring
  have hs : mapDerivNorm r (fun y => f n y-g n y) (fun y => f₀ y-g₀ y) x ≤
      mapDerivNorm r (f n) f₀ x+mapDerivNorm r (g n) g₀ x := by
    unfold mapDerivNorm
    rw [heq,iteratedFDeriv_sub_apply hdf hdg]
    exact norm_sub_le _ _
  calc
    _ ≤ mapDerivNorm r (f n) f₀ x+mapDerivNorm r (g n) g₀ x := hs
    _ ≤ ε/2+ε/2 := add_le_add
      (hN₁ n ((le_max_left N₁ N₂).trans hn) r hr x hx)
      (hN₂ n ((le_max_right N₁ N₂).trans hn) r hr x hx)
    _ = ε := by ring

private theorem joint_scalar_mapCInf_sub
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} (hU : IsOpen U) {f : ℕ → D → ℝ} {g : D → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hg : ContDiffOn ℝ ∞ g U)
    (hconv : MapCInfConvergenceOnCompacts U f g) :
    MapCInfConvergenceOnCompacts U (fun n x => f n x-g x) (fun x => g x-g x) :=
  scalar_mapCInf_sub_on (f := f) (g := fun _ => g) (f₀ := g) (g₀ := g)
    hU hf hg (fun _ => hg) hg hconv (mapCInfConvergence_const g)

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- Honest joint smooth convergence of the raw metric coefficients implies
vanishing intrinsic fixed-reference metric jets along moving space-time points.
Both the time parameter and the spatial point may approach the boundary of a
retained compact set, provided it lies in the open coordinate neighborhood. -/
theorem metricDerivNorm_tendsto_zero_of_joint_chart_convergence
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : M)
    {A : Set P} {W : Set E} (hA : IsOpen A) (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I p).target)
    (hg : ∀ n i j, ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (g n q.1) p i j q.2) (A ×ˢ W))
    (hg₀ : ∀ i j, ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (g₀ q.1) p i j q.2) (A ×ˢ W))
    (hconv : ∀ i j, MapCInfConvergenceOnCompacts (A ×ˢ W)
      (fun n (q : P × E) => chartGramOnE (g n q.1) p i j q.2)
      (fun q : P × E => chartGramOnE (g₀ q.1) p i j q.2))
    (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop)
    (τ : ℕ → P) (hτ : ∀ n, τ n ∈ A) {t : P} (ht : t ∈ A)
    (htend : Tendsto τ atTop (𝓝 t))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℕ) :
    Tendsto (fun n => metricDerivNorm r (g (θ n) (τ n)) (g₀ (τ n)) R
      ((extChartAt I p).symm (z n))) atTop (𝓝 0) := by
  let T (n : ℕ) := metricTensorField (g (θ n) (τ n))-metricTensorField (g₀ (τ n))
  let T₀ := metricTensorField (g₀ t)-metricTensorField (g₀ t)
  have hT (slots : Fin 2 → Fin (Module.finrank ℝ E)) : MapCInfConvergenceOnCompacts W
      (fun n y => T n ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)))
      (fun y => T₀ ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))) := by
    have hc := mapCInf_moving_spatial_slices_of_joint hA hW
      (fun n => (hg n (slots 0) (slots 1)).sub (hg₀ (slots 0) (slots 1)))
      ((hg₀ (slots 0) (slots 1)).sub (hg₀ (slots 0) (slots 1)))
      (joint_scalar_mapCInf_sub (hA.prod hW) (fun n => hg n (slots 0) (slots 1))
        (hg₀ (slots 0) (slots 1)) (hconv (slots 0) (slots 1))) θ hθ τ hτ ht htend
    simpa only [T,T₀,ContMDiffSection.coe_sub,Pi.sub_apply,Tensor0SSpace.sub_apply,
      metricTensorField_apply,chartGramOnE,chartGramMatrix_apply] using hc
  have hn := tensor02_covariant_norm_tendsto_of_smooth_chart_convergence
    (fun _ => R) R T T₀ p hW hWt (fun _ _ => mapCInfConvergence_const _) hT
    hK hKW z hzK hz₀ hz r
  simpa only [T,T₀,tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm,
    metricDerivNorm_self] using hn

omit [FiniteDimensional ℝ P] in
/-- Closed-slab version: no common future-time convergence neighborhood is
required. Only each individual metric coefficient map is smooth at retained
points; the actual joint convergence is confined to the closed slab. -/
theorem metricDerivNorm_tendsto_zero_of_closed_joint_chart_convergence
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : M)
    {J : Set P} {W : Set E} (hJ : IsCompact J) (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I p).target)
    (hg : ∀ n i j q, q ∈ J ×ˢ W → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) q)
    (hg₀ : ∀ i j q, q ∈ J ×ˢ W → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) q)
    (hconv : ∀ i j, MapCInfConvergenceOnCompacts (J ×ˢ W)
      (fun n (q : P × E) => chartGramOnE (g n q.1) p i j q.2)
      (fun q : P × E => chartGramOnE (g₀ q.1) p i j q.2))
    (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop)
    (τ : ℕ → P) (hτ : ∀ n, τ n ∈ J) {t : P} (ht : t ∈ J)
    (htend : Tendsto τ atTop (𝓝 t))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℕ) :
    Tendsto (fun n => metricDerivNorm r (g (θ n) (τ n)) (g₀ (τ n)) R
      ((extChartAt I p).symm (z n))) atTop (𝓝 0) := by
  let T (n : ℕ) := metricTensorField (g (θ n) (τ n))-metricTensorField (g₀ (τ n))
  let T₀ := metricTensorField (g₀ t)-metricTensorField (g₀ t)
  have hc (m : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (chartGramOnE m p i j) W :=
    (chartGramOnE_contDiffOn m p i j).mono hWt
  have hs (i j : Fin (Module.finrank ℝ E)) :=
    moving_spatial_slices_of_closed_joint_mapCInf hJ hW (fun n => hg n i j)
      (hg₀ i j) (hconv i j) θ hθ τ hτ ht htend
  have hl (i j : Fin (Module.finrank ℝ E)) :=
    mapCInfConvergenceOnCompacts_of_tendsto_parameter
      (G := fun t y => chartGramOnE (g₀ t) p i j y) hW
      (fun q hq => (hg₀ i j q hq).contDiffWithinAt) τ hτ ht htend
  have hT (slots : Fin 2 → Fin (Module.finrank ℝ E)) : MapCInfConvergenceOnCompacts W
      (fun n y => T n ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)))
      (fun y => T₀ ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))) := by
    have hh := scalar_mapCInf_sub_on hW
      (fun n => hc (g (θ n) (τ n)) (slots 0) (slots 1)) (hc (g₀ t) (slots 0) (slots 1))
      (fun n => hc (g₀ (τ n)) (slots 0) (slots 1)) (hc (g₀ t) (slots 0) (slots 1))
      (hs (slots 0) (slots 1)) (hl (slots 0) (slots 1))
    simpa only [T,T₀,ContMDiffSection.coe_sub,Pi.sub_apply,Tensor0SSpace.sub_apply,
      metricTensorField_apply,chartGramOnE,chartGramMatrix_apply] using hh
  have hn := tensor02_covariant_norm_tendsto_of_smooth_chart_convergence
    (fun _ => R) R T T₀ p hW hWt (fun _ _ => mapCInfConvergence_const _) hT
    hK hKW z hzK hz₀ hz r
  simpa only [T,T₀,tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm,
    metricDerivNorm_self] using hn

omit [FiniteDimensional ℝ P] in
/-- Compactness upgrades the actual covariant metric-jet convergence to a
uniform bound on the entire closed parameter slab and compact coordinate set. -/
theorem uniform_metricDerivNorm_of_closed_joint_chart_convergence
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : M)
    {J : Set P} {W : Set E} (hJ : IsCompact J) (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I p).target)
    (hg : ∀ n i j q, q ∈ J ×ˢ W → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) q)
    (hg₀ : ∀ i j q, q ∈ J ×ˢ W → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) q)
    (hconv : ∀ i j, MapCInfConvergenceOnCompacts (J ×ˢ W)
      (fun n (q : P × E) => chartGramOnE (g n q.1) p i j q.2)
      (fun q : P × E => chartGramOnE (g₀ q.1) p i j q.2))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      metricDerivNorm r (g n t) (g₀ t) R ((extChartAt I p).symm y) < ε := by
  classical
  intro ε hε
  by_contra hbad
  push Not at hbad
  choose k hk τ hτ y hy hb using hbad
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨q,hq,σ,hσ,hlim⟩ := (hJ.prod hK).isSeqCompact
    (show ∀ n, (τ n,y n) ∈ J ×ˢ K from fun n => ⟨hτ n,hy n⟩)
  have hindex : Tendsto (fun n => k (σ n)) atTop atTop := hkTop.comp hσ.tendsto_atTop
  have hτlim : Tendsto (fun n => τ (σ n)) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hlim
  have hylim : Tendsto (fun n => y (σ n)) atTop (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hlim
  have hn := metricDerivNorm_tendsto_zero_of_closed_joint_chart_convergence
    g g₀ R p hJ hW hWt hg hg₀ hconv (fun n => k (σ n)) hindex
    (fun n => τ (σ n)) (fun n => hτ (σ n)) hq.1 hτlim
    hK hKW (fun n => y (σ n)) (fun n => hy (σ n)) hq.2 hylim r
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hn).2 ε hε).exists
  exact (not_lt_of_ge (hb (σ n))) hn

omit [FiniteDimensional ℝ P] in
/-- Actual fixed-reference covariant metric seminorms converge uniformly on a
closed slab. This is the native seminorm used in the candidate witness, on a
compact set contained in one spatial chart. -/
theorem uniform_metricDerivNormSupOn_of_closed_joint_chart_convergence
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : M)
    {J : Set P} {W : Set E} (hJ : IsCompact J) (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I p).target)
    (hg : ∀ n i j q, q ∈ J ×ˢ W → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) q)
    (hg₀ : ∀ i j q, q ∈ J ×ˢ W → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) q)
    (hconv : ∀ i j, MapCInfConvergenceOnCompacts (J ×ˢ W)
      (fun n (q : P × E) => chartGramOnE (g n q.1) p i j q.2)
      (fun q : P × E => chartGramOnE (g₀ q.1) p i j q.2))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
      metricDerivNormSupOn ((extChartAt I p).symm '' K) r (g n t) (g₀ t) R < ε := by
  classical
  intro ε hε
  have hper (a : Fin (r+1)) := uniform_metricDerivNorm_of_closed_joint_chart_convergence
    g g₀ R p hJ hW hWt hg hg₀ hconv hK hKW a.val (ε/2) (by positivity)
  choose N hN using hper
  refine ⟨Finset.univ.sup N,fun n hn t ht => ?_⟩
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall _ r (g n t) (g₀ t) R
    (ε/2) (by positivity) ?_) (by linarith)
  rintro a ha x ⟨y,hy,rfl⟩
  let a' : Fin (r+1) := ⟨a,by omega⟩
  exact (hN a' n ((Finset.le_sup (Finset.mem_univ a')).trans hn) t ht y hy).le

omit [FiniteDimensional ℝ P] in
/-- A finite ordinary spatial atlas turns joint coefficient convergence into the
full intrinsic covariant seminorm bound on any retained compact set. All charts
use one fixed reference metric and the same comparison sequence. -/
theorem uniform_metricDerivNormSupOn_of_finite_closed_joint_atlas
    {ι : Type*} [Finite ι]
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : ι → M)
    {J : Set P} (hJ : IsCompact J) (W K : ι → Set E)
    (hW : ∀ a, IsOpen (W a)) (hWt : ∀ a, W a ⊆ (extChartAt I (p a)).target)
    (hK : ∀ a, IsCompact (K a)) (hKW : ∀ a, K a ⊆ W a)
    (hg : ∀ a n i j q, q ∈ J ×ˢ W a → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) (p a) i j z.2) q)
    (hg₀ : ∀ a i j q, q ∈ J ×ˢ W a → ContDiffAt ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) (p a) i j z.2) q)
    (hconv : ∀ a i j, MapCInfConvergenceOnCompacts (J ×ˢ W a)
      (fun n (q : P × E) => chartGramOnE (g n q.1) (p a) i j q.2)
      (fun q : P × E => chartGramOnE (g₀ q.1) (p a) i j q.2))
    (C : Set M) (hcover : C ⊆ ⋃ a, (extChartAt I (p a)).symm '' K a) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
      metricDerivNormSupOn C r (g n t) (g₀ t) R < ε := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro ε hε
  have hper (a : ι) := uniform_metricDerivNormSupOn_of_closed_joint_chart_convergence
    g g₀ R (p a) hJ (hW a) (hWt a) (hg a) (hg₀ a) (hconv a) (hK a) (hKW a)
    r (ε/2) (by positivity)
  choose N hN using hper
  refine ⟨Finset.univ.sup N,fun n hn t ht => ?_⟩
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall C r (g n t) (g₀ t) R
    (ε/2) (by positivity) ?_) (by linarith)
  intro q hqr x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hcover hx)
  have hc : IsCompact ((extChartAt I (p a)).symm '' K a) :=
    (hK a).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) (p a)).mono ((hKW a).trans (hWt a)))
  exact (derivNorm_le_sup hc hqr (g n t) (g₀ t) R ha).trans
    (hN a n ((Finset.le_sup (Finset.mem_univ a)).trans hn) t ht).le

omit [FiniteDimensional ℝ P] [NormedSpace ℝ P] in
/-- Uniform ordinary spatial coefficient jets imply convergence of the genuine
fixed-reference covariant metric jets along moving space-time samples. -/
theorem metricDerivNorm_tendsto_zero_of_uniform_spatial_chart_jets
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : M)
    {J : Set P} {W : Set E} (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ L : Set E, IsCompact L → L ⊆ W →
      ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ L,
        ‖iteratedFDeriv ℝ q (chartGramOnE (g n t) p i j) y -
          iteratedFDeriv ℝ q (chartGramOnE (g₀ t) p i j) y‖ ≤ ε)
    (hcont : ∀ i j : Fin (Module.finrank ℝ E), ∀ q : ℕ, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (chartGramOnE (g₀ z.1) p i j) z.2)
      (J ×ˢ W))
    (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop)
    (τ : ℕ → P) (hτ : ∀ n, τ n ∈ J) {t : P} (ht : t ∈ J)
    (htend : Tendsto τ atTop (𝓝 t))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℕ) :
    Tendsto (fun n => metricDerivNorm r (g (θ n) (τ n)) (g₀ (τ n)) R
      ((extChartAt I p).symm (z n))) atTop (𝓝 0) := by
  let T (n : ℕ) := metricTensorField (g (θ n) (τ n))-metricTensorField (g₀ (τ n))
  let T₀ := metricTensorField (g₀ t)-metricTensorField (g₀ t)
  have hc (m : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (chartGramOnE m p i j) W :=
    (chartGramOnE_contDiffOn m p i j).mono hWt
  have hl (i j : Fin (Module.finrank ℝ E)) :=
    mapCInfConvergenceOnCompacts_of_continuous_spatial_jets
      (G := fun t y => chartGramOnE (g₀ t) p i j y) hW
      (fun t _ => hc (g₀ t) i j) (hcont i j) τ hτ ht htend
  have hs (i j : Fin (Module.finrank ℝ E)) :=
    mapCInfConvergenceOnCompacts_of_uniform_spatial_jets hW
      (fun n t y => chartGramOnE (g n t) p i j y)
      (fun t y => chartGramOnE (g₀ t) p i j y)
      (fun n t _ => hc (g n t) i j) (fun t _ => hc (g₀ t) i j)
      (hgram i j) θ hθ τ hτ ht (hl i j)
  have hT (slots : Fin 2 → Fin (Module.finrank ℝ E)) : MapCInfConvergenceOnCompacts W
      (fun n y => T n ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)))
      (fun y => T₀ ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))) := by
    have hh := scalar_mapCInf_sub_on hW
      (fun n => hc (g (θ n) (τ n)) (slots 0) (slots 1)) (hc (g₀ t) (slots 0) (slots 1))
      (fun n => hc (g₀ (τ n)) (slots 0) (slots 1)) (hc (g₀ t) (slots 0) (slots 1))
      (hs (slots 0) (slots 1)) (hl (slots 0) (slots 1))
    simpa only [T,T₀,ContMDiffSection.coe_sub,Pi.sub_apply,Tensor0SSpace.sub_apply,
      metricTensorField_apply,chartGramOnE,chartGramMatrix_apply] using hh
  have hn := tensor02_covariant_norm_tendsto_of_smooth_chart_convergence
    (fun _ => R) R T T₀ p hW hWt (fun _ _ => mapCInfConvergence_const _) hT
    hK hKW z hzK hz₀ hz r
  simpa only [T,T₀,tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm,
    metricDerivNorm_self] using hn

omit [FiniteDimensional ℝ P] [NormedSpace ℝ P] in
/-- Uniform intrinsic metric jets on one compact spatial chart and a closed
parameter slab, from ordinary spatial coefficient convergence. -/
theorem uniform_metricDerivNorm_of_spatial_chart_jets
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : M)
    {J : Set P} {W : Set E} (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ L : Set E, IsCompact L → L ⊆ W →
      ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ L,
        ‖iteratedFDeriv ℝ q (chartGramOnE (g n t) p i j) y -
          iteratedFDeriv ℝ q (chartGramOnE (g₀ t) p i j) y‖ ≤ ε)
    (hcont : ∀ i j : Fin (Module.finrank ℝ E), ∀ q : ℕ, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (chartGramOnE (g₀ z.1) p i j) z.2)
      (J ×ˢ W))
    (hJ : IsCompact J) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      metricDerivNorm r (g n t) (g₀ t) R ((extChartAt I p).symm y) < ε := by
  classical
  intro ε hε
  by_contra hbad
  push Not at hbad
  choose k hk τ hτ y hy hb using hbad
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨q,hq,σ,hσ,hlim⟩ := (hJ.prod hK).isSeqCompact
    (show ∀ n, (τ n,y n) ∈ J ×ˢ K from fun n => ⟨hτ n,hy n⟩)
  have hindex : Tendsto (fun n => k (σ n)) atTop atTop := hkTop.comp hσ.tendsto_atTop
  have hτlim : Tendsto (fun n => τ (σ n)) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hlim
  have hylim : Tendsto (fun n => y (σ n)) atTop (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hlim
  have hn := metricDerivNorm_tendsto_zero_of_uniform_spatial_chart_jets
    g g₀ R p hW hWt hgram hcont (fun n => k (σ n)) hindex
    (fun n => τ (σ n)) (fun n => hτ (σ n)) hq.1 hτlim
    hK hKW (fun n => y (σ n)) (fun n => hy (σ n)) hq.2 hylim r
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hn).2 ε hε).exists
  exact (not_lt_of_ge (hb (σ n))) hn

omit [FiniteDimensional ℝ P] [NormedSpace ℝ P] in
/-- The native covariant metric seminorm on one chart, from ordinary spatial
coefficient jets; no joint regularity of the approximating extensions is needed. -/
theorem uniform_metricDerivNormSupOn_of_spatial_chart_jets
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : M)
    {J : Set P} {W : Set E} (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ L : Set E, IsCompact L → L ⊆ W →
      ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ L,
        ‖iteratedFDeriv ℝ q (chartGramOnE (g n t) p i j) y -
          iteratedFDeriv ℝ q (chartGramOnE (g₀ t) p i j) y‖ ≤ ε)
    (hcont : ∀ i j : Fin (Module.finrank ℝ E), ∀ q : ℕ, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (chartGramOnE (g₀ z.1) p i j) z.2)
      (J ×ˢ W))
    (hJ : IsCompact J) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
      metricDerivNormSupOn ((extChartAt I p).symm '' K) r (g n t) (g₀ t) R < ε := by
  classical
  intro ε hε
  have hper (a : Fin (r+1)) := uniform_metricDerivNorm_of_spatial_chart_jets
    g g₀ R p hW hWt hgram hcont hJ hK hKW a.val (ε/2) (by positivity)
  choose N hN using hper
  refine ⟨Finset.univ.sup N,fun n hn t ht => ?_⟩
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall _ r (g n t) (g₀ t) R
    (ε/2) (by positivity) ?_) (by linarith)
  rintro a ha x ⟨y,hy,rfl⟩
  let a' : Fin (r+1) := ⟨a,by omega⟩
  exact (hN a' n ((Finset.le_sup (Finset.mem_univ a')).trans hn) t ht y hy).le

omit [FiniteDimensional ℝ P] [NormedSpace ℝ P] in
/-- A finite ordinary spatial atlas supplies the complete native covariant
metric seminorm bound. Inputs are coordinate jets, never intrinsic metric-jet
convergence, and the same source sequence is retained throughout. -/
theorem uniform_metricDerivNormSupOn_of_finite_spatial_chart_jets
    {ι : Type*} [Finite ι]
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) (p : ι → M)
    {J : Set P} (hJ : IsCompact J) (W K : ι → Set E)
    (hW : ∀ a, IsOpen (W a)) (hWt : ∀ a, W a ⊆ (extChartAt I (p a)).target)
    (hK : ∀ a, IsCompact (K a)) (hKW : ∀ a, K a ⊆ W a)
    (hgram : ∀ a i j, ∀ L : Set E, IsCompact L → L ⊆ W a →
      ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ L,
        ‖iteratedFDeriv ℝ q (chartGramOnE (g n t) (p a) i j) y -
          iteratedFDeriv ℝ q (chartGramOnE (g₀ t) (p a) i j) y‖ ≤ ε)
    (hcont : ∀ a i j, ∀ q : ℕ, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (chartGramOnE (g₀ z.1) (p a) i j) z.2)
      (J ×ˢ W a))
    (C : Set M) (hcover : C ⊆ ⋃ a, (extChartAt I (p a)).symm '' K a) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
      metricDerivNormSupOn C r (g n t) (g₀ t) R < ε := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro ε hε
  have hper (a : ι) := uniform_metricDerivNormSupOn_of_spatial_chart_jets
    g g₀ R (p a) (hW a) (hWt a) (hgram a) (hcont a) hJ (hK a) (hKW a) r (ε/2)
    (by positivity)
  choose N hN using hper
  refine ⟨Finset.univ.sup N,fun n hn t ht => ?_⟩
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall C r (g n t) (g₀ t) R
    (ε/2) (by positivity) ?_) (by linarith)
  intro q hqr x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hcover hx)
  have hc : IsCompact ((extChartAt I (p a)).symm '' K a) :=
    (hK a).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) (p a)).mono ((hKW a).trans (hWt a)))
  exact (derivNorm_le_sup hc hqr (g n t) (g₀ t) R ha).trans
    (hN a n ((Finset.le_sup (Finset.mem_univ a)).trans hn) t ht).le

end RicciFlow.VolumeDichotomy
