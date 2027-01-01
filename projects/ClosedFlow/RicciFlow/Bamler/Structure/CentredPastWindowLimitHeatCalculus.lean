/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowLimitHeatChildren

/-! # The calculus of (H): limits of drift equations, slices and the chart Laplacian

Generic lemmas for `centredPastWindowLimitHeat_of_children`
(`CentredPastWindowLimitHeatProof.lean`), Bamler III Theorem 15.50 (iii):

* `tendsto_iteratedFDeriv_of_mapCInf`: `C^∞` convergence on compacta of `U` gives pointwise
  convergence of every jet at a point of `U` where all the functions are smooth;
* `driftEqn_limit`: a drift parabolic equation `∂_s f = A^{kl}∂_k∂_l f + b^k∂_k f` passes to
  the limit at a point under `C²` convergence and pointwise convergence of the coefficients;
* `iteratedFDeriv_timeSlice_apply`, `iteratedFDeriv_two_timeSlice`, `fderiv_timeSlice`: the
  spatial jets of a time slice are the space-time jets on spatial vectors;
* `jetLaplacian_eq_drift` and `regularChart_sliceLaplacian_eq_drift`: the Laplacian of `g'_s`
  in an atlas chart is `G∞^{kl}∂_k∂_l + regularChartDrift^k ∂_k` (`sliceChartLaplacianFormula`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## Pointwise jets from `C^∞` convergence -/

/-- **Jets converge at a point** under `C^∞` convergence on the compacta of `U`, when the
functions are eventually smooth at the point and the limit is smooth there. -/
theorem tendsto_iteratedFDeriv_of_mapCInf {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} {f : ℕ → V → W}
    {g : V → W} (hconv : MapCInfConvergenceOnCompacts U f g) {x : V} (hx : x ∈ U) (r : ℕ)
    (hf : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) x) (hg : ContDiffAt ℝ ∞ g x) :
    Tendsto (fun i => iteratedFDeriv ℝ r (f i) x) atTop (𝓝 (iteratedFDeriv ℝ r g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := hconv {x} isCompact_singleton (singleton_subset_iff.2 hx) r (ε / 2)
    (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine ⟨max k0 N, fun n hn => ?_⟩
  have hb := hk0 n ((le_max_left _ _).trans hn) r le_rfl x (mem_singleton x)
  have hsub : iteratedFDeriv ℝ r (fun y => f n y - g y) x =
      iteratedFDeriv ℝ r (f n) x - iteratedFDeriv ℝ r g x :=
    iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := r) (x := x)
      ((hN n ((le_max_right _ _).trans hn)).of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top))
  rw [mapDerivNorm, hsub] at hb
  rw [dist_eq_norm]
  linarith

/-- **A drift equation passes to the limit at a point.** -/
theorem driftEqn_limit {d : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {Ac : ℕ → Fin d → Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {bc : ℕ → Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {A : Fin d → Fin d → ℝ}
    {b : Fin d → ℝ} {U : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hconv : MapCInfConvergenceOnCompacts U f g) {x : EuclideanSpace ℝ (Fin d) × ℝ}
    (hx : x ∈ U) (hg : ContDiffAt ℝ ∞ g x)
    (hf : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) x ∧ fderiv ℝ (f i) x (0, 1) =
      ∑ k, ∑ l, Ac i k l x * iteratedFDeriv ℝ 2 (f i) x
        ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
      ∑ k, bc i k x * fderiv ℝ (f i) x (EuclideanSpace.single k (1 : ℝ), 0))
    (hA : ∀ k l, Tendsto (fun i => Ac i k l x) atTop (𝓝 (A k l)))
    (hb : ∀ k, Tendsto (fun i => bc i k x) atTop (𝓝 (b k))) :
    fderiv ℝ g x (0, 1) =
      ∑ k, ∑ l, A k l * iteratedFDeriv ℝ 2 g x
        ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
      ∑ k, b k * fderiv ℝ g x (EuclideanSpace.single k (1 : ℝ), 0) := by
  have hsm : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) x := hf.mono fun i hi => hi.1
  have h2 := tendsto_iteratedFDeriv_of_mapCInf hconv hx 2 hsm hg
  have h1 := tendsto_iteratedFDeriv_of_mapCInf hconv hx 1 hsm hg
  have hd : ∀ v, Tendsto (fun i => fderiv ℝ (f i) x v) atTop (𝓝 (fderiv ℝ g x v)) := by
    intro v
    have h := ((continuous_eval_const (fun _ : Fin 1 => v)).tendsto _).comp h1
    simpa only [Function.comp_def, iteratedFDeriv_one_apply] using h
  have he : ∀ m : Fin 2 → EuclideanSpace ℝ (Fin d) × ℝ,
      Tendsto (fun i => iteratedFDeriv ℝ 2 (f i) x m) atTop (𝓝 (iteratedFDeriv ℝ 2 g x m)) :=
    fun m => ((continuous_eval_const m).tendsto _).comp h2
  refine tendsto_nhds_unique ((hd (0, 1)).congr' (hf.mono fun i hi => hi.2)) ?_
  exact (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      (hA k l).mul (he ![(EuclideanSpace.single k (1 : ℝ), 0),
        (EuclideanSpace.single l (1 : ℝ), 0)])).add
    (tendsto_finsetSum _ fun k _ => (hb k).mul (hd (EuclideanSpace.single k (1 : ℝ), 0)))

/-! ## Time slices -/

section Slice

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The jets of a time slice** are the space-time jets on spatial vectors. -/
theorem iteratedFDeriv_timeSlice_apply {D : V × ℝ → W} {U : Set (V × ℝ)} (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) {s : ℝ} {Ds : V → W} (hDs : Ds = fun z => D (z, s)) {z : V}
    (hz : (z, s) ∈ U) (r : ℕ) (m : Fin r → V) :
    iteratedFDeriv ℝ r Ds z m = iteratedFDeriv ℝ r D (z, s) fun i => (m i, 0) := by
  subst hDs
  set g : V →L[ℝ] V × ℝ := ContinuousLinearMap.inl ℝ V ℝ
  set D' : V × ℝ → W := fun w => D (w + (0, s))
  set U' : Set (V × ℝ) := (fun w => w + ((0 : V), s)) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
  have hgU' : IsOpen (g ⁻¹' U') := hU'.preimage g.continuous
  have hgz : g z + ((0 : V), s) = (z, s) := by simp [g]
  have hzU' : g z ∈ U' := by
    change g z + ((0 : V), s) ∈ U
    rw [hgz]
    exact hz
  have hD' : ContDiffOn ℝ ∞ D' U' :=
    hD.comp (contDiff_id.add contDiff_const).contDiffOn (fun w hw => hw)
  have hfun : (fun z => D (z, s)) = D' ∘ g := by
    funext z
    simp [D', g]
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right g hD' hU'.uniqueDiffOn
    hgU'.uniqueDiffOn hzU' (i := r) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen r hgU' hzU', iteratedFDerivWithin_of_isOpen r hU' hzU']
    at hcomp
  have hD'' : iteratedFDeriv ℝ r D' (g z) = iteratedFDeriv ℝ r D (z, s) := by
    rw [← hgz]
    exact iteratedFDeriv_comp_add_right r _ _
  rw [hfun, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply, hD'']
  rfl

/-- The second derivative of a time slice. -/
theorem iteratedFDeriv_two_timeSlice {D : V × ℝ → W} {U : Set (V × ℝ)} (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) {s : ℝ} {Ds : V → W} (hDs : Ds = fun z => D (z, s)) {z : V}
    (hz : (z, s) ∈ U) (v₁ v₂ : V) :
    iteratedFDeriv ℝ 2 Ds z ![v₁, v₂] = iteratedFDeriv ℝ 2 D (z, s) ![(v₁, 0), (v₂, 0)] := by
  rw [iteratedFDeriv_timeSlice_apply hU hD hDs hz 2]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The first derivative of a time slice. -/
theorem fderiv_timeSlice {D : V × ℝ → W} {U : Set (V × ℝ)} (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) {s : ℝ} {Ds : V → W} (hDs : Ds = fun z => D (z, s)) {z : V}
    (hz : (z, s) ∈ U) (v : V) : fderiv ℝ Ds z v = fderiv ℝ D (z, s) (v, 0) := by
  have h1 := iteratedFDeriv_timeSlice_apply hU hD hDs hz 1 (fun _ => v)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h1
  exact h1

end Slice

/-! ## The chart Laplacian of the limit -/

/-- The coordinate Laplacian splits into the second-order part and the drift. -/
theorem jetLaplacian_eq_drift {d : ℕ} (D : CoordJet d) :
    jetLaplacian D = ∑ a, ∑ b, D.1⁻¹ a b * D.2.2.2 a b +
      ∑ k, (-∑ a, ∑ b, D.1⁻¹ a b * jetChristoffel D k a b) * D.2.2.1 k := by
  have h3 : ∑ a, ∑ b, D.1⁻¹ a b * ∑ k, D.2.2.1 k * jetChristoffel D k a b =
      ∑ k, (∑ a, ∑ b, D.1⁻¹ a b * jetChristoffel D k a b) * D.2.2.1 k := by
    calc ∑ a, ∑ b, D.1⁻¹ a b * ∑ k, D.2.2.1 k * jetChristoffel D k a b
        = ∑ a, ∑ k, ∑ b, D.1⁻¹ a b * (D.2.2.1 k * jetChristoffel D k a b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ b, D.1⁻¹ a b * (D.2.2.1 k * jetChristoffel D k a b) :=
          Finset.sum_comm
      _ = ∑ k, (∑ a, ∑ b, D.1⁻¹ a b * jetChristoffel D k a b) * D.2.2.1 k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
  unfold jetLaplacian jetHess
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h3, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The Laplacian of `g'_s` in an atlas chart** (`sliceChartLaplacianFormula`):
`Δ f (ch⁻¹ z) = G∞^{kl} ∂_k∂_l (f ∘ ch⁻¹)(z) + regularChartDrift^k ∂_k (f ∘ ch⁻¹)(z)`. -/
theorem regularChart_sliceLaplacian_eq_drift {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) {f : c.Carrier → ℝ}
    (hf : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ f) {z : EuclideanSpace ℝ (Fin c.dim)} (s : ℝ)
    (hz : z ∈ ch.target) :
    sliceLaplacian c.metric s f (ch.symm z) =
      ∑ k, ∑ l, (regularChartMetricJet c ch (z, s)).1⁻¹ k l *
        iteratedFDeriv ℝ 2 (fun v => f (ch.symm v)) z ![basisVec k, basisVec l] +
      ∑ k, regularChartDrift c ch (z, s) k * fderiv ℝ (fun v => f (ch.symm v)) z (basisVec k) := by
  have hmat : (coordJet (pullbackMetricCoefficients (c.metric s) ch.symm)
      (fun v => f (ch.symm v)) z).1 = Matrix.of fun k l : Fin c.dim => lrstChartMetricCoord c ch
        ((z, s).2, (z, s).1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)) := by
    ext k l
    simp only [coordJet, Matrix.of_apply, pullbackMetricCoefficients_apply, lrstChartMetricCoord]
  have hdet : (coordJet (pullbackMetricCoefficients (c.metric s) ch.symm)
      (fun v => f (ch.symm v)) z).1.det ≠ 0 := by
    rw [hmat]
    exact ccb_chartGram_det_ne_zero c hch (x := (z, s)) hz
  have hΨ : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ ch.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch)).contMDiffAt
      (ch.open_target.mem_nhds hz)
  have hL := sliceChartLaplacianFormula (E := EuclideanSpace ℝ (Fin c.dim)) c.Carrier
    (c.metric s) c.dim ch.symm f z (finrank_euclideanSpace_fin).symm hΨ hf hdet
  rw [sliceLaplacian, hL, jetLaplacian_eq_drift]
  simp only [regularChartDrift, regularChartMetricJet]
  rfl

end RicciFlow.Bamler.Structure
