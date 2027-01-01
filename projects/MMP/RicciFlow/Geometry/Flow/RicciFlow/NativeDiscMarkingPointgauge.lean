/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointderiv

/-! # The density gauge in an arbitrary resolution chart -/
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

open scoped BoundedContinuousFunction

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Logarithm of the adapted density in a fixed real frame,
with twice the logarithm as in the physical clock. -/
def nativeDiscPointLog (h : SmoothRiemannianMetric II M) (W : M → ℝ)
    (c : OpenPartialHomeomorph M E) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (C : ℝ) (z : E) : ℝ :=
  let H := pullbackMetricCoefficients h c.symm z
  let G := Matrix.of (fun i j => H (e i) (e j))
  2 * Real.log (C * Real.sqrt G.det * W (c.symm z))

/-- The center identity in the preferred charts determines the
entire Levi form of the very same density in any complex chart.
Only one smooth proper slice is required. -/
def nativeDiscMarkingPointgaugeContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (h g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (W : M → ℝ) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : Form E M 2),
    (∀ x, 0 < W x) →
    (∀ x, v x = 2 * Real.log (riemannianVolumeDensity h g x / W x)) →
    let L := fun x z => logDensityE h x z + Real.log (W ((extChartAt 𝓘(ℝ, E) x).symm z))
    (∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      χ x ![u, w] = 2 * modelDdc (L x) (extChartAt 𝓘(ℝ, E) x x) u w) →
    ∀ c : OpenPartialHomeomorph M E, c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
    ∀ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (C : ℝ), 0 < C →
    ∀ z ∈ c.target,
      let x := c.symm z
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z
      ContDiffAt ℝ 2 (nativeDiscPointLog h W c e C) z ∧
      ∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi (nativeDiscPointLog h W c e C) z w

open DifferentialGeometry.Tensor.Coordinates
open private terminal_frame from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitMetric
open private single_log_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSectionLevi

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma gauge_transition (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (z : E) (hz : z ∈ c.target) (hx : c.symm z ∈ d.source) :
    AnalyticAt ℂ (d ∘ c.symm) z := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine native_disc_chart_analytic _ (c.target ∩ c.symm ⁻¹' d.source)
    (c.symm.isOpen_inter_preimage d.open_source) ?_ z ⟨hz, hx⟩
  intro y hy
  have h₁ := (contMDiffOn_of_mem_maximalAtlas hd).contMDiffAt (d.open_source.mem_nhds hy.2)
  have h₂ := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
    (c.open_target.mem_nhds hy.1)
  exact contMDiffAt_iff_contDiffAt.mp (h₁.comp y h₂)

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma gauge_det (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (z : E) (hz : z ∈ c.target) (hx : c.symm z ∈ d.source) :
    (fderiv ℂ (d ∘ c.symm) z).det ≠ 0 := by
  let Z := d ∘ c.symm
  let Y := c ∘ d.symm
  have hZ : DifferentiableAt ℂ Z z := (gauge_transition c d hc hd z hz hx).differentiableAt
  have hY : DifferentiableAt ℂ Y (Z z) :=
    (gauge_transition d c hd hc _ (d.map_source hx)
      (by rw [d.left_inv hx]; exact c.map_target hz)).differentiableAt
  have he : Y ∘ Z =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.mem_nhds hz,
      c.continuousAt_symm hz (d.open_source.mem_nhds hx)] with y hy hy'
    simp only [Y, Z, Function.comp_apply, d.left_inv hy', c.right_inv hy, id_eq]
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hY hZ, fderiv_id] at hh
  have hl : (fderiv ℂ Y (Z z)).toLinearMap.comp (fderiv ℂ Z z).toLinearMap =
      LinearMap.id := congrArg ContinuousLinearMap.toLinearMap hh
  have h := congrArg LinearMap.det hl
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma gauge_gram (h : SmoothRiemannianMetric II M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (y : E)
    (hy : y ∈ c.target) (hx : c.symm y ∈ (chartAt E x).source) :
    let K := fderiv ℂ (chartAt E x ∘ c.symm) y
    let b := chartModelBasis E
    let G := pullbackMetricCoefficients h c.symm y
    (b.toMatrix e).det ≠ 0 ∧
      (Matrix.of (fun i j => G (e i) (e j))).det =
        (chartGramMatrix h x (c.symm y)).det * ‖K.det‖ ^ 4 * (b.toMatrix e).det ^ 2 := by
  intro K b G
  let d := chartAt E x
  let Z := d ∘ c.symm
  let H := pullbackMetricCoefficients h d.symm (Z y)
  have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hs : DifferentiableAt ℂ Z y := (gauge_transition c d hc hd y hy hx).differentiableAt
  have he : c.symm =ᶠ[𝓝 y] d.symm ∘ Z := by
    filter_upwards [c.continuousAt_symm hy (d.open_source.mem_nhds hx)] with u hu
    exact (d.left_inv hu).symm
  have hm := mfderiv_comp y
    (ComplexManifold.mdifferentiableAt_real_of_complex
      (((contMDiffOn_symm_of_mem_maximalAtlas hd).contMDiffAt
        (d.open_target.mem_nhds (d.map_source hx))).mdifferentiableAt (by simp)))
    (hs.restrictScalars ℝ).mdifferentiableAt
  rw [mfderiv_eq_fderiv, hs.fderiv_restrictScalars ℝ] at hm
  have hu (u v : E) : G u v = H (K u) (K v) := by
    change (h.inner (c.symm y) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv II II c.symm y u) (mfderiv II II c.symm y v) = _
    rw [he.mfderiv_eq, hm, he.eq_of_nhds]
    rfl
  have hb : Matrix.of (fun i j => H (b i) (b j)) = chartGramMatrix h x (c.symm y) := by
    ext i j
    exact (terminal_frame h x _ hx (b i) (b j)).symm
  have hq := native_disc_jacobian_change b e K H
  refine ⟨hq.1, ?_⟩
  simp only [hu, ← hb]
  exact hq.2

private lemma gauge_scalar (a b C q t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < C)
    (hq : q ≠ 0) (ht : t ≠ 0) :
    2 * Real.log (C * Real.sqrt (a * q ^ 4 * t ^ 2) * b) =
      2 * (Real.log (Real.sqrt a) + Real.log b + 1 * Real.log (q ^ 2) +
        Real.log (C * |t|)) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le,
    show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg q), Real.sqrt_sq_eq_abs]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma gauge_log (h : SmoothRiemannianMetric II M) (W : M → ℝ) (hp : ∀ x, 0 < W x)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (x : M) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (C : ℝ) (hC : 0 < C) (y : E) (hy : y ∈ c.target)
    (hx : c.symm y ∈ (chartAt E x).source) :
    let Z := chartAt E x ∘ c.symm
    let L := fun z => logDensityE h x z + Real.log (W ((extChartAt II x).symm z))
    let t := ((chartModelBasis E).toMatrix e).det
    nativeDiscPointLog h W c e C y =
      2 * (L (Z y) + 1 * Real.log (‖(fderiv ℂ Z y).det‖ ^ 2) + Real.log (C * |t|)) := by
  intro Z L t
  have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hn := gauge_det c _ hc hd y hy hx
  obtain ⟨ht, hg⟩ := gauge_gram h c hc x e y hy hx
  have he : (extChartAt II x).symm (Z y) = c.symm y := (chartAt E x).left_inv hx
  have hL : L (Z y) = Real.log (Real.sqrt (chartGramMatrix h x (c.symm y)).det) +
      Real.log (W (c.symm y)) := by
    unfold L logDensityE chartDensityOnE chartDensity
    rw [he]
  unfold nativeDiscPointLog
  dsimp only
  rw [hL, hg]
  exact gauge_scalar _ _ _ _ _ (chartGramMatrix_det_pos h x hx) (hp _) hC
    (norm_ne_zero_iff.mpr hn) ht

omit [T2Space M] [SigmaCompactSpace M] in
private lemma gauge_center (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (z : E) (hz : z ∈ c.target) (w : E) (L : E → ℝ) :
    let x := c.symm z
    let d := mfderiv II II c.symm z
    let Z := chartAt E x ∘ c.symm
    modelDdc L (extChartAt II x x) (d w) (J x (d w)) =
      nativeDiscLevi L (Z z) (fderiv ℂ Z z w) := by
  intro x d Z
  have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hs : DifferentiableAt ℂ Z z :=
    (gauge_transition c _ hc hd z hz (mem_chart_source E x)).differentiableAt
  have h₁ := (contMDiffOn_of_mem_maximalAtlas hd).contMDiffAt
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have h₂ := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
    (c.open_target.mem_nhds hz)
  have hm := mfderiv_comp z
    (ComplexManifold.mdifferentiableAt_real_of_complex (h₁.mdifferentiableAt (by simp)))
    (ComplexManifold.mdifferentiableAt_real_of_complex (h₂.mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at hm
  let a : E := d w
  have hr : fderiv ℝ Z z w = a :=
    (DFunLike.congr_fun hm w).trans (FCapacityNineConsumers.mfderiv_chartAt_self (E := E) x a)
  rw [hs.fderiv_restrictScalars ℝ] at hr
  have he : fderiv ℂ Z z w = a := hr
  have hj : (J x (d w) : E) = Complex.I • a :=
    FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := E) x a
  rw [he, hj]
  change modelDdc L (Z z) a (Complex.I • a) = _
  simp only [modelDdc, nativeDiscLevi, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    map_neg]
  ring

/-- Compare the two Gram matrices at every nearby point. The only
variable correction to the preferred logarithm is the logarithm
of a squared nonvanishing holomorphic Jacobian. -/
theorem native_disc_marking_pointgauge : nativeDiscMarkingPointgaugeContract := by
  intro E _ _ _ M _ _ _ _ _ h g W v χ hp hv L hχ c hc e C hC z hz x d
  let Z := chartAt E x ∘ c.symm
  let k := fun y => (fderiv ℂ Z y).det
  let t := ((chartModelBasis E).toMatrix e).det
  let u := L x ∘ Z
  let r := fun y => Real.log (‖k y‖ ^ 2)
  let b := fun y => u y + 1 * r y + Real.log (C * |t|)
  have h₀ := mem_chart_source E x
  have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hZ : AnalyticAt ℂ Z z := gauge_transition c _ hc hd z hz h₀
  have hk : AnalyticAt ℂ k z := native_disc_analytic_det _ z hZ.fderiv
  obtain ⟨hr, hzero⟩ := single_log_zero k z hk.contDiffAt (gauge_det c _ hc hd z hz h₀)
  have hL : ContDiffOn ℝ ∞ (L x) (extChartAt 𝓘(ℝ, E) x).target := by
    have h₁ := (v.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x)).contDiffOn
    refine ((logDensityE_contDiffOn g x).sub (h₁.div_const 2)).congr ?_
    intro y hy
    have h₂ : v ((extChartAt 𝓘(ℝ, E) x).symm y) = 2 * (logDensityE g x y - L x y) :=
      (native_disc_clock_adapted h W g v hp).mp hv x y hy
    simp only [Function.comp_apply, h₂]
    ring
  have hL' : ContDiffAt ℝ 2 (L x) (Z z) :=
    (hL.contDiffAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).of_le
      (by simp)
  obtain ⟨hu, hu'⟩ := native_disc_pullback Z (L x) z hZ.contDiffAt hL'
  obtain ⟨hb, hb'⟩ := native_disc_affine_levi u r z 1 (Real.log (C * |t|)) hu hr
  obtain ⟨hf, hf'⟩ := native_disc_affine_levi b b z 1 0 hb hb
  have he : nativeDiscPointLog h W c e C =ᶠ[𝓝 z] fun y => b y + 1 * b y + 0 := by
    filter_upwards [c.open_target.mem_nhds hz,
      c.continuousAt_symm hz ((chartAt E x).open_source.mem_nhds h₀)] with y hy hy'
    have H : nativeDiscPointLog h W c e C y = 2 * b y :=
      gauge_log h W hp c hc x e C hC y hy hy'
    rw [H, one_mul, add_zero, two_mul]
  refine ⟨hf.congr_of_eventuallyEq he, fun w => ?_⟩
  have hm : nativeDiscLevi (nativeDiscPointLog h W c e C) z w =
      nativeDiscLevi (fun y => b y + 1 * b y + 0) z w := by
    unfold nativeDiscLevi
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  have H : nativeDiscLevi b z w = nativeDiscLevi (L x) (Z z) (fderiv ℂ Z z w) := by
    have h₁ : nativeDiscLevi r z w = 0 := hzero w
    unfold b
    rw [hb' w, h₁, mul_zero, add_zero]
    exact hu' w
  rw [hm, hf' w, H, hχ, gauge_center c hc z hz w (L x)]
  rw [one_mul, two_mul]

end DifferentialGeometry.PDE.RicciFlow
end
