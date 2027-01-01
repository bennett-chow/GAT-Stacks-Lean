/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.DriftComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceHarnack
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceEntropyDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hamilton's optimized surface inequality and the King–Rosenau profiles

The intrinsic derivative of the scalar curvature and its ordinary logarithm
give a logarithmic heat identity for an actual surface Ricci flow. Optimizing
Hamilton's pointwise trace yields the same Harnack quantity. The final
theorems compute this quantity on the explicit compact ancient sphere.
-/

noncomputable section

open Bundle Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff BigOperators Topology

namespace RicciFlow.SurfaceTraceHarnack

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] {D : RealTimeInterval}

/-- The logarithm of the genuine scalar curvature satisfies its logarithmic
heat equation at a regular surface time on which the curvature is positive. -/
theorem surface_log_heat (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2) {t : ℝ} (ht : t ∈ D.regular)
    (hpos : ∀ y : M, 0 < S.scalar t y) (x : M) :
    let g := S.family.metric t
    let f := fun y ↦ Real.log (S.scalar t y)
    let v := gradientFun (I := I) g f x
    HasDerivAt (fun s ↦ Real.log (S.scalar s x))
      (laplacian (I := I) (LeviCivita (I := I) g) g f x + g.inner x v v + S.scalar t x) t := by
  let g := S.family.metric t
  let R := S.scalar t
  let G := gradientFun (I := I) g R x
  have hR := scalarSmoothOfSolution S t
  have hlap := laplacian_log (I := I) (LeviCivita (I := I) g) g
    (fun y ↦ hR.mdifferentiable (by simp) y) hpos
    (show MDiffAt (T% fun y : M ↦ gradientFun (I := I) g R y) x from
      (gradG (I := I) g ⟨R, hR⟩).mdifferentiable x)
  have hgrad := gradientFun_log (I := I) g (hR.mdifferentiable (by simp) x) (hpos x)
  have hbase := surfaceScalar_hasDerivAt S hS hdim ht x
  have htlog := (Real.hasDerivAt_log (hpos x).ne').comp t hbase
  apply htlog.congr_deriv
  change (S.scalar t x)⁻¹ * (ΔG (I := I) g ⟨R, hR⟩ x + (S.scalar t x) ^ 2) = _
  rw [← laplacian_levi_eq (I := I) g hR x, hlap, hgrad]
  simp only [map_smul, smul_apply, smul_eq_mul]
  let r := S.scalar t x
  let l := laplacian (I := I) (LeviCivita (I := I) g) g R x
  let m := g.inner x G G
  change r⁻¹ * (l + r ^ 2) = r⁻¹ * l - (r ^ 2)⁻¹ * m + r⁻¹ * (r⁻¹ * m) + r
  have hr : r ≠ 0 := (hpos x).ne'
  field_simp [hr]
  ring

/-- At the minimizing test vector, the genuine finite trace Harnack theorem
on a complete surface yields nonnegativity of Δ log R + R + 1/σ. -/
theorem optimized_surface_harnack [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 2)
    (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : ℝ, Set.Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ y : M,
        normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ y : M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.base.metric t) y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (clock : HarnackClock) (hclock : Set.Icc clock.origin clock.time ⊆ D.regular)
    (hpos : ∀ y : M, 0 < S.scalar clock.time y) (x : M) :
    let g := S.family.metric clock.time
    0 ≤ laplacian (I := I) (LeviCivita (I := I) g) g
      (fun y ↦ Real.log (S.scalar clock.time y)) x + S.scalar clock.time x + 1 / clock.elapsed := by
  let t := clock.time
  let g := S.family.metric t
  let R := S.scalar t x
  let GR := gradientFun (I := I) g (S.scalar t) x
  let G := gradientFun (I := I) g (fun y ↦ Real.log (S.scalar t y)) x
  let L := laplacian (I := I) (LeviCivita (I := I) g) g (fun y ↦ Real.log (S.scalar t y)) x
  have ht : t ∈ D.regular := hclock (Set.right_mem_Icc.mpr clock.origin_lt_time.le)
  have hG : G = R⁻¹ • GR := by
    simpa only [G, R, GR] using gradientFun_log (I := I) g
      ((scalarSmoothOfSolution S t).mdifferentiable (by simp) x) (hpos x)
  have hr : 0 < R := hpos x
  have hlog := surface_log_heat S hS hdim ht hpos x
  have htime := surfaceScalar_hasDerivAt S hS hdim ht x
  let d := deriv (fun s ↦ S.scalar s x) t
  have hc : HasDerivAt (fun s ↦ Real.log (S.scalar s x)) (R⁻¹ * d) t := by
    dsimp only [d]
    rw [htime.deriv]
    exact (Real.hasDerivAt_log (hpos x).ne').comp t htime
  have hlog' : R⁻¹ * d = L + g.inner x G G + R := hc.unique hlog
  have hric : metricRicci (I := I) (M := M) g x (vec2 (-G) (-G)) =
      (R / 2) * g.inner x (-G) (-G) :=
    metricRicciAt_apply_of_finrank_two g hdim x (-G) (-G)
  have htrace := hamilton_trace_harnack (I := I) S hS hcomplete hcurv hR clock hclock x (-G)
  change 0 ≤ deriv (fun s ↦ S.scalar s x) t + R / clock.elapsed +
    2 * g.inner x GR (-G) + 2 * metricRicci (I := I) (M := M) g x (vec2 (-G) (-G)) at htrace
  rw [hric] at htrace
  rw [hG] at htrace hlog'
  simp only [map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul] at htrace hlog'
  let m := g.inner x GR GR
  have h₀ : 0 ≤ d + R / clock.elapsed - 2 * R⁻¹ * m + R * (R⁻¹ * (R⁻¹ * m)) := by
    convert htrace using 1
    ring
  calc
    0 ≤ R⁻¹ * (d + R / clock.elapsed - 2 * R⁻¹ * m + R * (R⁻¹ * (R⁻¹ * m))) :=
      mul_nonneg (inv_nonneg.mpr hr.le) h₀
    _ = R⁻¹ * d + 1 / clock.elapsed - R⁻¹ * (R⁻¹ * m) := by
      field_simp [hr.ne', clock.elapsed_ne_zero]
      ring
    _ = L + R + 1 / clock.elapsed := by rw [hlog']; dsimp only [m]; ring

end Surface

/-- After Bochner's identity, the shifted two-dimensional Hessian controls the
square of its trace. Adding the reciprocal clock gives Hamilton's reaction. -/
theorem surface_hessian_and_clock {σ : ℝ} (hσ : 0 < σ) (a b c R : ℝ) :
    let H := a + c + R
    let Q := H + 1 / σ
    2 * ((a + R / 2) ^ 2 + 2 * b ^ 2 + (c + R / 2) ^ 2) =
      H ^ 2 + (a - c) ^ 2 + 4 * b ^ 2 ∧
    Q * (Q - 2 / σ) ≤
      2 * ((a + R / 2) ^ 2 + 2 * b ^ 2 + (c + R / 2) ^ 2) - 1 / σ ^ 2 := by
  dsimp only
  constructor
  · ring
  · field_simp [hσ.ne']
    nlinarith [sq_nonneg ((a - c) * σ), sq_nonneg (2 * b * σ)]

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]

/-- On a compact slab, the surface Harnack reaction preserves the initial
sign. The elapsed clock is a+t, so the slab begins a positive time a inside. -/
theorem surface_scalar_minimum_comparison
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (Q : ℝ → M → ℝ) {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hcont : ContinuousOn (fun p : ℝ × M ↦ Q p.1 p.2) (spacetimeSlab (M := M) T))
    (htime : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s ↦ Q s x) (Set.Icc 0 T) t)
    (hspace : ∀ t ∈ Set.Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q t))
    (hheat : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x,
      Q t x * (Q t x - 2 / (a + t)) ≤ parabolicOperatorWithDrift (I := I) G T X Q t x)
    (hinit : ∀ x, 0 ≤ Q 0 x) :
    (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ Q t x) ∧ ∀ x, 0 ≤ Q T x := by
  let V := fun t x ↦ Q t x - 2 / (a + t)
  have hcompact : IsCompact (spacetimeSlab (M := M) T) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := (hcompact.image_of_continuousOn hcont).bddAbove
  have h : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ Q t x := by
    apply heat_pot_comparison_with_drift (I := I) G X V (fun _ _ ↦ 0) Q C
      continuousOn_const hcont (fun _ _ _ _ ↦ differentiableWithinAt_const 0) htime
      (fun _ _ _ _ ↦ mdifferentiableAt_const)
      (fun t ht hpos x ↦ (hspace t ht hpos).mdifferentiable (by simp) x)
      (fun t _ _ x ↦ gradientFun_mdiffAt (I := I) (G.metric t) contMDiff_const x)
      (fun t ht hp x ↦ gradientFun_mdiffAt (I := I) (G.metric t) (hspace t ht hp) x)
    · intro t ht hp x
      rw [parabolic_const (I := I) (G := G) T X 0 t x]
      simp
    · intro t ht hp x
      exact sub_nonneg.mpr (by simpa [V, mul_comm] using hheat t ht hp x)
    · intro t ht x
      have hb : Q t x ≤ C := hC ⟨(t, x), ⟨ht, Set.mem_univ x⟩, rfl⟩
      exact (sub_le_self _ (div_nonneg (by norm_num) (add_nonneg ha.le ht.1))).trans hb
    · exact hinit
  exact ⟨h, h T ⟨hT.le, le_rfl⟩⟩

end Comparison

/-- The latitude-coordinate flux for the logarithm of the King–Rosenau
curvature, with z as spatial variable and T fixed. -/
def latitudeFlux (T z : ℝ) : ℝ :=
  ((Real.cosh T - Real.cosh z) / Real.sinh T) * Real.tanh z

/-- In the unnormalized metric the area density is constant. Its scalar
Laplacian of log R is the derivative of latitudeFlux, including its polar limits. -/
theorem rosenau_harnack_flux {T : ℝ} (hT : 0 < T) (z : ℝ) :
    HasDerivAt (latitudeFlux T)
      (Real.cosh T / (Real.sinh T * Real.cosh z ^ 2) - Real.cosh z / Real.sinh T) z := by
  have hS : Real.sinh T ≠ 0 := (Real.sinh_pos_iff.mpr hT).ne'
  have hC : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have htanh : HasDerivAt Real.tanh (1 / Real.cosh z ^ 2) z := by
    rw [show Real.tanh = (fun v ↦ Real.sinh v / Real.cosh v) from
      funext Real.tanh_eq_sinh_div_cosh]
    convert (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hC using 1
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
  have hg := (((Real.hasDerivAt_cosh z).const_sub (Real.cosh T)).div_const (Real.sinh T)).mul
    htanh
  apply hg.congr_deriv
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hS, hC]
  nlinarith [congrArg (· * Real.cosh z) (Real.cosh_sq_sub_sinh_sq z)]

/-- The optimized profiles have their maxima at opposite latitudes. Their
constant product R²H and all four polar/equatorial values use the same metric. -/
theorem rosenau_harnack_profiles {T z : ℝ} (hT : 0 < T) (hz : |z| ≤ T) :
    let R := fun v ↦ Real.cosh v / Real.sinh T
    let H := fun v ↦ Real.cosh T / (Real.sinh T * Real.cosh v ^ 2)
    R 0 ≤ R z ∧ R z ≤ R T ∧ H T ≤ H z ∧ H z ≤ H 0 ∧
      R z ^ 2 * H z = Real.cosh T / Real.sinh T ^ 3 ∧
      H 0 = Real.cosh T / Real.sinh T ∧ H T = 1 / (Real.sinh T * Real.cosh T) := by
  dsimp only
  have hS := Real.sinh_pos_iff.mpr hT
  have hC := Real.cosh_pos z
  have hCT := Real.cosh_pos T
  have hbounds : Real.cosh z ≤ Real.cosh T := by
    rw [Real.cosh_le_cosh]
    simpa only [abs_of_pos hT] using hz
  have hone := Real.one_le_cosh z
  simp only [Real.cosh_zero, one_pow, mul_one]
  refine ⟨(div_le_div_iff_of_pos_right hS).mpr hone,
    (div_le_div_iff_of_pos_right hS).mpr hbounds, ?_, ?_, ?_, trivial, ?_⟩
  · exact div_le_div_of_nonneg_left hCT.le (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith) hS.le)
  · apply div_le_div_of_nonneg_left hCT.le hS
    calc Real.sinh T = Real.sinh T * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hS.le
  · field_simp [hS.ne', hC.ne']
  · field_simp [hS.ne', hCT.ne']

end RicciFlow.SurfaceTraceHarnack
