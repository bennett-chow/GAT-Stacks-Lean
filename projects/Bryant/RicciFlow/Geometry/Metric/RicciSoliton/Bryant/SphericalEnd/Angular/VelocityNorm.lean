/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelVelocity
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Hilbert–Schmidt decay of the level metric velocity

Polarize the true time derivative of the metric on a pair of unit vectors.
A diagonal logarithmic derivative bound controls every component in a
current orthonormal basis. Summation gives the intrinsic zeroth-order
estimate used in covariant interpolation.
-/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace BryantBlueprint.NormalEndChart

private theorem velocity_norm_le {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (G : ℝ → SmoothRiemannianMetric I N) (s : ℝ)
    (A : Tensor0SField (I := I) (M := N) (n := ∞) 2) (q : N) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ u v : TangentSpace I q, HasDerivAt (fun t => (G t).inner q u v)
      (A q (vec2 (I := I) u v)) s)
    (hdiag : ∀ u : TangentSpace I q, |A q (vec2 (I := I) u u)| ≤ D * (G s).inner q u u) :
    tensor02CovDerivNormWith 0 A (G s) (G s) q ≤ (Module.finrank ℝ (TangentSpace I q) : ℝ) * D := by
  classical
  obtain ⟨b,hb⟩ := exists_orthonormal_basis (G s) q
  let B (u v : TangentSpace I q) := A q (vec2 (I := I) u v)
  have hpolar (u v : TangentSpace I q) :
      B (u+v) (u+v) - B (u-v) (u-v) = 4 * B u v := by
    have heq : (fun t => (G t).inner q (u+v) (u+v) - (G t).inner q (u-v) (u-v)) =
        (fun t => 4 * (G t).inner q u v) := by
      funext t
      simp only [map_add, map_sub, add_apply, sub_apply, (G t).symm q v u]
      ring
    have h := (hA (u+v) (u+v)).sub (hA (u-v) (u-v))
    change HasDerivAt (fun t => (G t).inner q (u+v) (u+v) - (G t).inner q (u-v) (u-v)) _ s at h
    rw [heq] at h
    exact h.unique ((hA u v).const_mul 4)
  have hentry (i j : Fin (Module.finrank ℝ (TangentSpace I q))) : |B (b i) (b j)| ≤ D := by
    have hpar : (G s).inner q (b i+b j) (b i+b j) + (G s).inner q (b i-b j) (b i-b j) = 4 := by
      simp only [map_add, map_sub, add_apply, sub_apply, hb i i, hb j j, ite_true]
      ring
    have h := (abs_sub (B (b i+b j) (b i+b j)) (B (b i-b j) (b i-b j))).trans
      (add_le_add (hdiag (b i+b j)) (hdiag (b i-b j)))
    rw [hpolar, abs_mul, ← mul_add, hpar] at h
    norm_num at h
    linarith only [h]
  have hinv := metricInverseInBasis_of_orthonormal (G s) b hb
  have hN := normSq0S_le_card_of_component_bound (G s) q 2 b hinv (A q) D hD (fun k => by
    have hk : (fun i => b (k i)) = vec2 (I := I) (b (k 0)) (b (k 1)) := by
      funext i
      fin_cases i <;> rfl
    rw [component0S_apply, hk]
    exact hentry _ _)
  change √(normSq0S (G s) q 2 (A q)) ≤ _
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simpa [mul_pow] using hN

local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
local notation "L∞" => comap (norm : V → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The scaled velocity of the normalized marked level metrics decays at order
one eighth, in the Hilbert–Schmidt norm of each evolving level metric. -/
theorem levelMetricVelocity_zeroth_rate (hs : PositiveSolitonChart g f)
    (hf : C.CompactTailBands) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) :
    ∃ A > 0, ∀ᶠ s in atTop, ∀ q : S,
      s * tensor02CovDerivNormWith 0 (C.levelMetricVelocity s) (C.normalizedLevelMetric s)
        (C.normalizedLevelMetric s) q ≤ A * s ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨K,hK,hlog⟩ := C.normalizedLevelMetric_log_derivative hs hR
    (C.scalar_leading_power_rate hs hf hc hR hlap hric)
    (C.brendleDeviation_half_power_of_cylindrical_curvature hs hf hc hR hlap hric)
  refine ⟨3*K+1, by positivity, ?_⟩
  filter_upwards [hlog, eventually_comap.mp (hR.eventually_lt_const zero_lt_one),
    eventually_gt_atTop C.start] with s hlog hsmall hst
  have hs₀ := C.start_pos.trans hst
  have hsmall' (q : S) : metricScalarAt g (C.levelSphereMap s q) < 1 := by
    exact hsmall _ (by simp [norm_smul, norm_eq_of_mem_sphere q, abs_of_pos hs₀])
  intro q
  let H := C.normalizedLevelMetric s
  let A := C.levelMetricVelocity s
  let D := K * s ^ (-(1 / 8 : ℝ) - 1)
  have hD : 0 ≤ D := mul_nonneg hK (Real.rpow_pos_of_pos hs₀ _).le
  have hd (u v : TangentSpace (𝓡 3) q) := C.hasDerivAt_normalizedLevelMetric hs hst hsmall' q u v
  have hdiag (u : TangentSpace (𝓡 3) q) : |A q (vec2 (I := 𝓡 3) u u)| ≤ D * H.inner q u u := by
    by_cases hu : u = 0
    · subst u
      have heq : (fun t => (C.normalizedLevelMetric t).inner q 0 0) = fun _ => (0 : ℝ) := by
        funext t; simp
      have h := hd 0 0
      rw [heq] at h
      have h' : A q (vec2 (I := 𝓡 3) 0 0) = 0 := h.unique (hasDerivAt_const s 0)
      simp [h']
    · have hpos := H.pos q u hu
      have ht := (hd u u).log hpos.ne'
      have h := (hlog q u hu).2
      rw [ht.deriv] at h
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h
      exact h
  have hn := velocity_norm_le C.normalizedLevelMetric s A q hD hd hdiag
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) q) = 3 := finrank_euclideanSpace_fin
  rw [hdim] at hn
  refine (mul_le_mul_of_nonneg_left hn hs₀.le).trans ?_
  dsimp only [D]
  rw [Real.rpow_sub_one hs₀.ne']
  have heq : s * ((3 : ℕ) * (K * (s ^ (-(1 / 8 : ℝ)) / s))) =
      3*K * s ^ (-(1 / 8 : ℝ)) := by push_cast; field_simp
  rw [heq]
  gcongr
  linarith

end BryantBlueprint.NormalEndChart
