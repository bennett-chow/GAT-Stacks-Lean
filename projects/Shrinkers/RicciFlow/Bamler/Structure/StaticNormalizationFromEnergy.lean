/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticSubband
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic
import RicciFlow.Geometry.Flow.RicciFlow.ScalarMeanEnergy

/-! # Deriving scale-normalized staticity from the original Ricci energy

The literal arXiv v2 scalar upper bound lacks a radius factor. Its Ricci energy,
however, controls the correctly normalized scalar mean on a smaller time band.
This supplies a quantitative reduction for `Prop_eps_regularity_np2` without
altering `Def_static` or assuming parabolic invariance of its literal predicate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem normalized_scalar_budget {n δ ε r F Q : ℝ}
    (hn : 0 ≤ n) (hε : 0 < ε) (hr : 0 < r)
    (hhalf : δ ≤ ε / 2) (hsmall : 2 * (n + 1) * δ ≤ ε ^ 3)
    (hQ : r ^ 2 * Q ≤ δ)
    (hF : ((ε - δ) * r ^ 2) * F ≤
      ((n + 1) * r ^ 2 / ε) / 2 * Q +
        ((ε - δ) * r ^ 2) * n / (2 * ((n + 1) * r ^ 2 / ε))) :
    r ^ 2 * F ≤ ε := by
  have hn1 : 0 < n + 1 := by positivity
  have hgap : 0 < ε - δ := by linarith
  have hfirst : ((n + 1) * r ^ 2 / ε) / 2 * Q ≤ ε ^ 2 / 4 := by
    calc
      _ = (n + 1) * (r ^ 2 * Q) / (2 * ε) := by ring
      _ ≤ (n + 1) * δ / (2 * ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hn1.le) (by positivity)
      _ ≤ ε ^ 2 / 4 := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mpr (by nlinarith)
  have hsecond : ((ε - δ) * r ^ 2) * n / (2 * ((n + 1) * r ^ 2 / ε)) ≤
      (ε - δ) * ε / 2 := by
    calc
      _ = ((ε - δ) * ε / 2) * (n / (n + 1)) := by
        field_simp
      _ ≤ ((ε - δ) * ε / 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hn1).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  apply (mul_le_mul_iff_right₀ hgap).mp
  nlinarith only [hF, hfirst, hsecond, mul_nonneg (sub_nonneg.mpr hhalf) hε.le]

/-- Original almost staticity at sufficiently small tolerance implies the
scale-normalized condition on a smaller band, at EVERY positive original radius.
The missing scalar normalization is proved from Ricci energy and scalar evolution;
the literal scalar upper bound is not used. Both numerical thresholds are closed. -/
theorem IsAlmostStatic.scaleNormalized_of_small_tolerance
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r : ℝ} {p : M}
    (h : IsAlmostStatic S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hhalf : δ ≤ ε / 2)
    (hsmall : 2 * ((Module.finrank ℝ E : ℝ) + 1) * δ ≤ ε ^ 3) :
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  have hδε : δ ≤ ε := by linarith only [hhalf, hε.1]
  have hm := h.mono hδε hε.2
  let u := splittingEnd T ε r
  let v := splittingEnd T δ r
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x
    ∂conjugateKernelMeasure S.base.metric K T p t
  let Q := ∫ t in u..v, ∫ x,
    normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
  let κ := ((Module.finrank ℝ E : ℝ) + 1) * r ^ 2 / ε
  have hκ : 0 < κ :=
    div_pos (mul_pos (by positivity) (sq_pos_of_pos h.radius_pos)) hε.1
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have huv : u ≤ v := sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have ho := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  have hvT : v < T := (splitting_time_order (T := T)
    h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
  have hu : splittingStart T δ r ≤ u := hstart.trans ho.1.le
  have hband : Icc u v ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc hu le_rfl
  have hcarrier : Icc u v ⊆ J.carrier :=
    (Icc_subset_Icc hu hvT.le).trans h.time_domain
  have hQ : r ^ 2 * Q ≤ δ :=
    (h.ricci_energy_on_subband_le hS hK hg ha hTb hflow huv hband).2
  have hF := mul_integral_conjugate_scalar_le_ricci_energy S hS hflow hg hK
    (ha.trans hu) huv hvT.le hTb hcarrier hκ p
  have hlength : v - u = (ε - δ) * r ^ 2 := by dsimp [u, v, splittingEnd]; ring
  rw [hlength] at hF
  have hupper : r ^ 2 * F u ≤ ε := normalized_scalar_budget
    (Nat.cast_nonneg _) hε.1 h.radius_pos hhalf hsmall hQ hF
  refine ⟨hm.epsilon_pos, hm.epsilon_lt_one, hm.radius_pos, hm.time_domain,
    hm.ricci_energy, ?_, hm.scalar_lower⟩
  intro t ht
  have hmon : F t ≤ F u := integral_conjugate_scalar_mono S hS hflow hg hK
    (ha.trans (hstart.trans ht.1)) ht.2 ho.2.le hTb
    ((Icc_subset_Icc (hstart.trans ht.1) ho.2.le).trans h.time_domain) p
  exact (mul_le_mul_of_nonneg_left hmon (sq_nonneg r)).trans hupper

end RicciFlow.Bamler.Structure
