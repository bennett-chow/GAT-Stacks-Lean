/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
/-! # Curvature-radius extrema for nearby original spacetime sequences

The actual same-time Riemannian distance and time gap tending to zero imply
identical extended liminf and limsup of the two-sided curvature radii. The
infinite-radius case is handled before converting finite radii to real numbers.
This is the comparison step used in III `Cl_rrm_RRstar_conv_b`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

private theorem extended_extrema_eq {ι : Type*} {l : Filter ι}
    (f g e : ι → ℝ≥0∞) (he : Tendsto e l (𝓝 0))
    (hfg : ∀ᶠ i in l, f i ≤ g i + e i) (hgf : ∀ᶠ i in l, g i ≤ f i + e i) :
    liminf f l = liminf g l ∧ limsup f l = limsup g l := by
  constructor
  · apply le_antisymm
    · exact (liminf_le_liminf hfg).trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he g)
    · exact (liminf_le_liminf hgf).trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he f)
  · apply le_antisymm
    · exact (limsup_le_limsup hfg).trans_eq (ENNReal.limsup_add_of_right_tendsto_zero he g)
    · exact (limsup_le_limsup hgf).trans_eq (ENNReal.limsup_add_of_right_tendsto_zero he f)


section Sequence
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, CompactSpace (M k)]
  {D : ℕ → RealTimeInterval}
/-- Two original spacetime sequences approaching each other have the same
curvature-radius liminf and limsup, including infinite values. No connectedness
or positive-dimensional assumption is required. -/
theorem curvatureRadius_liminf_limsup_eq_of_tendsto (S : ∀ k, SolutionOn (I := I) (M := M k) (D k))
    (hS : ∀ k, IsSolutionOn (S k)) (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (x y : ∀ k, M k) (s t : ℕ → ℝ)
    (htime : ∀ᶠ k in atTop, s k ∈ (D k).carrier ∧ t k ∈ (D k).carrier)
    (hgap : Tendsto (fun k => |s k - t k|) atTop (𝓝 0))
    (hdist : Tendsto (fun k => riemannianEDistOf ((S k).base.metric (t k)) (x k) (y k))
      atTop (𝓝 0)) :
    liminf (fun k => curvatureRadius (S k) (x k) (t k)) atTop =
        liminf (fun k => curvatureRadius (S k) (y k) (s k)) atTop ∧
    limsup (fun k => curvatureRadius (S k) (x k) (t k)) atTop =
        limsup (fun k => curvatureRadius (S k) (y k) (s k)) atTop := by
  let C : ℝ := 2 * ((Module.finrank ℝ E : ℝ)^2 + 1)
  let e := fun k => ENNReal.ofReal (Real.sqrt (C * |s k - t k|))
  let d := fun k => riemannianEDistOf ((S k).base.metric (t k)) (x k) (y k)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := C)).mul hgap).sqrt)
    simpa only [mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero] using h
  have hδ : Tendsto (fun k => d k + e k) atTop (𝓝 0) := by
    simpa only [add_zero] using hdist.add he
  apply extended_extrema_eq _ _ (fun k => d k+e k) hδ
  · filter_upwards [htime] with k hk
    have ht' := curvatureRadius_le_add_sqrt_time (S k) (hS k) (hi k) (hreg k) hk.1 hk.2 (y k)
    have hx := curvatureRadius_le_add_riemannianEDistOf (S k) (x k) (y k) (t k)
    change curvatureRadius (S k) (x k) (t k) ≤ curvatureRadius (S k) (y k) (s k)+(d k+e k)
    calc
      _ ≤ curvatureRadius (S k) (y k) (t k)+d k := hx
      _ ≤ (curvatureRadius (S k) (y k) (s k)+e k)+d k := add_le_add ht' le_rfl
      _ = _ := by ac_rfl
  · filter_upwards [htime] with k hk
    have ht' := curvatureRadius_le_add_sqrt_time (S k) (hS k) (hi k) (hreg k) hk.2 hk.1 (y k)
    rw [abs_sub_comm (t k) (s k)] at ht'
    have hx := curvatureRadius_le_add_riemannianEDistOf (S k) (y k) (x k) (t k)
    rw [riemannianEDistOf_comm] at hx
    change curvatureRadius (S k) (y k) (s k) ≤ curvatureRadius (S k) (x k) (t k)+(d k+e k)
    calc
      _ ≤ curvatureRadius (S k) (y k) (t k)+e k := ht'
      _ ≤ (curvatureRadius (S k) (x k) (t k)+d k)+e k := add_le_add hx le_rfl
      _ = _ := by ac_rfl
end Sequence

end DifferentialGeometry.PDE.RicciFlow
