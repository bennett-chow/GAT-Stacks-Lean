/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJetChain

/-! # A uniform terminal estimate from first time derivatives -/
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

open FCapacityCanonicalApproximation

/-- Derive the limit along the full left filter and a linear
error on each compact set from first time derivative bounds. -/
def nativeDiscTimeLimitContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (w : ℝ → X → F) (s T : ℝ) (Ω : Set X),
    s < T → IsOpen Ω → ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo s T ×ˢ Ω) →
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖deriv (fun r => w r z) t‖ ≤ B) →
    ∃ v : X → F, ContinuousOn v Ω ∧ TendstoLocallyUniformlyOn w v (𝓝[<] T) Ω ∧
      ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖v z - w t z‖ ≤ B * (T - t)

/-- Completeness supplies the full limit at each point. Pass
the same time comparison to the limit on each compact set. -/
theorem native_disc_time_limit : nativeDiscTimeLimitContract := by
  intro X F _ _ _ _ _ _ w s T Ω hst ho hs hb
  have hd (σ : ℝ) (hσ : σ ∈ Ioo s T) (z : X) (hz : z ∈ Ω) (t : ℝ) (ht : t ∈ Ico σ T) :
      DifferentiableAt ℝ (fun r => w r z) t := by
    have ht' : t ∈ Ioo s T := ⟨hσ.1.trans_le ht.1, ht.2⟩
    have h : ContDiffAt ℝ ∞ (fun r => w r z) t :=
      (hs.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds ⟨ht', hz⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    exact h.differentiableAt (by simp)
  obtain ⟨a, ha, ha'⟩ := exists_between hst
  have point (z : X) : ∃ y : F, z ∈ Ω → Tendsto (fun r => w r z) (𝓝[<] T) (𝓝 y) := by
    by_cases hz : z ∈ Ω
    · obtain ⟨B, hB, h⟩ := hb {z} isCompact_singleton (singleton_subset_iff.mpr hz) a ⟨ha, ha'⟩
      have hl : LipschitzOnWith ⟨B, hB⟩ (fun r => w r z) (Ico a T) :=
        (convex_Ico a T).lipschitzOnWith_of_nnnorm_deriv_le (hd a ⟨ha, ha'⟩ z hz)
          (fun t ht => h t ht z (mem_singleton z))
      have hc : Cauchy (𝓝[<] T) := cauchy_nhds.mono nhdsWithin_le_nhds
      obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.mp
        (hc.map_of_le hl.uniformContinuousOn (le_principal_iff.mpr (Ico_mem_nhdsLT ha')))
      exact ⟨y, fun _ => hy⟩
    exact ⟨0, fun h => (hz h).elim⟩
  choose v hv using point
  have rate (L : Set X) (hL : IsCompact L) (hl : L ⊆ Ω) (σ : ℝ) (hσ : σ ∈ Ioo s T) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖v z - w t z‖ ≤ B * (T - t) := by
    obtain ⟨B, hB, h⟩ := hb L hL hl σ hσ
    refine ⟨B, hB, ?_⟩
    intro t ht z hz
    have h₁ := ((hv z (hl hz)).sub_const (w t z)).norm
    have h₂ : Tendsto (fun r : ℝ => B * ‖r - t‖) (𝓝[<] T) (𝓝 (B * ‖T - t‖)) :=
      tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t).norm
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2)] at h₂
    apply le_of_tendsto_of_tendsto h₁ h₂
    filter_upwards [Ico_mem_nhdsLT hσ.2] with r hr
    exact (convex_Ico σ T).norm_image_sub_le_of_norm_deriv_le (hd σ hσ z (hl hz))
      (fun y hy => h y hy z hz) ht hr
  have hlim : TendstoLocallyUniformlyOn w v (𝓝[<] T) Ω := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
    intro L hl hL
    obtain ⟨B, _, h⟩ := rate L hL hl a ⟨ha, ha'⟩
    have h₀ : Tendsto (fun r : ℝ => B * (T - r)) (𝓝[<] T) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B)).mul
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := T) (s := Iio T))).const_sub T)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Ico_mem_nhdsLT ha', h₀.eventually (gt_mem_nhds hε)] with t ht he
    intro z hz
    rw [dist_eq_norm]
    exact (h t ht z hz).trans_lt he
  refine ⟨v, hlim.continuousOn ?_, hlim, rate⟩
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT hst] with t ht
  exact hs.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨ht, hz⟩

end DifferentialGeometry.PDE.RicciFlow
end
