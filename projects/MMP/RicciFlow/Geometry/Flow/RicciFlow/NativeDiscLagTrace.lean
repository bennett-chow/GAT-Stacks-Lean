/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGapPower

/-! # Exact trace of the terminal background at positive lag -/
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

/-- Trace the terminal background at a strictly interior time.
The time weight is the remaining lag. No terminal metric occurs. -/
def nativeDiscLagTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (p T : ℝ) (f v : ℝ → C^∞⟮II, M; ℝ⟯) (B χ : Form E M 2),
    let g := S.family.metric
    let W := fun t => (T - t) • v t + f t
    nativeAffinePotentialPath S p T f v →
    (∀ t ∈ Ioo p T, canonicalFundamentalForm (g t) =
      B + t • χ + manifoldDdc J (f t) (f t).contMDiff) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun z : ℝ × M => W z.1 z.2) (Ioo p T ×ˢ univ) ∧
    ∀ t ∈ Ioo p T, ∀ x,
      let e := smoothOrthoFrameBasis (g t) x
      HasDerivAt (fun s => W s x) (-2 * (T - t) * S.scalar t x) t ∧
      deriv (fun s => W s x) t - ΔG (g t) (W t) x =
        (∑ i, (B + T • χ) x ![e i, J x (e i)]) - (Module.finrank ℝ E : ℝ)

open private frozen_form frozen_form_time frozen_form_add frozen_form_mul frozen_scalar from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
open private clock_lap_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLaplacian

private lemma lag_diagonal {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {p T : ℝ} {f v : ℝ → C^∞⟮II, M; ℝ⟯} {B χ : Form E M 2}
    (hp : nativeAffinePotentialPath S p T f v)
    (hB : ∀ t ∈ Ioo p T, canonicalFundamentalForm (S.family.metric t) =
      B + t • χ + manifoldDdc J (f t) (f t).contMDiff)
    (t : ℝ) (ht : t ∈ Ioo p T) (x : M) (u : TangentSpace II x) :
    frozen_form ((T - t) • v t + f t) x ![u, J x u] =
      (S.family.metric t).inner x u u - 2 * (T - t) * S.ricciAt t x (vec2 u u) -
        (B + T • χ) x ![u, J x u] := by
  let Q (β : DifferentialForm II M 2) := β x ![u, J x u]
  have ha (r : ℝ) (hr : r ∈ Ioo p T) :
      (S.family.metric r).inner x u u = Q B + r * Q χ + Q (frozen_form (f r)) := by
    have hh := (hp.2.1 r hr).1
    change _ = (B + r • χ + frozen_form (f r)) x ![u, J x u]
    unfold frozen_form
    rw [← hB r hr, canonicalFundamentalForm_apply _ hh, hh]
  have hd : HasDerivAt (fun r => (S.family.metric r).inner x u u)
      (Q χ + Q (frozen_form (v t))) t := by
    have hq : HasDerivAt (fun r => Q B + r * Q χ) (Q χ) t := by
      simpa using (((hasDerivAt_id' t).mul_const (Q χ)).const_add (Q B))
    apply (hq.add (frozen_form_time S hp t ht x u)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using ha r hr
  have hu : Q χ + Q (frozen_form (v t)) = -2 * S.ricciAt t x (vec2 u u) :=
    hd.unique (metricDerivAt S hS ⟨t, hp.1 ht⟩ x u u)
  rw [frozen_form_add, frozen_form_mul, ha t ht]
  change (T - t) * Q (frozen_form (v t)) + Q (frozen_form (f t)) =
    _ - 2 * (T - t) * S.ricciAt t x (vec2 u u) - (Q B + T * Q χ)
  linear_combination (T - t) * hu

/-- Differentiate on the open time interval. In the same real
orthonormal frame the Ricci contraction cancels the speed derivative. -/
theorem native_disc_lag_trace {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscLagTraceContract S := by
  intro hS p T f v B χ g W hp hB
  have hf := (hp.2.2.1 f (by simp)).2
  have hv := (hp.2.2.1 v (by simp)).2
  refine ⟨((contMDiffOn_const.sub contMDiffOn_fst).mul hv).add hf, ?_⟩
  intro t ht x e
  obtain ⟨q, H, hH⟩ := hp.2.2.2.2.1
  have hρ := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q (hp.1 ht) x
  have hne := (riemannianVolumeDensity_pos q (S.base.metric t) x).ne'
  have hd : HasDerivAt (fun r => v r x) (-2 * S.scalar t x) t := by
    have hd' := (((hρ.log hne).const_mul 2).add_const (H x))
    rw [mul_div_cancel_right₀ _ hne, mul_neg, ← neg_mul] at hd'
    apply hd'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using hH r hr x
  have hw : HasDerivAt (fun r => W r x) (-2 * (T - t) * S.scalar t x) t := by
    have hy := (((hasDerivAt_id' t).const_sub T).mul hd).add (hp.2.2.2.1 t ht x)
    exact hy.congr_deriv (by ring)
  refine ⟨hw, ?_⟩
  have ho : ∀ i j, (g t).inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal (g t) x i j
  have hR : S.scalar t x = ∑ i, S.ricciAt t x (vec2 (e i) (e i)) :=
    frozen_scalar (g t) x e ho
  have he (i) : manifoldDdc J (W t) (W t).contMDiff x ![e i, J x (e i)] =
      1 - 2 * (T - t) * S.ricciAt t x (vec2 (e i) (e i)) -
        (B + T • χ) x ![e i, J x (e i)] := by
    have h := lag_diagonal S hS hp hB t ht x (e i)
    have hi : (S.family.metric t).inner x (e i) (e i) = 1 := by
      exact (ho i i).trans (ite_eq_left rfl)
    rw [hi] at h
    exact h
  rw [hw.deriv, hR, clock_lap_sum (g t) (hp.2.1 t ht) x e ho (W t)]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
