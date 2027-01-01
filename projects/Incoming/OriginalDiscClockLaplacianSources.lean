/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLaplacian
import OriginalDiscClockStokesSources

/-! # A stationary logarithm from one positive restart -/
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

/-- One fixed logarithm works throughout the positive restart.
Its integral cost can depend on the proper end. -/
def nativeDiscAffineLogContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (s T : ℝ) (h : SmoothRiemannianMetric II M)
    (f : ℝ → C^∞⟮II, M; ℝ⟯) (R : M → ℝ) (A χ : Form E M 2),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let d : ℝ := Module.finrank ℝ E
    s ∈ Ioo 0 T → Ico s T ⊆ D.regular →
    nativeDiscAffineClockPath h f g R A χ T →
    (∀ x, ∀ w : TangentSpace II x, let e := ![w, J x w]
      0 ≤ A x e + T * χ x e) →
    (∀ t ∈ Ico s T, CanonicalKahlerPotential.IsKahler (g t) ∧
      ∀ x, -(d / (2 * s)) ≤ S.scalar t x) →
    IsFiniteMeasure (μ s) →
    ∃ (L : C^∞⟮II, M; ℝ⟯) (V : ℝ), (∀ x, 1 ≤ L x) ∧
      (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
      (∀ t ∈ Ico s T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V ∧
        ∃ q : M → ℝ, Integrable q (μ t) ∧
          (∫ x, q x ∂μ t) ≤ 2 * d * V / ((T - t) / (T - s)) ∧
          ∀ x, 0 ≤ q x ∧ -q x ≤ ΔG (g t) (-L) x) ∧
      ∀ b ∈ Ico s T, slabLogLaplacian S s (b - s)

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private lemma pole_volume {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (s T B : ℝ) (hB : 0 ≤ B) (hr : Ico s T ⊆ D.regular)
    (hk : ∀ t ∈ Ioo s T, ∀ x, -B ≤ S.scalar t x) :
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    IsFiniteMeasure (μ s) → ∃ V : ℝ, 0 ≤ V ∧
      ∀ t ∈ Ico s T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V := by
  intro μ hμ
  let ν := ENNReal.ofReal (Real.exp (B * (T - s))) • μ s
  have hν : IsFiniteMeasure ν := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨max ((μ s).real univ) (ν.real univ), measureReal_nonneg.trans (le_max_left _ _), ?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h
  · exact ⟨hμ, le_max_left _ _⟩
  have he : μ t ≤ ν := regular_volume_bound S hS hB hr hk ⟨h, ht.2⟩
  exact ⟨isFiniteMeasure_of_le ν he, le_trans
    (show (μ t).real univ ≤ ν.real univ from
      ENNReal.toReal_mono (measure_ne_top ν _) (he univ)) (le_max_right _ _)⟩

omit [SigmaCompactSpace M] in
private lemma pole_compare (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (A χ : Form E M 2)
    (s t T : ℝ) (hst : s ≤ t) (ht : t < T) (u f : Sc)
    (hf : canonicalFundamentalForm g = A + t • χ + manifoldDdc J f f.contMDiff)
    (hT : ∀ x, ∀ w : TangentSpace II x, let e := ![w, J x w]
      0 ≤ A x e + T * χ x e)
    (hu : ∀ x, ∀ w : TangentSpace II x, let e := ![w, J x w]
      0 ≤ A x e + s * χ x e + manifoldDdc J u u.contMDiff x e) (x : M) :
    -(Module.finrank ℝ E : ℝ) ≤ (T - t) / (T - s) * ΔG g u x - ΔG g f x := by
  apply native_disc_clock_laplacian g hg u f _ x
  intro w e
  have hp := sub_pos.mpr (hst.trans_lt ht)
  let θ := (T - t) / (T - s)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.le) hp.le
  have hθ' : θ ≤ 1 := (div_le_one hp).mpr (sub_le_sub_left hst T)
  have he : θ * (T - s) = T - t := div_mul_cancel₀ _ hp.ne'
  rw [hf]
  change 0 ≤ A x e + t * χ x e + manifoldDdc J f f.contMDiff x e +
    θ * manifoldDdc J u u.contMDiff x e - manifoldDdc J f f.contMDiff x e
  have h₁ := mul_nonneg hθ (hu x w)
  have h₂ := mul_nonneg (sub_nonneg.mpr hθ') (hT x w)
  change 0 ≤ θ * (A x e + s * χ x e + manifoldDdc J u u.contMDiff x e) at h₁
  change 0 ≤ (1 - θ) * (A x e + T * χ x e) at h₂
  linarith only [h₁, h₂, congrArg (fun a => a * χ x e) he]

private lemma pole_slice (g : SmoothRiemannianMetric II M)
    (P u f : Sc) (C V θ d : ℝ) (hθ : 0 < θ) (hd : 0 ≤ d)
    (hu : ∀ x, |u x| ≤ C) (hf : ∀ x, |f x| ≤ C)
    (h₁ : ∀ x, -d ≤ θ * ΔG g u x - ΔG g f x)
    (h₂ : ∀ x, -d ≤ θ * ΔG g P x - ΔG g f x) :
    let μ := riemannianVolumeMeasure II M g
    let L : Sc := -(P + (-1 : ℝ) • u + ContMDiffMap.const (-(C + 1)))
    (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    IsFiniteMeasure μ → μ.real univ ≤ V →
    ∃ q : M → ℝ, Integrable q μ ∧ (∫ x, q x ∂μ) ≤ 2 * d * V / θ ∧
      ∀ x, 0 ≤ q x ∧ -q x ≤ ΔG g (-L) x := by
  intro μ L hk hμ hV
  let v : Sc := θ • u + (-1 : ℝ) • f
  have hv (x) : v x ≤ θ * C + C := by
    change θ * u x + -1 * f x ≤ _
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hu x)).2 hθ.le, (abs_le.mp (hf x)).1]
  have he (x) : ΔG g v x = θ * ΔG g u x - ΔG g f x := by
    unfold v
    rw [Δ_g_add, laplace_scale, laplace_scale, neg_one_mul, sub_eq_add_neg]
  have hl (x) : ΔG g (-L) x = ΔG g P x - ΔG g u x := by
    unfold L
    rw [neg_neg, Δ_g_add, Δ_g_const, add_zero, Δ_g_add, laplace_scale,
      neg_one_mul, sub_eq_add_neg]
  obtain ⟨q, hi, hb, hp⟩ := native_disc_pole_cost g hμ L v θ d _ hθ hd hk hv
    (fun x => (h₁ x).trans_eq (he x).symm) (fun x => by
      rw [he, hl]
      linarith only [h₂ x])
  exact ⟨q, hi, hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hV (by positivity)) hθ.le), hp⟩

/-- Freeze the difference of the restart potential and the pole.
The two comparisons use the same terminal semipositivity. -/
theorem native_disc_affine_log {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscAffineLogContract S := by
  intro hS s T h f R A χ g μ d hs hr path hT hg hμ
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hh : s ∈ Ico s T := ⟨le_rfl, hs.2⟩
  obtain ⟨V, hV, hvol⟩ := pole_volume S hS s T (d / (2 * s))
    (div_nonneg hd (mul_nonneg (by norm_num) hs.1.le)) hr
    (fun t ht => (hg t ⟨ht.1.le, ht.2⟩).2) hμ
  obtain ⟨P, hk, hn, hp⟩ := path.2.2.2.2.2 s hs
  obtain ⟨C, _, hC, _⟩ := native_disc_affine_speed h f g R A χ T path hT s hs
  let L : Sc := -(P + (-1 : ℝ) • f s + ContMDiffMap.const (-(C + 1)))
  have hL (x) : L x = -(P x + -1 * f s x + -(C + 1)) := rfl
  have hlo (x) : 1 ≤ L x := by linarith only [hL x, hn x, (abs_le.mp (hC s hh x).1).1]
  have hcomp (z : ℝ) : IsCompact {x | L x ≤ z} := by
    apply (hk (1 - z)).of_isClosed_subset (isClosed_le L.contMDiff.continuous continuous_const)
    intro x hx
    change L x ≤ z at hx
    change 1 - z ≤ P x
    linarith only [hL x, hx, (abs_le.mp (hC s hh x).1).1]
  have hu (x) (w : TangentSpace II x) :
      0 ≤ A x ![w, J x w] + s * χ x ![w, J x w] +
        manifoldDdc J (f s) (f s).contMDiff x ![w, J x w] := by
    change 0 ≤ (A + s • χ + manifoldDdc J (f s) (f s).contMDiff) x ![w, J x w]
    rw [← (path.2.2.2.1 _ hs).2, canonicalFundamentalForm_apply _ (hg s hh).1.1, (hg s hh).1.1]
    exact metric_inner_self_nonneg _ x w
  have hc (t) (ht : t ∈ Ico s T) :=
    pole_compare (g t) (hg t ht).1 A χ s t T ht.1 ht.2
  have cost (t) (ht : t ∈ Ico s T) :=
    pole_slice (g t) P (f s) (f t) C V ((T - t) / (T - s)) d
      (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hs.2)) hd
      (fun x => (hC s hh x).1) (fun x => (hC t ht x).1)
      (hc t ht _ _ (path.2.2.2.1 t ⟨hs.1.trans_le ht.1, ht.2⟩).2 hT hu)
      (hc t ht _ _ (path.2.2.2.1 t ⟨hs.1.trans_le ht.1, ht.2⟩).2 hT hp)
      hcomp (hvol t ht).1 (hvol t ht).2
  refine ⟨L, V, hlo, hcomp, fun t ht => ⟨(hvol t ht).1, (hvol t ht).2, cost t ht⟩, ?_⟩
  intro b hb
  refine ⟨L, 2 * d * V / ((T - b) / (T - s)), hlo, hcomp, ?_⟩
  intro r hr
  have hle : s + r ≤ b := by linarith only [hr.2]
  obtain ⟨q, hi, hm, hq⟩ := cost (s + r) ⟨le_add_of_nonneg_right hr.1, hle.trans_lt hb.2⟩
  exact ⟨q, hi, hm.trans (div_le_div_of_nonneg_left (by positivity)
    (div_pos (sub_pos.mpr hb.2) (sub_pos.mpr hs.2))
    (div_le_div_of_nonneg_right (sub_le_sub_left hle T) (sub_nonneg.mpr hs.2.le))), hq⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_log))

end DifferentialGeometry.PDE.RicciFlow
end
