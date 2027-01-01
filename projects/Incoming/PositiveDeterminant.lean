/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application to the prescribed affine solution.
-/
import ConvexDeterminant
import NormalizedDomination
import PoleSlope
import RegularTraceApplication
import OutgoingGauge

/-! # A fixed incoming measure for the given proper solution

Take both density ratios relative to the same smooth reference metric.
The curvature identities use these exact ratios. The measure equation
supplies the scalar speed and all outgoing volumes. Only the incoming
terminal metric needs a separate determinant upper bound.
-/

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

set_option maxHeartbeats 1800000 in
-- Unfold the two volume normalizations and compare the canonical forms on the same carrier.
/-- The common reference measure is the incoming adapted volume. Arbitrary
positive slabs require bounds for the scalar potential only. -/
theorem positive_determinant (h k : SmoothRiemannianMetric II N) (p m : N → ℝ)
    (cp : Continuous p) (cm : Continuous m) (hp : ∀ x, 0 < p x) (hm : ∀ x, 0 < m x)
    (hs : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (p x)))
    (ht : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (m x)))
    (β χ Θ ρ ρminus : Form E N 2)
    (hplus : (-(1 / 2 : ℝ)) • χ = ρ - manifoldDdc J _ hs)
    (hminus : ρminus = ρ - manifoldDdc J _ ht)
    {c A R₀ L : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hmin : ∀ x, L ≤ Real.log (m x / p x))
    (hk : MetricOfForm k Θ) (hR : ∀ x, riemannianVolumeDensity h k x ≤ R₀ * m x)
    (U : N → ℝ) (hU : ContMDiff II 𝓘(ℝ) ∞ U) (hU₀ : ∃ M : ℝ, ∀ x, |U x| ≤ M)
    (hΘ : Θ = β + manifoldDdc J U hU)
    (hβ : ∀ x, SemiposAt β x) (hi : ∀ x, SemiposAt (Θ - c • β) x)
    (hr : ∀ x, SemiposAt (ρminus + A • β) x)
    {T b : ℝ} (hb : 0 < b) (hbT : b < T)
    {φ : ℝ → C^∞⟮II, N; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II N}
    (sol : PositiveSolution T β χ (adaptedVolume h p) φ g)
    (poles : ∀ r ∈ Ioo 0 T, ∃ f : C^∞⟮II, N; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ f x}) ∧
      (∀ x, f x ≤ 0) ∧ ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
        0 ≤ β x e + r * χ x e + manifoldDdc J f f.contMDiff x e)
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (initial : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t x - U x| ≤ ε t) :
    ∃ D : ℝ, ∀ t ∈ Ioo 0 b,
      (∀ x, Real.exp (deriv (fun s => φ s x) t / 2 - Real.log (m x / p x)) ≤ Real.exp D) ∧
      riemannianVolumeMeasure II N (g t) ≤
        ENNReal.ofReal (Real.exp D / ((Module.finrank ℂ E).factorial : ℝ)) • adaptedVolume h m := by
  let P := fun x => Real.log (m x / p x)
  let V := fun t x => deriv (fun s => φ s x) t
  let ρplus := (-(1 / 2 : ℝ)) • χ
  let ω₁ := fun t => canonicalFundamentalForm (g t)
  have sub : Ioo 0 b ⊆ Ioo 0 T := Ioo_subset_Ioo_right hbT.le
  obtain ⟨hP, hρ⟩ := outgoing_gauge_curvature ρ ρplus ρminus p m P hp hm hs ht
    hplus hminus (fun _ => rfl)
  have speed (t : ℝ) (ht' : t ∈ Ioo 0 b) (x : N) :
      V t x = 2 * Real.log (riemannianVolumeDensity h (g t) x / p x) :=
    (scalar_speed_at h (g t) p cp hp (fun s => φ s) (sub ht') sol.1
      (sol.2.2.2 t (sub ht')) x).deriv
  have hd (t : ℝ) (ht' : t ∈ Ioo 0 b) (x : N) :
      HasDerivAt (fun s => φ s x) (V t x) t := by
    rw [speed t ht' x]
    exact scalar_speed_at h (g t) p cp hp (fun s => φ s) (sub ht') sol.1
      (sol.2.2.2 t (sub ht')) x
  obtain ⟨hΘpos, hωpos, hR', hvol, ratio, _⟩ :=
    outgoing_density_of_metrics h k g Θ ω₁ p m P V hb hk
      (fun t ht' => metricOfForm_of_hermitian (sol.2.2.1 t (sub ht')).1)
      cp.measurable cm.measurable hp hm (fun _ => rfl) hR speed
  obtain ⟨f, hfk, hfn, hfp⟩ := poles b ⟨hb, hbT⟩
  obtain ⟨ℓ, hlk, hln, hlog⟩ := pole_slope hb hβ f hfk hfn hfp
  have hω (t : ℝ) (ht' : t ∈ Ioo 0 b) : ω₁ t = β - (2 * t) • ρplus +
      manifoldDdc J (φ t) (φ t).contMDiff := by
    unfold ρplus
    rw [smul_smul, show (2 * t) * (-(1 / 2 : ℝ)) = -t by ring, neg_smul, sub_neg_eq_add]
    exact (sol.2.2.1 t (sub ht')).2
  have hconc := positive_concavity (hb.trans hbT) sol poles
  obtain ⟨C, _, bound⟩ := convex_determinant β Θ ρplus ρminus ω₁ U P ℓ
    (fun x => riemannianVolumeDensity h k x / m x) (fun t => φ t) V ε hb hc hA hU hP
    ℓ.contMDiff (fun t _ => (φ t).contMDiff) hΘ hρ hω hΘpos hωpos hβ hi hr hR' hvol
    hmin hln hlk hlog hU₀ (by
      intro a t ha hat ht'
      obtain ⟨M, hM⟩ := sol.2.1 a t ha hat.le (ht'.trans hbT)
      refine ⟨sol.1.continuousOn.mono ?_, M, fun s h' x => (le_abs_self _).trans (hM s h' x)⟩
      exact fun _ hz => ⟨⟨ha.trans_le hz.1.1, hz.1.2.trans_lt (ht'.trans hbT)⟩, hz.2⟩)
    hε initial hd (fun x => (hconc x).subset sub (convex_Ioo _ _))
  refine ⟨(C + (Module.finrank ℝ E : ℝ)) / 2, ?_⟩
  intro t ht'
  have hs' := fun x => (bound t ht' x).2
  exact ⟨hs', normalized_domination _ _ _ (Module.finrank ℂ E) (V t) P _
    (sol.2.2.2 t (sub ht')) ratio hs'⟩

end MMPCheck
end
