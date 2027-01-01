/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialForceProjection

/-! # Absorbing the favorable connection term at contact -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


/- Adapted from NativeContactAbsorption and OriginalContactAbsorptionSources.
The metric part of the force produces a nonpositive square, so only
the derivative of the corrected force has to enter the data. -/
private def forcedBounds (b e : Frame) (z : E) (G : E → Bilin)
    (L ρ : E → ℝ) (μ K : ℝ) : Prop :=
  let F := nativeKahlerForcing L
  |ρ z| ≤ K ∧ |nativeMetricTrace e z ρ| ≤ K ∧
  (∑ i, (fderiv ℝ ρ z (e i)) ^ 2) ≤ K ∧
  (∑ i, G z (b i) (b i)) ≤ K ∧ (∑ i, F (b i) (b i) z) ≤ K ∧
  ∀ a d v : E, G z a a = 1 → G z d d = 1 → G z v v = 1 →
    (∑ i, (b.repr v i) ^ 2) ≤ K ∧
    |F a a z + F d d z + F v v z| ≤ K ∧
    |fderiv ℝ (F a d) z v + fderiv ℝ (F (Complex.I • a) d) z (Complex.I • v) +
      2 * μ * G z (nativeKahlerGamma G z v d) a| ≤ K

/-- All interior maxima of the comparison made with the constructed
fields are bounded using the indicated data at the point. -/
private def forcedControl (U : Set E) (G : E → Bilin)
    (b : Frame) (L : E → ℝ) (μ : ℝ) : Prop :=
  ∀ z ∈ U, ∀ e : Frame, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
    ∀ (ρ : E → ℝ) (K : ℝ), ContDiffAt ℝ ∞ ρ z → 1 ≤ K →
      forcedBounds b e z G L ρ μ K →
      let P := nativeParallelField G z
      let N := fun (a p : E) => G p (P a p) (P a p)
      let T := fun p => ∑ i, G p (b i) (b i)
      let A := nativeTraceWeight K
      ∀ a d v : E, G z a a = 1 → G z d d = 1 → G z v v = 1 →
        let D := N a * N d * N v
        let S := nativeConnectionComponent G (P a) (P d) (P v)
        ∀ m : ℝ, m = (ρ z * S z) ^ 2 + A * T z →
          IsLocalMax (fun p => (ρ p * S p) ^ 2 + (A * T p - m) * D p) z →
          m ≤ nativeTraceCeiling K

private theorem chart_control (μ : ℝ) (hμ : 0 ≤ μ) :
  ∀ Ω : DifferentialForm I G 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : G,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    let W := fun (b : Frame) (p : E) =>
      Matrix.of fun i j => α p ![b i, Complex.I • b j]
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ p v w, G p v w = α p ![v, Complex.I • w]) ∧
      nativePositiveChart c.target G ∧
      ∀ b : Frame, forcedControl c.target G b
        (fun p => Real.log (Real.sqrt (W b p).det)) μ := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, h⟩ := native_chart_maximum Ω ho hp hc x
  obtain ⟨H, hh, _, hq⟩ := native_chart_coercivity Ω ho hp hc x
  have heq : H = G := by
    ext p a d
    exact (hh p a d).trans (hg p a d).symm
  subst H
  refine ⟨G, hg, hpos, ?_⟩
  intro b z hz e he ρ K hr hk hd P N T A a d v ha hD hv D S m hm hmax
  have hw : W e z = 1 := by
    simp only [hg] at he
    exact he
  obtain ⟨hT, h₀, h₁⟩ := hq z hz b e hw
  have h₂ := h z hz b e hw a d v ha hD hv ρ T A m hr hT hm hmax
  have h₃ := h₁ a d v ha hD
  have hs : S z = G z (nativeKahlerGamma G z v d) a := by
    simp [S, nativeConnectionComponent, P, nativeParallelField]
  rw [← hs] at h₃
  obtain ⟨hr₀, hc, hj, ht, hf, hvec⟩ := hd
  obtain ⟨hV, hn, hb⟩ := hvec a d v ha hD hv
  rw [← hs] at hb
  rw [hm]
  refine native_contact_absorption K _ _ _ _ _ _ _ _ _ _ hk hr₀ ht hV hf hb hc hj hn h₀ h₃ ?_
  unfold A at h₂
  linarith only [h₂, mul_nonneg (mul_nonneg zero_le_two hμ) (sq_nonneg (ρ z * S z))]


end MMPCheck.Projective
end
