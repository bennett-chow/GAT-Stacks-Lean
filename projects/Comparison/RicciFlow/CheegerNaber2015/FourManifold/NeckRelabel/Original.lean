/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckRelabel.Transport
import RicciFlow.CheegerNaber2015.FourManifold.BoundedQuotient.Uniqueness

/-! The original global neck may be assigned any previously identified bounded-order
group approximating its first based two-ball. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius Metric.SplitCone
  DifferentialGeometry.Geometry VolumeScales
local notation "V" => Coordinates 4
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The image and all dyadic metric estimates remain valid upon enlarging the tolerance. -/
theorem IsDyadicQuotientNeck.mono {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
    {Q : RoundSphereQuotient V 3} {α N : ℕ} {a b : ℝ} {P}
    (h : IsDyadicQuotientNeck g p Q α N a P) (hab : a ≤ b) :
    IsDyadicQuotientNeck g p Q α N b P := by
  refine ⟨h.source,h.capture,?_,fun i => (h.metric i).trans_le hab⟩
  intro y hy
  obtain ⟨hl,hu⟩ := h.enclosure hy
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1-b ≤ 1-a)
    (half_pos (dyadicRadius_pos _)).le).trans_lt hl,
    hu.trans_le (mul_le_mul_of_nonneg_right (by linarith : 1+a ≤ 1+b)
      (by positivity [dyadicRadius_pos α]))⟩

/-- A single marked two-ball at the first good scale identifies the *prescribed*
bounded-order model. No smooth chart or independent density hypothesis for that label
is needed. All later qualifying endpoints have a neck in that group's own coordinates. -/
theorem exists_prescribed_quotient_neck_at_good_scale {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (N₀ : ℕ) : ∃ θ δ₀ : ℝ, 0 < θ ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ α : ℕ, annularVolumeDrop g δ x (dyadicRadius α) < δ →
      ∀ Q : RoundSphereQuotient.{0, 0} V 3, Nat.card Q.Γ ≤ N₀ →
      HasRoundQuotientApproximation (scaleMetric ((dyadicRadius α)⁻¹^2)
        (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g) (hg.scaleMetric _ _) x Q 2 θ →
      ∀ N : ℕ, Real.log (Nat.card Q.Γ) - δ ≤ logVolumeRatio g δ x (dyadicRadius (α + N) / 4) →
        ∃ E, IsDyadicQuotientNeck g x Q α N ε E := by
  obtain ⟨models,_,H⟩ := exists_exact_quotient_neck_at_good_scale hv
  let K := max N₀ (models.sup (fun D => Nat.card D.Γ))
  obtain ⟨θ,hθ,Hθ⟩ := exists_unique_marked_quotient_of_bounded_order K
  obtain ⟨δ₀,hδ₀,H'⟩ := H (min ε θ) (lt_min hε hθ)
  refine ⟨θ,δ₀,hθ,hδ₀,?_⟩
  intro δ hδ hδ' M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvp x hx α hgood Q hQ hmodel N hV
  obtain ⟨D,hD,hd,hn⟩ := H' δ hδ hδ' M g hg p hRic hvp x hx α hgood
  obtain ⟨O,hO⟩ := Hθ M _ (hg.scaleMetric _ _) x Q D (hQ.trans (le_max_left ..))
    ((Finset.le_sup (f := fun F : RoundSphereQuotient.{0, 0} V 3 => Nat.card F.Γ) hD).trans
      (le_max_right ..)) hmodel (hd.based.mono (min_le_right ..))
  have hcard : Nat.card Q.Γ = Nat.card D.Γ := by
    rw [round_action_card_range,round_action_card_range,← hO]
    exact Nat.card_congr ((MulAut.conj O).subgroupMap Q.ρ.range).toEquiv
  obtain ⟨P,hP⟩ := hn N (hcard ▸ hV)
  obtain ⟨E,_,hE⟩ := hP.of_conjugate O hO
  exact ⟨E,hE.mono (min_le_left ..)⟩

end DifferentialGeometry.FourManifold
