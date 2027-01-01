/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the incoming scalar flow before the initial trace.
-/
import TransportDensity
import TransportKahler
import ChartGramCenter
import OriginalDiscClockLimitSources

/-! # The affine scalar equation on the resolution open

Measure both volumes in one real basis in each source chart. Divide the
given density by n! times the reference volume there. The ratio pulls
back to the resolution open, where the pole argument is applied.
-/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M V : Type*} [TopologicalSpace M] [TopologicalSpace V] [ChartedSpace E M]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space M] [T2Space V] [SigmaCompactSpace M] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, E)
local notation "Iₙ" => Fin (Module.finrank ℂ E)

/-- Divide the prescribed coefficient by the reference coefficient.
The reference metric need not be the metric used on the compact resolution. -/
theorem prescribed_ratio (B : Module.Basis Iₙ ℂ E) (h g : SmoothRiemannianMetric II V)
    (v : V) (d : ℝ) :
    kltCoefficient B g v / d =
      riemannianVolumeDensity h g v / (d / kltCoefficient B h v) := by
  have gp := (MixedTrace.metricGram_posDef g v (complexRealBasis (E := E) B)).det_pos
  have hvd := MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g v (complexRealBasis (E := E) B)
  rw [Real.sqrt_div gp.le] at hvd
  rw [div_div_eq_mul_div, hvd]
  unfold kltCoefficient
  have hp := (MixedTrace.metricGram_posDef h v (complexRealBasis (E := E) B)).det_pos
  have hh := (Real.sqrt_pos.mpr hp).ne'
  rw [mul_left_comm, div_mul_cancel₀ _ hh]

/-- Pull back the prescribed positive-time equation using one fixed reference
time. The poles refer to the actual pulled-back affine background. -/
theorem transport_clock (j : M → V) (hj : nativeDiscPointForward E j)
    {h : ℝ → SmoothRiemannianMetric II V} {g : ℝ → SmoothRiemannianMetric II M}
    (ht : nativeDiscPointTransport j h g) (a : ℝ)
    (B : Module.Basis Iₙ ℂ E) (D : V → E → ℝ) (hD : ∀ v, 0 < D v (chartAt E v v))
    (A χ : DifferentialForm II V 2) (φ : ℝ → C^∞⟮II, V; ℝ⟯) (T : ℝ)
    (hφ : ContinuousOn (fun q : ℝ × V => φ q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hslab : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ N : ℝ, ∀ t ∈ Icc a b, ∀ v, |φ t v| ≤ N)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (h t) ∧
      canonicalFundamentalForm (h t) = A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff)
    (speed : ∀ t ∈ Ioo 0 T, ∀ v, HasDerivAt (fun u => φ u v)
      (2 * Real.log ((((Module.finrank ℂ E).factorial : ℝ) *
        MixedTrace.chartGramDensity (h t) (chartAt E v) (complexRealBasis (E := E) B)
          (chartAt E v v)) / D v (chartAt E v v))) t) :
    let hR := SchwarzPotential.contMDiff_real_of_complex hj.1
    let P := DifferentialForm.pullback j hR A
    let Q := DifferentialForm.pullback j hR χ
    let f : ℝ → C^∞⟮II, M; ℝ⟯ := fun t => ⟨φ t ∘ j, (φ t).contMDiff.comp hR⟩
    let ρ := fun v => D v (chartAt E v v) / kltCoefficient B (h a) v
    (∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, M; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
        0 ≤ P x e + r * Q x e + manifoldDdc J L L.contMDiff x e) →
    nativeDiscAffineClockPath (g a) f g (ρ ∘ j) P Q T := by
  intro hR P Q f ρ poles
  refine ⟨?_, fun x => div_pos (hD (j x)) (klt_coefficient_pos B (h a) (j x)), ?_,
    fun t ht' => transport_kahler j hj ht t A χ (φ t) (hg t ht').1 (hg t ht').2, ?_, poles⟩
  · exact hφ.comp (f := fun q : ℝ × M => (q.1, j q.2))
      (continuous_fst.prodMk (hj.1.continuous.comp continuous_snd)).continuousOn
      (fun _ hq => ⟨hq.1, mem_univ _⟩)
  · intro t ht' x
    have hu := chart_center_speed B (h t) D (j x) (speed t ht' (j x))
    rw [transport_density j ht a t x]
    rw [prescribed_ratio B (h a) (h t) (j x)] at hu
    exact hu
  intro p q hp hpq hq
  obtain ⟨N, hN⟩ := hslab p q hp hpq hq
  exact ⟨N, fun t htime x => hN t htime (j x)⟩

end MMPCheck
end
