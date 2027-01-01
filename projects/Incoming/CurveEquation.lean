/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with Peng Lu's curve scalar and potential theorems.
-/
import CurveJacobian
import CurveRatio
import CurveLevi

/-! # The prescribed metric and scalar on a projective curve

Recover the volume coefficient from one slice. Compare both tangent
arguments to keep the original metric in the heat problem. The recovered
scalar can be replaced on the proper interval since the time derivative
is local there. No equality of extensions to the endpoints is used.
-/

noncomputable section
open Set Filter Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

variable {T τ : ℝ} {H K : V → V → ℝ} {A B : Form F V 2}

/-- The centered scalar equation implies the potential equations for the
given metric on the full proper interval. -/
theorem curve_prescribed_potential (hd : Module.finrank ℂ F = 1) (ht : τ ∈ Ioo 0 T)
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) =
        (1 - t / T) • A + (t / T) • B + manifoldDdc J (φ t) (φ t).contMDiff)
    {D : V → ℝ}
    (hs : nativeDiscPointCurveScalar (F := F) T H K (T⁻¹ • (B - A)) (fun t => ⇑(φ t)) D) :
    nativeDiscPointPotential g A (T⁻¹ • (B - A)) A B φ T := by
  obtain ⟨k, ψ, hf, hk, h₀, h₁, _, hp, L, hL, hder⟩ :=
    native_disc_marking_pointcurvescalar hd T τ ht H K A B ha hb (fun t => ⇑(φ t)) D hs
  have he : EqOn k g (Ioo 0 T) := by
    intro t h
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have haff : (1 - t / T) • A + (t / T) • B = A + t • (T⁻¹ • (B - A)) := by
      rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
      abel
    obtain ⟨hh, hu⟩ := hg t h
    rw [haff] at hu
    exact (hk t h x v w).trans (klt_levi_pair ha hb hh hu x v w)
  refine ⟨h₀, h₁, hs.1.1, ?_, L, hL, ?_⟩
  · intro t h
    refine ⟨?_, ?_⟩
    · rw [← he h]
      exact (hp t h).1
    rw [(hg t h).2, sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
    abel
  intro t h x z hz
  rw [← he h]
  refine (hder t h x z hz).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds h] with r hr
  exact (congrFun (hf r hr) _).symm

variable [T2Space V] [CompactSpace V]

/-- Interpolation, space-time smoothness and the scalar measure equation.
The closed-slab bound follows from compactness of the curve. -/
def CurveSolution (T : ℝ) (A B : Form F V 2) (ν : Measure V)
    (φ : ℝ → C^∞⟮II, V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II V) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
    canonicalFundamentalForm (g t) =
      (1 - t / T) • A + (t / T) • B + manifoldDdc J (φ t) (φ t).contMDiff) ∧
  ∀ t ∈ Ioo 0 T, kahlerVolume (g t) = ν.withDensity
    (fun y => ENNReal.ofReal (Real.exp (deriv (fun s => φ s y) t / 2)))

/-- The given measure, slope and proper solution supply both formulations
of the scalar equation. Only one reference time is needed. -/
theorem curve_scalar_inputs (hd : Module.finrank ℂ F = 1) (ht : τ ∈ Ioo 0 T)
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    {ν : Measure V} (E : Module.Basis Iₙ ℂ F)
    (hχ : DensitySlope ν E (T⁻¹ • (B - A))) (hs : CurveSolution T A B ν φ g) :
    ∃ D : V → ℝ, (∀ x, 0 < D x) ∧
      nativeDiscPointCurveScalar (F := F) T H K (T⁻¹ • (B - A)) (fun t => ⇑(φ t)) D ∧
      nativeDiscPointPotential g A (T⁻¹ • (B - A)) A B φ T := by
  obtain ⟨hφ, hg, hν⟩ := hs
  obtain ⟨R, hc, hp, he⟩ := curve_measure_ratio g ν (fun t => ⇑(φ t)) ht hφ (hν τ ht)
  subst ν
  have hslab : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ,
      ∀ t ∈ Icc a b, ∀ x, |φ t x| ≤ C := by
    intro a b ha' _ hb'
    have hu : Icc a b ×ˢ (univ : Set V) ⊆ Ioo 0 T ×ˢ univ :=
      fun _ h => ⟨⟨ha'.trans_le h.1.1, h.1.2.trans_lt hb'⟩, h.2⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image
      ((hφ.continuousOn.mono hu).abs)
    exact ⟨C, fun t ht' x => hC ⟨(t, x), ⟨ht', mem_univ _⟩, rfl⟩⟩
  have hspeed := fun t (h : t ∈ Ioo 0 T) =>
    scalar_speed_at (g τ) (g t) R hc hp (fun s => ⇑(φ s)) h hφ (hν t h)
  let D := fun x => R x * chartDensity (g τ) x x
  have hD : ∀ x, 0 < D x := fun x =>
    mul_pos (hp x) (chartDensity_pos (g τ) x (mem_chart_source F x))
  have hs : nativeDiscPointCurveScalar (F := F) T H K (T⁻¹ • (B - A)) (fun t => ⇑(φ t)) D :=
    ⟨curve_levi_flow hd (g τ) hc hp ha hb hφ hslab hg hspeed,
      curve_density_slope hd E (g τ) hc hp hχ⟩
  exact ⟨D, hD, hs, curve_prescribed_potential hd ht ha hb hg hs⟩

end MMPCheck
end
