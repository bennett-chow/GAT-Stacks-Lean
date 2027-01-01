/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityLocalEnergy

/-! # Ordinary compact energy from the actual kernel energy

Nonnegative integrals retain finiteness explicitly. The argument introduces no
moment of the coordinate itself and does not totalize a divergent real integral.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A true represented pole density bounded below on C controls every
nonnegative spatial energy on C by its full kernel integral. -/
theorem IsMinimalConjugateDensity.compact_energy_lintegral_le
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsMinimalConjugateDensity G l h p ν k)
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) M) {s c : ℝ} (hs : s ∈ Ioo l h)
    {C : Set M} (hC : MeasurableSet C)
    (hbound : ∀ y ∈ C, c ≤ k s y * riemannianVolumeDensity R (G s) y)
    (e : M → ℝ≥0∞) :
    ENNReal.ofReal c * (∫⁻ y in C, e y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M R) ≤
      ∫⁻ y, e y ∂ν s := by
  let m := riemannianVolumeMeasure 𝓘(ℝ, E) M R
  let D := fun y => k s y * riemannianVolumeDensity R (G s) y
  have hm : Measurable (fun y => ENNReal.ofReal (D y)) :=
    ((H.fundamental.continuous_slice hs).mul
      (riemannianVolumeDensity_contMDiff R (G s)).continuous).measurable.ennreal_ofReal
  have hrep : ν s = m.withDensity (fun y => ENNReal.ofReal (D y)) := by
    rw [← H.represents s hs, riemannianVolumeMeasure_eq_withDensity R (G s),
      ← withDensity_mul _
        ((riemannianVolumeDensity_contMDiff R (G s)).continuous.measurable.ennreal_ofReal)
        ((H.fundamental.continuous_slice hs).measurable.ennreal_ofReal)]
    congr 1
    funext y
    rw [mul_comm, ENNReal.ofReal_mul (H.fundamental.positive s hs y).le]
    rfl
  have heq : (∫⁻ y in C, e y ∂ν s) =
      ∫⁻ y in C, ENNReal.ofReal (D y) * e y ∂m := by
    rw [hrep, restrict_withDensity hC]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) e
  calc
    _ = ∫⁻ y in C, ENNReal.ofReal c * e y ∂m :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ y in C, ENNReal.ofReal (D y) * e y ∂m :=
      lintegral_mono_ae (ae_restrict_of_forall_mem hC fun y hy =>
        mul_le_mul (ENNReal.ofReal_le_ofReal (hbound y hy)) le_rfl
          (by positivity) (by positivity))
    _ = ∫⁻ y in C, e y ∂ν s := heq.symm
    _ ≤ ∫⁻ y, e y ∂ν s := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The comparison integrates over an arbitrary time measure on a compact
strict-past band. It requires no separate measurability of the time density. -/
theorem IsMinimalConjugateDensity.compact_spacetime_energy_lintegral_le
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsMinimalConjugateDensity G l h p ν k)
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) M) {c : ℝ}
    (hwin : Icc a b ⊆ Ioo l h) {C : Set M} (hC : MeasurableSet C)
    (hbound : ∀ t ∈ Icc a b, ∀ y ∈ C,
      c ≤ k t y * riemannianVolumeDensity R (G t) y)
    (τ : Measure (Icc a b)) (e : ℝ → M → ℝ≥0∞) :
    ENNReal.ofReal c * (∫⁻ t : Icc a b, ∫⁻ y in C, e t.val y
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M R ∂τ) ≤
        ∫⁻ t : Icc a b, ∫⁻ y, e t.val y ∂ν t.val ∂τ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun t =>
    H.compact_energy_lintegral_le R (hwin t.property) hC (hbound _ t.property) (e t.val)

variable [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

/-- Finite actual kernel energy implies finite ordinary local gradient energy
relative to the time-zero volume, on every compact strict-past spatial band. -/
theorem canonical_compact_gradient_energy_lt_top
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hmin : HasMinimalRescaledPoleKernels hn μ)
    {q h a b : ℝ} (hq : 0 < q) (hh : h < q) (hb : b < h)
    (p : M) {C : Set M} (hC : IsCompact C) (τ : Measure (Icc a b))
    (v : ℝ → M → ℝ) :
    let G := localSignScaledMetric hn q hq
    let ν := transportedPoleMeasure hn μ q h p
    (∫⁻ t : Icc a b, ∫⁻ y, ENNReal.ofReal (normGradSqFun (G t.val) (v t.val) y)
      ∂ν t.val ∂τ) < ⊤ →
    (∫⁻ t : Icc a b, ∫⁻ y in C, ENNReal.ofReal (normGradSqFun (G t.val) (v t.val) y)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0) ∂τ) < ⊤ := by
  intro G ν hfinite
  obtain ⟨l, k, c, hla, hlh, H, hc, hbound⟩ :=
    exists_canonical_kernel_uniform_lower_bound hn μ hmin hq hh hb p hC
  have hwin : Icc a b ⊆ Ioo l h := fun t ht =>
    ⟨hla.trans_le ht.1, ht.2.trans_lt hb⟩
  have hle := H.compact_spacetime_energy_lintegral_le (G 0) hwin hC.measurableSet hbound τ
    (fun t y => ENNReal.ofReal (normGradSqFun (G t) (v t) y))
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hh' := hle.trans_lt hfinite
  have hc₀ : ENNReal.ofReal c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc)
  rw [htop, ENNReal.mul_top hc₀] at hh'
  exact (lt_irrefl _ hh').elim

end RicciFlow.VolumeDichotomy
