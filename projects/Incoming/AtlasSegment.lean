/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the incoming solution in the regular atlases.
-/
import AtlasVolumes
import ChartWeakTransfer
import TimeMeasure
import TransportKahler

/-! # Transfer of the prescribed scalar solution

All proper times use a single point identification and a single
adapted measure. The reference forms on the two sides are related
by pullback. The weak initial condition concerns the fundamental forms.
-/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
private local instance : MeasurableSpace V := borel V
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : BorelSpace U := ⟨rfl⟩

/-- The analytic solution data of the manuscript interpolation, once
the two background forms and the adapted measure have been identified. -/
def SegmentSolution [T2Space U] [SigmaCompactSpace U] (T : ℝ)
    (A B : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      (1 - s / T) • A + (s / T) • B + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
    (fun y => ENNReal.ofReal (Real.exp (deriv (fun a => φ a y) s / 2)))) ∧
  UpperSemicontinuous u ∧ (∃ L, ∀ y, |u y| ≤ L) ∧
  WeakInitialForms (fun s => canonicalFundamentalForm (g s)) A u

variable [T2Space V]

/-- A fixed holomorphic change of presentation preserves the exact affine
coefficients and the spatial complex Hessian. -/
theorem atlas_fundamental_segment (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {A B : DifferentialForm II U 2} {φ : C^∞⟮II, U; ℝ⟯}
    {g : SmoothRiemannianMetric II U} {z : ℝ}
    (hg : CanonicalKahler.Hermitian g)
    (he : canonicalFundamentalForm g =
      (1 - z) • A + z • B + manifoldDdc J φ φ.contMDiff) :
    let G := Diffeomorph.pullbackMetricCross g b
    let f : C^∞⟮II, V; ℝ⟯ := ⟨φ ∘ b, φ.contMDiff.comp b.contMDiff⟩
    CanonicalKahler.Hermitian G ∧ canonicalFundamentalForm G =
      (1 - z) • pullback b b.contMDiff A + z • pullback b b.contMDiff B +
        manifoldDdc J f f.contMDiff := by
  intro G f
  have hJ := fun x => canonicalRealTangentJ_mfderiv (hb.mdifferentiable (by simp) x)
  have hherm : CanonicalKahler.Hermitian G := by
    intro x v w
    unfold G
    rw [Diffeomorph.pullbackMetricCross_inner, Diffeomorph.pullbackMetricCross_inner,
      hJ, hJ, hg]
  have hform : canonicalFundamentalForm G = SchwarzPotential.pullbackForm g b hb := by
    apply ContMDiffSection.ext
    intro x
    ext u
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu, SchwarzPotential.pullbackForm_apply, canonicalFundamentalForm_apply G hherm,
      canonicalFundamentalForm_apply g hg, Diffeomorph.pullbackMetricCross_inner, hJ]
  refine ⟨hherm, ?_⟩
  rw [hform, SchwarzPotential.pullbackForm, he, pullback_add, pullback_add,
    pullback_smul, pullback_smul, pullback_manifoldDdc J J _ (fun x w => hJ x w)]
  rfl

variable [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]

/-- Move all solution inputs together. The time derivative of the
pulled potential is taken at the same fixed point at every time. -/
theorem atlas_segment (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {T : ℝ} (hT : 0 < T)
    {A B : DifferentialForm II U 2} {C D : DifferentialForm II V 2}
    (ha : C = pullback b b.contMDiff A) (hd : D = pullback b b.contMDiff B)
    {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    {u : U → ℝ} {ν : Measure U}
    (sol : SegmentSolution T A B ν φ g u) :
    let f := fun s => (⟨φ s ∘ b, (φ s).contMDiff.comp b.contMDiff⟩ : C^∞⟮II, V; ℝ⟯)
    SegmentSolution T C D (ν.map b.symm) f
      (fun s => Diffeomorph.pullbackMetricCross (g s) b) (u ∘ b) := by
  intro f
  obtain ⟨hs, hl, hg, hv, hu, ⟨L, hL⟩, hi⟩ := sol
  refine ⟨?_, ?_, ?_, ?_, hu.comp b.continuous, ⟨L, fun v => hL (b v)⟩,
    atlas_metric_weak_initial b hb hT ha (fun s h => (hg s h).1) hi⟩
  · have hm : ContMDiff (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, ℝ).prod II) ∞
        (fun q : ℝ × V => (q.1, b q.2)) :=
      contMDiff_fst.prodMk (b.contMDiff.comp contMDiff_snd)
    exact hs.comp hm.contMDiffOn (fun _ hq => ⟨hq.1, mem_univ _⟩)
  · intro a c ha' hac hc
    obtain ⟨K, hK⟩ := hl a c ha' hac hc
    exact ⟨K, fun s h v => hK s h (b v)⟩
  · intro s h
    rw [ha, hd]
    exact atlas_fundamental_segment b hb (hg s h).1 (hg s h).2
  intro s h
  let w := fun y => deriv (fun t => φ t y) s
  have hw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
        (fun a : ℝ × U => φ a.1 a.2) (s, y) :=
      hs.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨h, mem_univ y⟩)
    exact (Pro.MovingMass.contMDiffAt_time_deriv hf).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  refine atlas_speed_measure b (g s) (ν.map b.symm) (fun y => Real.exp (w y / 2))
    (hw.div_const 2).rexp.measurable ?_
  rw [Measure.map_map b.continuous.measurable b.symm.continuous.measurable,
    show (b : V → U) ∘ b.symm = id from funext fun x => b.apply_symm_apply x, Measure.map_id]
  exact hv s h

end MMPCheck
end
