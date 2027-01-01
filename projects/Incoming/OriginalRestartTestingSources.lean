/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRestartTesting
import OriginalAdjointDivergenceSources

/-! # Restart the signed pairing on noncompact data -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- Extend simultaneous compact testing at s to any bounded smooth
caloric path from s. No assertion of compact support at s is needed. -/
def nativeSmoothRestartPairContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    nativeFixedPoleHeat a T ν P →
    ∀ c ∈ Ioo a T, ∀ Z : ∀ x : M, TangentSpace II x,
    @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
      (fun x => (⟨x, Z x⟩ : TangentBundle II M)) →
    (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
    ∀ s e : ℝ, a < s → s < c → c < e → e < T → nativeForcingHeat S s e T P →
    ∀ F : M → ℝ, Measurable F → Integrable (fun x => F x ^ 2) (ν s) →
    (∀ (h : Sc), HasCompactSupport h → ∀ (f : M →ᵇ ℝ), (∀ x, f x = h x) →
      ∀ v : Sc, (∀ x, v x = P s c f x) →
      let y := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) v x)
      Integrable y (μ c) ∧ Integrable (fun x => h x * F x) (ν s) ∧
        (∫ x, y x ∂μ c) = -(∫ x, h x * F x ∂ν s)) →
    ∀ (f : M →ᵇ ℝ) (u : ℝ → Sc), nativeInteriorHeat S s T u →
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s e ×ˢ (univ : Set M)) →
      (∀ x, u s x = f x) → (∃ L : ℝ, ∀ r ∈ Ioc s e, ∀ x, |u r x| ≤ L) →
      let y := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (u c) x)
      Integrable y (μ c) ∧ Integrable (fun x => u s x * F x) (ν s) ∧
        (∫ x, y x ∂μ c) = -(∫ x, u s x * F x ∂ν s)

/-- Compare the given path to each compact evolution on the same slab.
Apply the terminal estimate to their difference before removing cutoffs. -/
theorem native_smooth_restart_pair {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSmoothRestartPairContract S := by
  intro hS a T B K₀ d hg g μ k ρ P ν hf he hν c hc Z hz hu s e hs hsc hce ht hP
    F hF hiF hp f u hheat hcont h0 hA y
  let m := ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c
  have hgrad := (native_terminal_gradient_bound S hS a T B K₀ d hg k ρ P hf he hν
    c hc Z hz hu).2 s e hs hsc hce ht hP
  have hy : Integrable y (μ c) := (hgrad f u hheat hcont h0 hA).1
  have : IsProbabilityMeasure (ν s) := hν.1 s ⟨hs.le, hsc.trans hc.2⟩
  have hiu : Integrable (fun x => u s x ^ 2) (ν s) := by
    simp only [h0, sq]
    exact (f * f).integrable (ν s)
  obtain ⟨χ, hχ, hr, hl, _⟩ := (hf.2.2 s c hs hsc hc.2).1.2.2.2
  refine ⟨hy, native_restart_testing (I := II) (ν s) F (u s) hF hiF hiu
    ⟨χ, hχ, hr, hl⟩ (c - s) m _ (sub_pos.mpr hsc) ?_⟩
  intro h hh
  obtain ⟨L, hL⟩ := (hh : IsCompact (tsupport h)).exists_bound_of_continuousOn
    h.contMDiff.continuous.continuousOn
  have hb (x) : ‖h x‖ ≤ max L 0 := by
    by_cases hx : x ∈ tsupport h
    · exact (hL x hx).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _
  let l := BoundedContinuousFunction.ofNormedAddCommGroup h h.contMDiff.continuous (max L 0) hb
  obtain ⟨v, hv, hvcont, hv0, hmatch, N, hN⟩ :=
    hP s ⟨le_rfl, hsc.trans hce⟩ l h (fun _ => rfl)
  let z := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (v c) x)
  obtain ⟨hi, _, heq⟩ := hp h hh l (fun _ => rfl) (v c) (hmatch c ⟨hsc, hce.le⟩)
  let w := fun t => u t - v t
  have hw : nativeInteriorHeat S s T w := by
    refine ⟨hheat.1.sub hv.1, ?_⟩
    intro t ht' x
    have hd := Δ_g_add (g t) (w t) (v t) x
    rw [show w t + v t = u t from sub_add_cancel _ _] at hd
    have hd' : ΔG (g t) (w t) x = ΔG (g t) (u t) x - ΔG (g t) (v t) x :=
      eq_sub_of_add_eq hd.symm
    rw [hd']
    exact (hheat.2 t ht' x).sub (hv.2 t ht' x)
  have hw0 (x) : w s x = (f - l) x := by
    change u s x - v s x = f x - h x
    rw [h0, hv0]
  obtain ⟨A, hA⟩ := hA
  have hwA (t) (h : t ∈ Ioc s e) (x) : |w t x| ≤ A + N :=
    (abs_sub _ _).trans (add_le_add (hA t h x) (hN t h x))
  have hle := (hgrad (f - l) w hw (hcont.sub hvcont) hw0 ⟨_, hwA⟩).2
  have hwz : (fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (w c) x)) =
      fun x => y x - z x := by
    funext x
    have hd := grad_g_add_apply (g c) (w c) (v c) x
    rw [show w c + v c = u c from sub_add_cancel _ _] at hd
    have hd' : gradFun (g c) (w c) x =
        gradFun (g c) (u c) x - gradFun (g c) (v c) x := eq_sub_of_add_eq hd.symm
    rw [hd', map_sub, mul_sub]
  change Integrable z (μ c) at hi
  change (∫ x, z x ∂μ c) = _ at heq
  rw [hwz, integral_sub hy hi, heq, sub_neg_eq_add] at hle
  simp only [h0]
  exact hle

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_smooth_restart_pair))

end DifferentialGeometry.PDE.RicciFlow
end
