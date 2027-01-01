/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowEnergyTransfer
import OriginalHeatSquareOrderSources

/-! # The scalar intermediate norm and the later gradient energy -/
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

/-- At s < b < c, retain the norm at b with the gradient energy at c.
All three measures come from the same completed pole. -/
def nativeTransverseVarianceContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    nativeFixedPoleHeat a T ν P →
    ∀ s b c e : ℝ, a < s → s < b → b < c → c < e → e < T → nativeForcingHeat S s e T P →
    ∀ (f : M →ᵇ ℝ) (u : ℝ → Sc), nativeInteriorHeat S s T u →
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s e ×ˢ (univ : Set M)) →
      (∀ x, u s x = f x) → (∃ A : ℝ, ∀ r ∈ Ioc s e, ∀ x, |u r x| ≤ A) →
      let G := normGradSqFun (g c) (u c)
      Integrable G (ν c) ∧ Integrable (fun x => u b x ^ 2) (ν b) ∧
        2 * (b - s) * (∫ x, G x ∂ν c) + (∫ x, u b x ^ 2 ∂ν b) ≤ ∫ x, (f x) ^ 2 ∂ν s

open private interior_coarse from OriginalLogVarianceSources

/-- Supply the interior bound away from the source, then transfer the energy
without moving the scalar norm from the intermediate time. -/
theorem native_transverse_variance {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTransverseVarianceContract S := by
  intro hS a T B K₀ d hg g μ k ρ P ν hf he hν s b c e hs hb hc hd ht hP f u hu hcu h0 hA G
  have hbe := hc.trans hd
  have hse := hb.trans hbe
  obtain ⟨_, hi, hle⟩ := native_smooth_heat_reverse S hS a T P ν hg hν s e hs hse ht
    hP f u hu hcu h0 hA b ⟨hb, hbe⟩
  obtain ⟨A, hA⟩ := hA
  obtain ⟨r, hsr, hrb⟩ := exists_between hb
  obtain ⟨l, hcl, hle'⟩ := exists_between hd
  have hsub : Ioo s e ⊆ Ioo a T := Ioo_subset_Ioo hs.le ht.le
  have hv : nativeVarianceGeometry S s e :=
    ⟨hsub.trans hg.1, fun x y hx hxy hy => hg.2 x y (hs.trans hx) hxy (hy.trans ht)⟩
  have hshort : nativeInteriorHeat S s e u :=
    ⟨hu.1.mono (prod_mono (Ioo_subset_Ioo_right ht.le) Subset.rfl),
      fun t h => hu.2 t ⟨h.1, h.2.trans ht⟩⟩
  obtain ⟨_, _, hest⟩ := interior_coarse S hS hv hshort (le_max_right A 0)
    (fun t h x => (hA t (Ioo_subset_Ioc_self h) x).trans (le_max_left _ _))
    ⟨hsr, hrb.trans hc⟩ ⟨hb.trans hc, hcl⟩ hle'
  have hpos := mul_pos two_pos (sub_pos.mpr hrb)
  have hbound (t) (h : t ∈ Icc b c) (x : M) :
      normGradSqFun (g t) (u t) x ≤ (max A 0) ^ 2 / (2 * (b - r)) := by
    apply (le_div_iff₀' hpos).mpr
    have h1 := (hest t ⟨hrb.trans_le h.1, h.2⟩ x).2
    have h2 : 0 ≤ normGradSqFun (g t) (u t) x := metric_inner_self_nonneg _ _ _
    dsimp only [g] at h2 ⊢
    linarith only [h1, sq_nonneg (u t x), mul_nonneg (sub_nonneg.mpr h.1) h2]
  obtain ⟨hiG, heG⟩ := native_row_energy_transfer S hS a T B K₀ d hg.1 k ρ hf he
    s b c hs hb hc (hd.trans ht) u hu
    ⟨_, div_nonneg (sq_nonneg _) hpos.le, hbound⟩
  exact ⟨hiG, hi, le_trans (add_le_add
    (mul_le_mul_of_nonneg_left heG (mul_pos two_pos (sub_pos.mpr hb)).le) le_rfl) hle⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transverse_variance))

end DifferentialGeometry.PDE.RicciFlow
end
